import NeumeCore.Checks.Support
import NeumeCore.SVS.WindowingLaws

/-!
# NeumeCore.WindowingChecks

D2 可执行矩阵：与 `Neume.Windowing` 的边界场景对照，并检查中点回退、
固定切分局部性、Pure-FP 风格重放和缓存命中/未命中等价。
-/

set_option autoImplicit false

namespace NeumeCore.WindowingChecks

open NeumeCore.CheckSupport

open NeumeCore
open NeumeCore.Windowing
open NeumeCore.Replay

private def note (id : ElemId) (startTick endTick : Nat) : NoteSpan :=
  { id := id, startTick := startTick, endTick := endTick }

private def window (startTick endTick : Nat) (noteIds : List ElemId) : Window :=
  { startTick := startTick, endTick := endTick, noteIds := noteIds }

private def block (startTick endTick : Nat) (notes : List NoteSpan) : ContentBlock :=
  { startTick := startTick, endTick := endTick, notes := notes }

private def renderKey (window model noise : Nat) : RenderKey (Nat × Nat) Nat :=
  { inputs := (window, model), noise := noise }

/-- `splitBy` 的内容投影回调：只取 span，歌词等其余内容不参与分窗。 -/
private def toSpan : NoteSpan × String → NoteSpan := fun (span, _lyric) => span

private def demoRender (key : RenderKey (Nat × Nat) Nat) : Nat :=
  key.inputs.1 * 100 + key.inputs.2 * 10 + key.noise

private def keyA := renderKey 1 2 3
private def keyB := renderKey 2 2 3

private def demoCache (key : RenderKey (Nat × Nat) Nat) : Option Nat :=
  if key = keyA then some (demoRender keyA) else none

/-- 本套件用到的宿主回调（写入 conformance vector 的 `fixtures`）。 -/
def fixtures : List String := ["toSpan", "demoRender", "demoCache"]

def run : IO Unit := do
  vec "D02a empty track has no windows" "NeumeCore.splitWindows" (480, [])
    (fun (beat, notes) => splitWindows beat notes) []

  vec "D02b singleton stays exact" "NeumeCore.splitWindows" (480, [note "a" 0 480])
    (fun (beat, notes) => splitWindows beat notes)
    [window 0 480 ["a"]]

  vec "D02c small gap merges" "NeumeCore.splitWindows"
    (480, [note "a" 0 480, note "b" 960 1440])
    (fun (beat, notes) => splitWindows beat notes)
    [window 0 1440 ["a", "b"]]

  vec "D02d three beats minus one tick merges" "NeumeCore.splitWindows"
    (480, [note "a" 0 480, note "b" 1919 2399])
    (fun (beat, notes) => splitWindows beat notes)
    [window 0 2399 ["a", "b"]]

  vec "D02e exactly three beats abut" "NeumeCore.splitWindows"
    (480, [note "a" 0 480, note "b" 1920 2400])
    (fun (beat, notes) => splitWindows beat notes)
    [window 0 960 ["a"], window 960 2400 ["b"]]

  vec "D02f three beats plus one leaves one dead tick" "NeumeCore.splitWindows"
    (480, [note "a" 0 480, note "b" 1921 2401])
    (fun (beat, notes) => splitWindows beat notes)
    [window 0 960 ["a"], window 961 2401 ["b"]]

  vec "D02g six beats leave a three-beat dead zone" "NeumeCore.splitWindows"
    (480, [note "a" 0 480, note "b" 3360 3840])
    (fun (beat, notes) => splitWindows beat notes)
    [window 0 960 ["a"], window 2400 3840 ["b"]]

  vec "D02h multi-window ownership chain" "NeumeCore.splitWindows"
    (480, [note "a" 0 480, note "b" 960 1440, note "c" 4800 5280,
      note "d" 5760 6240, note "e" 9600 10080])
    (fun (beat, notes) => splitWindows beat notes)
    [window 0 1920 ["a", "b"], window 3840 6720 ["c", "d"],
      window 8640 10080 ["e"]]

  vec "D02i unsorted input has canonical order" "NeumeCore.splitWindows"
    (480, [note "b" 960 1440, note "a" 0 480])
    (fun (beat, notes) => splitWindows beat notes)
    [window 0 1440 ["a", "b"]]

  vec "D02j equal starts are stable" "NeumeCore.splitWindows"
    (480, [note "a" 0 240, note "b" 0 240])
    (fun (beat, notes) => splitWindows beat notes)
    [window 0 240 ["a", "b"]]

  vec "D02k tick-zero clamp and midpoint fallback" "NeumeCore.Windowing.ownPair"
    ((0, 480, block 0 0 [], block 240 240 []) : Nat × Nat × ContentBlock × ContentBlock)
    (fun (threshold, beat, left, right) => ownPair threshold beat left right)
    (block 0 120 [], block 120 240 [])

  vec "D02l midpoint fallback without ownership expansion" "NeumeCore.Windowing.ownPair"
    ((1440, 480, block 0 100 [], block 80 180 []) : Nat × Nat × ContentBlock × ContentBlock)
    (fun (threshold, beat, left, right) => ownPair threshold beat left right)
    (block 0 90 [], block 90 180 [])

  let belowThreshold ← step "NeumeCore.splitWindows"
    (480, [note "a" 0 480, note "b" 1919 2399])
    (fun (beat, notes) => splitWindows beat notes)
  let atThreshold ← step "NeumeCore.splitWindows"
    (480, [note "a" 0 480, note "b" 1920 2400])
    (fun (beat, notes) => splitWindows beat notes)
  check "D02m crossing the threshold regroups"
    (belowThreshold.length, atThreshold.length) (1, 2)

  let contentEdited ← step "NeumeCore.Windowing.splitBy"
    (480, [(note "a" 0 480, "old"), (note "b" 960 1440, "changed")])
    (fun (beat, contents) => splitBy toSpan beat contents)
  let spanOnly ← step "NeumeCore.splitWindows" (480, [note "a" 0 480, note "b" 960 1440])
    (fun (beat, notes) => splitWindows beat notes)
  check "D02n content-only edit preserves every window" contentEdited spanOnly

  let localLeft := block 0 480 []
  let localRight := block 2000 2400 []
  let longSuffix ← step "NeumeCore.Windowing.ownershipLoop"
    (1440, 480, localLeft, [localRight, block 5000 5200 []])
    (fun (threshold, beat, left, rights) => ownershipLoop threshold beat left rights)
  let shortSuffix ← step "NeumeCore.Windowing.ownershipLoop"
    (1440, 480, localLeft, [localRight])
    (fun (threshold, beat, left, rights) => ownershipLoop threshold beat left rights)
  check "D02o suffix cannot rewrite the owned prefix"
    (longSuffix.take 1) (shortSuffix.take 1)

  let replayA ← step "NeumeCore.Replay.cachedRender" keyA
    (fun key => cachedRender demoRender demoCache key)
  let replayA' ← step "NeumeCore.Replay.cachedRender" keyA
    (fun key => cachedRender demoRender demoCache key)
  check "D02p same explicit key replays exactly"
    (replayA, replayA') (123, 123)

  vec "D02q cache miss computes fresh" "NeumeCore.Replay.cachedRender" keyB
    (fun key => cachedRender demoRender demoCache key) 223

  let cachedHit ← step "NeumeCore.Replay.cachedRender" keyA
    (fun key => cachedRender demoRender demoCache key)
  check "D02r sound cache hit equals fresh" (cachedHit, demoRender keyA) (123, 123)

  vec "D02s mixed hit/miss batch equals all-fresh" "NeumeCore.Replay.cachedRenderAll"
    [keyA, keyB] (fun keys => cachedRenderAll demoRender demoCache keys) [123, 223]

  let missedB ← step "NeumeCore.Replay.cachedRender" keyB
    (fun key => cachedRender demoRender demoCache key)
  let shiftedKey : RenderKey (Nat × Nat) Nat := { keyA with inputs := (99, 99) }
  let missedShifted ← step "NeumeCore.Replay.cachedRender" shiftedKey
    (fun key => cachedRender demoRender demoCache key)
  check "D02t unaffected window keeps its artifact"
    (missedB, missedShifted) (223, 10893)

  IO.println s!"All {← suiteCount} NeumeCore Windowing checks passed."

end NeumeCore.WindowingChecks

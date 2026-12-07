import NeumeCore.SVS.WindowingLaws

/-!
# NeumeCore.WindowingChecks

D2 可执行矩阵：与 `Neume.Windowing` 的边界场景对照，并检查中点回退、
固定切分局部性、Pure-FP 风格重放和缓存命中/未命中等价。
-/

set_option autoImplicit false

namespace NeumeCore.WindowingChecks

open NeumeCore
open NeumeCore.Windowing
open NeumeCore.Replay

private def check {α : Type} [Repr α] [DecidableEq α]
    (name : String) (actual expected : α) : IO Unit := do
  if actual = expected then
    IO.println s!"✓ {name}"
  else
    throw (IO.Error.userError s!"{name}\nexpected: {repr expected}\nactual:   {repr actual}")

private def note (id : ElemId) (startTick endTick : Nat) : NoteSpan :=
  { id := id, startTick := startTick, endTick := endTick }

private def window (startTick endTick : Nat) (noteIds : List ElemId) : Window :=
  { startTick := startTick, endTick := endTick, noteIds := noteIds }

private def block (startTick endTick : Nat) (notes : List NoteSpan) : ContentBlock :=
  { startTick := startTick, endTick := endTick, notes := notes }

private def renderKey (window model noise : Nat) : RenderKey (Nat × Nat) Nat :=
  { inputs := (window, model), noise := noise }

private def demoRender (key : RenderKey (Nat × Nat) Nat) : Nat :=
  key.inputs.1 * 100 + key.inputs.2 * 10 + key.noise

private def keyA := renderKey 1 2 3
private def keyB := renderKey 2 2 3

private def demoCache (key : RenderKey (Nat × Nat) Nat) : Option Nat :=
  if key = keyA then some (demoRender keyA) else none

def run : IO Unit := do
  check "D02a empty track has no windows" (splitWindows 480 []) []

  check "D02b singleton stays exact" (splitWindows 480 [note "a" 0 480])
    [window 0 480 ["a"]]

  check "D02c small gap merges" (splitWindows 480 [note "a" 0 480, note "b" 960 1440])
    [window 0 1440 ["a", "b"]]

  check "D02d three beats minus one tick merges"
    (splitWindows 480 [note "a" 0 480, note "b" 1919 2399])
    [window 0 2399 ["a", "b"]]

  check "D02e exactly three beats abut"
    (splitWindows 480 [note "a" 0 480, note "b" 1920 2400])
    [window 0 960 ["a"], window 960 2400 ["b"]]

  check "D02f three beats plus one leaves one dead tick"
    (splitWindows 480 [note "a" 0 480, note "b" 1921 2401])
    [window 0 960 ["a"], window 961 2401 ["b"]]

  check "D02g six beats leave a three-beat dead zone"
    (splitWindows 480 [note "a" 0 480, note "b" 3360 3840])
    [window 0 960 ["a"], window 2400 3840 ["b"]]

  check "D02h multi-window ownership chain"
    (splitWindows 480
      [note "a" 0 480, note "b" 960 1440, note "c" 4800 5280,
        note "d" 5760 6240, note "e" 9600 10080])
    [window 0 1920 ["a", "b"], window 3840 6720 ["c", "d"],
      window 8640 10080 ["e"]]

  check "D02i unsorted input has canonical order"
    (splitWindows 480 [note "b" 960 1440, note "a" 0 480])
    [window 0 1440 ["a", "b"]]

  check "D02j equal starts are stable"
    (splitWindows 480 [note "a" 0 240, note "b" 0 240])
    [window 0 240 ["a", "b"]]

  check "D02k tick-zero clamp and midpoint fallback"
    (ownPair 0 480 (block 0 0 []) (block 240 240 []))
    (block 0 120 [], block 120 240 [])

  check "D02l midpoint fallback without ownership expansion"
    (ownPair 1440 480 (block 0 100 []) (block 80 180 []))
    (block 0 90 [], block 90 180 [])

  check "D02m crossing the threshold regroups"
    ((splitWindows 480 [note "a" 0 480, note "b" 1919 2399]).length,
      (splitWindows 480 [note "a" 0 480, note "b" 1920 2400]).length)
    (1, 2)

  check "D02n content-only edit preserves every window"
    (splitBy (fun (span, _lyric) => span) 480
      [(note "a" 0 480, "old"), (note "b" 960 1440, "changed")])
    (splitWindows 480 [note "a" 0 480, note "b" 960 1440])

  let localLeft := block 0 480 []
  let localRight := block 2000 2400 []
  check "D02o suffix cannot rewrite the owned prefix"
    ((ownershipLoop 1440 480 localLeft [localRight, block 5000 5200 []]).take 1)
    ((ownershipLoop 1440 480 localLeft [localRight]).take 1)

  check "D02p same explicit key replays exactly"
    (demoRender keyA, demoRender keyA) (123, 123)

  check "D02q cache miss computes fresh"
    (cachedRender demoRender demoCache keyB) 223

  check "D02r sound cache hit equals fresh"
    (cachedRender demoRender demoCache keyA, demoRender keyA) (123, 123)

  check "D02s mixed hit/miss batch equals all-fresh"
    (cachedRenderAll demoRender demoCache [keyA, keyB]) [123, 223]

  check "D02t unaffected window keeps its artifact"
    (demoRender keyB, demoRender { keyA with inputs := (99, 99) }) (223, 10893)

  IO.println "All 20 NeumeCore Windowing checks passed."

end NeumeCore.WindowingChecks

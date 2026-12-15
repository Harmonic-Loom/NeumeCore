import NeumeCore.SVS.Pin
import NeumeCore.SVS.Output
import NeumeCore.Editing.Command
import NeumeCore.Editing.History

/-!
# 统一的 SVS 工程状态

将原先分散在 `PinLifecycle` 与 `Gestures` 中的平行状态（`TrackPatch`、`ScoreTrack`、
`PinHistory`、`GestureHistory`）统一收敛到 `Editing.Workspace`：
- 音符存入 `Track.elementsById`（`V := PinNote`），永久 `usedIds` 复用 `Track.space.seen`；
- Pin 统一为 `EditPatch PinPayload`，存入 `Track.patches` / `Track.deadPatches`，
  Patch ID 唯一性由 `Track.seenPatchIds` 保证；
- 轨道附加数据 `SvsExtras` 记录未实现语义的 Patch ID；
- 历史统一为 `History SvsWorkspace SvsCommand`，复用 `Command.executeReplay` 与通用撤销契约。
-/
set_option autoImplicit false

namespace NeumeCore

namespace PinLifecycle

inductive PinChannel where
  | pitch
  | pitchOffset
  | duration
  deriving Repr, DecidableEq

namespace PinChannel

def toString : PinChannel → String
  | .pitch => "pitch"
  | .pitchOffset => "pitch_offset"
  | .duration => "duration"

def ofString? : String → Option PinChannel
  | "pitch" => some .pitch
  | "pitch_offset" => some .pitchOffset
  | "duration" => some .duration
  | _ => none

@[simp] theorem ofString_toString (ch : PinChannel) : ofString? ch.toString = some ch := by
  cases ch <;> rfl

end PinChannel

/-- legacy `pitch_curve_v1` 控制点（绝对 tick + 相对 anchor handle）。 -/
structure CurvePointV1 where
  tick : Int
  value : Coord
  handleLeft : Option (Int × Coord) := none
  handleRight : Option (Int × Coord) := none
  deriving Repr, DecidableEq

/-- v2 `pitch_curve_v2` 控制点（`note_tick` 相对偏移 + 相对 anchor handle）。 -/
structure CurvePointV2 where
  offsetTick : Int
  value : Coord
  handleLeft : Option (Int × Coord) := none
  handleRight : Option (Int × Coord) := none
  deriving Repr, DecidableEq

/-- v2 `phoneme_duration_v2` 单项：stable segment ref + tick 时长。 -/
structure SegmentDuration where
  segment : SegmentRef
  durationTick : Int
  deriving Repr, DecidableEq

/-- 七种 payload schema 对应的纯值负载。 -/
inductive PinPayload where
  | pitchPointsV1 (points : List (Int × Coord))
  | pitchCurveV1 (points : List CurvePointV1)
  | phonemeDurationV1 (durations : List (Int × Int))
  | scorePitchV2 (values : List (Int × Coord))
  | pitchOffsetV2 (values : List (Int × Coord))
  | pitchCurveV2 (points : List CurvePointV2)
  | phonemeDurationV2 (values : List SegmentDuration)
  | modelOutputV1 (channel : Output.OutputChannel) (payload : Output.OutputPayload)
      (feature : Option (Output.OutputBase × Coord) := none)
  deriving Repr, DecidableEq

namespace PinPayload

def schema : PinPayload → PayloadSchema
  | .pitchPointsV1 _ => .pitchPointsV1
  | .pitchCurveV1 _ => .pitchCurveV1
  | .phonemeDurationV1 _ => .phonemeDurationV1
  | .scorePitchV2 _ => .scorePitchV2
  | .pitchOffsetV2 _ => .pitchOffsetV2
  | .pitchCurveV2 _ => .pitchCurveV2
  | .phonemeDurationV2 _ => .phonemeDurationV2
  | .modelOutputV1 .. => .modelOutputV1

def isModelOutput : PinPayload → Bool
  | .modelOutputV1 .. => true
  | _ => false

end PinPayload

end PinLifecycle

open PinLifecycle

/-- SVS 轨道附加数据：记录当前宿主尚未实现语义的 Patch ID。 -/
structure SvsExtras where
  unimplemented : List PatchId := []
  deriving Repr, DecidableEq

/-- 统一的 SVS 工作区类型。 -/
abbrev SvsWorkspace := Workspace PinNote Unit SvsExtras PinPayload
abbrev SvsTrack := Track PinNote Unit SvsExtras PinPayload
abbrev SvsPatch := EditPatch PinPayload
abbrev SvsCommand := Command PinNote Unit SvsExtras PinPayload
abbrev SvsHistory := History SvsWorkspace SvsCommand

namespace EditPatch

/-- 已入库 Patch 的标识（`Workspace.Valid` 保证存活与墓地 Patch 均带 `some id`）。 -/
def pid (p : SvsPatch) : PatchId := p.id.getD ""

/-- 从身份锚提取宿主音符 ID；无宿主音符的 metric 锚返回空串。 -/
def noteId (p : SvsPatch) : ElemId :=
  match p.anchor with
  | .ordinal o => o.refs.head?.getD ""
  | .relative r => r.ref
  | .metric _ => ""

def pinChannel? (p : SvsPatch) : Option PinChannel := PinChannel.ofString? p.channel

/-- 合法 SVS 通道下的 `PinChannel`；未知通道回退为 `.pitch`（由注册表检查拦截）。 -/
def pinChannel (p : SvsPatch) : PinChannel := (p.pinChannel?).getD .pitch

/-- Patch 语义是否已在宿主 extras 中实现。 -/
def semanticsImplemented (extras : SvsExtras) (p : SvsPatch) : Bool :=
  !extras.unimplemented.contains p.pid

/-- 可执行锚点对齐检查：锚版本与当前空间一致且引用全部存活。 -/
def alignedIn (space : Space ElemId) (p : SvsPatch) : Bool :=
  match p.anchor with
  | .ordinal o =>
      o.atVersion == space.version && o.refs.all (fun id => space.ids.contains id)
  | .relative r =>
      r.atVersion == space.version && space.ids.contains r.ref
  | .metric m =>
      m.atVersion == space.version

/-- 构造指向指定音符的 SVS Patch；`atVersion` 应取目标轨当前的 `space.version`。 -/
def mkSvs (id : PatchId) (trackId : TrackId) (noteId : ElemId) (channel : PinChannel)
    (baseDigest : String) (payload : PinPayload) (atVersion : Version := 0) : SvsPatch :=
  { id := some id
    trackId := trackId
    anchor := .ordinal { refs := [noteId], atVersion := atVersion }
    channel := channel.toString
    baseDigest := baseDigest
    payload := payload }

/-- 将 Patch 的宿主音符锚重定向到 `into`（保留原版本与相邻标志）。 -/
def retargetNote (into : ElemId) (p : SvsPatch) : SvsPatch :=
  match p.anchor with
  | .ordinal o => { p with anchor := .ordinal { o with refs := [into] } }
  | .relative r => { p with anchor := .relative { r with ref := into } }
  | .metric _ => p

@[simp] theorem pid_mkSvs (id : PatchId) (tid : TrackId) (nid : ElemId) (ch : PinChannel)
    (bd : String) (pl : PinPayload) (v : Version := 0) :
    (mkSvs id tid nid ch bd pl v).pid = id := rfl

@[simp] theorem noteId_mkSvs (id : PatchId) (tid : TrackId) (nid : ElemId) (ch : PinChannel)
    (bd : String) (pl : PinPayload) (v : Version := 0) :
    (mkSvs id tid nid ch bd pl v).noteId = nid := rfl

@[simp] theorem pinChannel_mkSvs (id : PatchId) (tid : TrackId) (nid : ElemId) (ch : PinChannel)
    (bd : String) (pl : PinPayload) (v : Version := 0) :
    (mkSvs id tid nid ch bd pl v).pinChannel = ch := by
  simp [mkSvs, pinChannel, pinChannel?, PinChannel.ofString_toString]

@[simp] theorem retargetNote_noteId (into : ElemId) (p : SvsPatch) (h : p.noteId ≠ "") :
    (p.retargetNote into).noteId = into := by
  unfold noteId at h
  split at h <;> simp_all [retargetNote, noteId]

end EditPatch

namespace SvsTrack

/-- 从轨道元素表读取当前全部音符（`membershipsOf` 在派生分组时会稳定排序）。 -/
def notes (t : SvsTrack) : List PinNote :=
  t.elementsById.filterMap fun (_, el) =>
    match el with
    | .content n => some n
    | .tempo _ => none

/-- 轨道永久已用 ID（含存活与墓碑）。 -/
def usedIds (t : SvsTrack) : List ElemId := t.space.seen

/-- 构造仅含指定存活 Patch 的默认人声轨（用于纯函数算例与定理陈述）。 -/
def ofPatches (trackId : TrackId) (patches : List SvsPatch) : SvsTrack :=
  { id := trackId, kind := .vocal, metadata := (), extras := {}, patches := patches }

end SvsTrack

end NeumeCore

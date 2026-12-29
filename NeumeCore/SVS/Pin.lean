import NeumeCore.SVS.PhonologyRef
import NeumeCore.SVS.Pitch
import NeumeCore.Editing.Resolve
import NeumeCore.Generic.Protocol

/-!
# NeumeCore.Pin

Neume pin carrier、版本化 payload/base schema 与身份底料纯投影。

本层只描述持久化身份：谱面、语音学输入事实及二者对应关系。seed、backend、
Pure-FP manifest、worker 路径等执行身份不进入任何底料结构。
-/

set_option autoImplicit false

namespace NeumeCore

/-- pin 引用的领域对象，而非最终写入的 runtime 端口。 -/
inductive Carrier where
  | score
  | phonology
  | correspondence
  | modelOutput
  deriving Repr, DecidableEq

/-- 结构化意图与模型输出的载荷类型。 -/
inductive PayloadSchema where
  | scorePitchV2
  | pitchOffsetV2
  | phonemeDurationV2
  | pitchCurveV2
  | modelOutputV1
  deriving Repr, DecidableEq

/-- 持久化底料 schema。 -/
inductive BaseSchema where
  | scoreRegionV1
  | phonemeCorrespondenceV1
  | modelOutputBaseV1
  deriving Repr, DecidableEq

/-- payload 自描述出的 carrier 与 base 分派。 -/
structure Descriptor where
  payloadSchema : PayloadSchema
  baseSchema : BaseSchema
  carrier : Carrier
  deriving Repr, DecidableEq

/-- 严格对照 `Neume.Pin.Schema` 的 payload → base/carrier 分派。 -/
def describe : PayloadSchema → Descriptor
  | .scorePitchV2 => ⟨.scorePitchV2, .scoreRegionV1, .score⟩
  | .pitchOffsetV2 => ⟨.pitchOffsetV2, .scoreRegionV1, .score⟩
  | .phonemeDurationV2 => ⟨.phonemeDurationV2, .phonemeCorrespondenceV1, .correspondence⟩
  | .pitchCurveV2 => ⟨.pitchCurveV2, .scoreRegionV1, .score⟩
  | .modelOutputV1 => ⟨.modelOutputV1, .modelOutputBaseV1, .modelOutput⟩

def canReplace (old new : PayloadSchema) : Bool :=
  old != .modelOutputV1 && new != .modelOutputV1

/-- 仅 duration 的可表达性需要 probe 物化音素序列；纯 score pin 不需要。 -/
def requiresProbe : PayloadSchema → Bool
  | .phonemeDurationV2 => true
  | _ => false

def batchRequiresProbe (schemas : List PayloadSchema) : Bool :=
  schemas.any requiresProbe

/-- 乐谱输入事实；只有部分字段进入特定 carrier 的底料。 -/
structure PinNote where
  id : ElemId
  startTick : Nat
  endTick : Nat
  pitch : Pitch
  lyric : Option String
  explicitPhonemes : Option (List (String × String))
  melismaFlag : Bool
  deriving Repr, DecidableEq

/-- `Pin<S>`：音符内相对 tick 坐标与稳定 track/note origin。 -/
structure ScoreRegionV1 where
  trackId : TrackId
  noteId : ElemId
  coordinates : String
  deriving Repr, DecidableEq

def noteTickCoordinates : String := "note_tick"

/-- score base 不读取歌词、音素、声库、音高或绝对 tick。 -/
def deriveScoreRegionV1 (trackId : TrackId) (note : PinNote) : ScoreRegionV1 :=
  { trackId := trackId
    noteId := note.id
    coordinates := noteTickCoordinates }

/-- correspondence 的全组成员事实；绝对 tick、音高与 melisma 原始旗标均不进入。 -/
structure GroupFact where
  noteId : ElemId
  lyric : Option String
  phonemes : Option (List (String × String))
  deriving Repr, DecidableEq

def groupFact (note : PinNote) : GroupFact :=
  { noteId := note.id
    lyric := note.lyric
    phonemes := note.explicitPhonemes }

structure PhonemeCorrespondenceV1 where
  trackId : TrackId
  noteId : ElemId
  unitHead : ElemId
  members : List GroupFact
  phonologyDigest : Option String
  deriving Repr, DecidableEq

/-- Co<S,Ph> 底料：track/note + unit + 全组输入事实 + 字典级 phonology digest。 -/
def derivePhonemeCorrespondenceV1 (trackId : TrackId) (note : PinNote)
    (membership : Membership) (members : List PinNote) (phonologyDigest : Option String) :
    PhonemeCorrespondenceV1 :=
  { trackId := trackId
    noteId := note.id
    unitHead := membership.headId
    members := members.map groupFact
    phonologyDigest := phonologyDigest }

/-- `note_tick` 点列降为绝对 tick；value 保持原值，不做浮点近似。
绝对音高的 value 是 `Pitch`，相对偏移的 value 是 `Coord`，两处共用同一 tick 平移。 -/
def lowerPitchV2 {Value : Type} (noteStart : Nat) (offsets : List (Int × Value)) :
    List (Int × Value) :=
  offsets.map fun (offset, value) => ((noteStart : Int) + offset, value)

/-- Neume pin 的 Coconut channel 规约：静态期始终放行给 Neume probe 裁决。 -/
def pinChannelSpec {V Meta Extras Payload Base ProjErr Node Port Val : Type}
    (projection : Workspace V Meta Extras Payload → EditPatch Payload → Except ProjErr Base)
    (target : EditPatch Payload → Payload → List (Resolve.PortRef Node Port × Val)) :
    Resolve.ChannelSpec (Workspace V Meta Extras Payload) Payload Base ProjErr Node Port Val :=
  { resolveStage := .probe
    projection := projection
    target := target }

end NeumeCore

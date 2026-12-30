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

/-- carrier 标签；字符串值由实例声明，公共分派不依赖闭合枚举。 -/
abbrev Carrier := String

namespace Carrier
def score : Carrier := "score"
def phonology : Carrier := "phonology"
def correspondence : Carrier := "correspondence"
def modelOutput : Carrier := "modelOutput"
end Carrier

/-- payload schema 标签；实例可用新字符串扩展。 -/
abbrev PayloadSchema := String

namespace PayloadSchema
def scorePitchV2 : PayloadSchema := "scorePitchV2"
def pitchOffsetV2 : PayloadSchema := "pitchOffsetV2"
def phonemeDurationV2 : PayloadSchema := "phonemeDurationV2"
def pitchCurveV2 : PayloadSchema := "pitchCurveV2"
def modelOutputV1 : PayloadSchema := "modelOutputV1"
end PayloadSchema

/-- 底料 schema 标签。 -/
abbrev BaseSchema := String

namespace BaseSchema
def scoreRegionV1 : BaseSchema := "scoreRegionV1"
def phonemeCorrespondenceV1 : BaseSchema := "phonemeCorrespondenceV1"
def modelOutputBaseV1 : BaseSchema := "modelOutputBaseV1"
end BaseSchema

/-- payload 自描述出的 carrier 与 base 描述。 -/
structure Descriptor where
  payloadSchema : PayloadSchema
  baseSchema : BaseSchema
  carrier : Carrier
  deriving Repr, DecidableEq

/-- 内置实例的默认 schema 描述表；自定义 schema 由通道实例回调直接给出描述或传入新表。 -/
def schemaDescriptors : List (PayloadSchema × Descriptor) :=
  [ (.scorePitchV2, ⟨.scorePitchV2, .scoreRegionV1, .score⟩)
  , (.pitchOffsetV2, ⟨.pitchOffsetV2, .scoreRegionV1, .score⟩)
  , (.phonemeDurationV2, ⟨.phonemeDurationV2, .phonemeCorrespondenceV1, .correspondence⟩)
  , (.pitchCurveV2, ⟨.pitchCurveV2, .scoreRegionV1, .score⟩)
  , (.modelOutputV1, ⟨.modelOutputV1, .modelOutputBaseV1, .modelOutput⟩) ]

/-- 查表解析 schema 描述；未知标签返回 `none`，不回退到伪造描述。 -/
def describe (schema : PayloadSchema)
    (table : List (PayloadSchema × Descriptor) := schemaDescriptors) : Option Descriptor :=
  lookupAssoc table schema

/-- 普通意图之间可替换，模型输出标签默认隔离；自定义输出标签可传 `isOutput` 谓词。 -/
def canReplace (old new : PayloadSchema)
    (isOutput : PayloadSchema → Bool := fun s => s == .modelOutputV1) : Bool :=
  !isOutput old && !isOutput new

/-- 需要物化音素长度的 schema 标签表。 -/
def probeSchemas : List (PayloadSchema × Bool) :=
  [(.phonemeDurationV2, true)]

def requiresProbe (schema : PayloadSchema)
    (table : List (PayloadSchema × Bool) := probeSchemas) : Bool :=
  (lookupAssoc table schema).getD false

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

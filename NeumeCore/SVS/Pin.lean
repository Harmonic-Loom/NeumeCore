import NeumeCore.SVS.PhonologyRef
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

/-- 迁移期全部 payload schema；世代 1 为 legacy，世代 2 为 v2，世代 3 为模型输出。 -/
inductive PayloadSchema where
  | pitchPointsV1
  | pitchCurveV1
  | phonemeDurationV1
  | scorePitchV2
  | pitchOffsetV2
  | phonemeDurationV2
  | pitchCurveV2
  | modelOutputV1
  deriving Repr, DecidableEq

/-- 持久化底料 schema。 -/
inductive BaseSchema where
  | pinInputV1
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
  | .pitchPointsV1 => ⟨.pitchPointsV1, .pinInputV1, .score⟩
  | .pitchCurveV1 => ⟨.pitchCurveV1, .pinInputV1, .score⟩
  | .phonemeDurationV1 => ⟨.phonemeDurationV1, .pinInputV1, .correspondence⟩
  | .scorePitchV2 => ⟨.scorePitchV2, .scoreRegionV1, .score⟩
  | .pitchOffsetV2 => ⟨.pitchOffsetV2, .scoreRegionV1, .score⟩
  | .phonemeDurationV2 => ⟨.phonemeDurationV2, .phonemeCorrespondenceV1, .correspondence⟩
  | .pitchCurveV2 => ⟨.pitchCurveV2, .scoreRegionV1, .score⟩
  | .modelOutputV1 => ⟨.modelOutputV1, .modelOutputBaseV1, .modelOutput⟩

/-- payload 世代：1 = legacy，2 = v2，3 = model_output_v1（对照 `Neume.Pin.Schema.payload_generation/1`）。 -/
def payloadGeneration : PayloadSchema → Nat
  | .pitchPointsV1 | .pitchCurveV1 | .phonemeDurationV1 => 1
  | .scorePitchV2 | .pitchOffsetV2 | .phonemeDurationV2 | .pitchCurveV2 => 2
  | .modelOutputV1 => 3

/-- `replace_pin` 准入判定：
1. 拒绝跨世代降级（含 `modelOutputV1 → legacy/v2`）；
2. 拒绝以 `modelOutputV1` 为目标（`modelOutputV1` 底料必须由模型提取，
   `PitchPin.base` / `DurationPin.base` 对其返回 `:output_extraction_required`）。
因此 `replace_pin` 对 `modelOutputV1` 形成完全隔离，只在 legacy/v2 之间同世代替换或升级。 -/
abbrev pinGenerationPolicy : Generic.GenerationPolicy PayloadSchema where
  generation := payloadGeneration
  isolatedTarget := fun schema => schema == .modelOutputV1

def canReplace (old new : PayloadSchema) : Bool :=
  pinGenerationPolicy.canReplace old new

/-- 仅 duration 的可表达性需要 probe 物化音素序列；纯 score pin 不需要。 -/
def requiresProbe : PayloadSchema → Bool
  | .phonemeDurationV1 | .phonemeDurationV2 => true
  | _ => false

def batchRequiresProbe (schemas : List PayloadSchema) : Bool :=
  schemas.any requiresProbe

def fallbackAllowed (schemas : List PayloadSchema) : Bool :=
  schemas.all (fun schema => decide (payloadGeneration schema = 1))

inductive PinError where
  | unsupportedPinSchema (schema : PayloadSchema)
  deriving Repr, DecidableEq

/-- legacy `checked_pins` 回退入口：遇到任一非 legacy schema 立即 loud error。 -/
def legacyFallback : List PayloadSchema → Except PinError Unit
  | [] => .ok ()
  | schema :: rest =>
      if payloadGeneration schema = 1 then
        legacyFallback rest
      else
        .error (.unsupportedPinSchema schema)

/-- 乐谱输入事实；只有部分字段进入特定 carrier 的底料。 -/
structure PinNote where
  id : ElemId
  startTick : Nat
  endTick : Nat
  pitch : Int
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

/-- legacy 的组身份：续音携带组头输入事实，而非自身歌词/显式音素。 -/
inductive PinGroupIdentity where
  | head
  | continuation
      (headId : ElemId)
      (headLyric : Option String)
      (headPhonemes : Option (List (String × String)))
  deriving Repr, DecidableEq

structure PinInputV1 where
  voicebank : Option String
  lyric : Option String
  phonemes : Option (List (String × String))
  group : PinGroupIdentity
  deriving Repr, DecidableEq

/-- legacy 输入事实底料；调用方提供当前 membership 对应的组头音符。 -/
def derivePinInputV1 (voicebank : Option String) (note : PinNote)
    (membership : Membership) (head : PinNote) : PinInputV1 :=
  if membership.isContinuation then
    { voicebank := voicebank
      lyric := none
      phonemes := none
      group := .continuation membership.headId head.lyric head.explicitPhonemes }
  else
    { voicebank := voicebank
      lyric := note.lyric
      phonemes := note.explicitPhonemes
      group := .head }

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

/-- `note_tick` 点列降为绝对 tick；value 保持精确 `Coord`，不做浮点近似。 -/
def lowerPitchV2 (noteStart : Nat) (offsets : List (Int × Coord)) : List (Int × Coord) :=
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

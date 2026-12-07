import NeumeCore.Generic.ProtocolLaws
import NeumeCore.SVS.Pin

/-!
# 现有 SVS score-region 身份的适配

只覆盖现有 scoreRegionV1 的身份检查，不冒充完整的 payload 可表达性、probe 或生命周期。
依赖方向是实例 → 公共协议；公共协议不导入 Neume 的具体领域。
-/

set_option autoImplicit false

namespace NeumeCore.Instances.ScoreAdapter

open NeumeCore.Generic

structure State where
  track : TrackId
  note : PinNote
  deriving Repr, DecidableEq

/-- 目标身份由公共语义直接规定，不让投影实现自己决定正确的目标。 -/
abbrev Target := TrackId × ElemId

def semantics : ApplicabilitySpec State Target :=
  ⟨fun s target => s.track = target.1 ∧ s.note.id = target.2⟩

def dependencies : DependencyView semantics ScoreRegionV1 where
  project s _ := deriveScoreRegionV1 s.track s.note
  accepts facts target := decide (facts.trackId = target.1 ∧ facts.noteId = target.2)
  correct s target := by
    change decide (s.track = target.1 ∧ s.note.id = target.2) = true ↔
      (s.track = target.1 ∧ s.note.id = target.2)
    exact ⟨of_decide_eq_true, decide_eq_true⟩

end NeumeCore.Instances.ScoreAdapter

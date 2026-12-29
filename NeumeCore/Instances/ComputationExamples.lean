import NeumeCore.Generic.ComputationViewLaws
import NeumeCore.Instances.BodyModelLaws
import NeumeCore.Instances.ScoreAdapterLaws

/-! 计算依赖与意图适用性的异质实例。图仅为算例，不定义任何合成阶段。 -/
set_option autoImplicit false
namespace NeumeCore.Instances.ComputationExamples
open NeumeCore.Generic

/-- 0 → 1，加一个独立节点 2。 -/
def graph : DependencyGraph where
  size := 3
  parents node := if node.val = 1 then [⟨0, by decide⟩] else []
  earlier node parent h := by
    split at h
    · simp only [List.mem_singleton] at h
      subst parent
      simp_all
    · simp at h

/-- drive 是计算事实，capacity 是另一独立计算的事实；annotation 不被读取。 -/
def bodyView : ComputationView graph BodyModel.ExplicitState Nat Nat where
  project state node :=
    if node.val = 0 then state.body.drive
    else if node.val = 2 then state.body.capacity else 0
  compute _ fact parents := fact + parents.sum

def bodyHost (node : Fin graph.size) (state : BodyModel.ExplicitState)
    (parents : List Nat) : Nat :=
  (if node.val = 0 then state.body.drive
   else if node.val = 2 then state.body.capacity else 0) + parents.sum

theorem bodyHost_realizes : bodyView.Realizes bodyHost := by
  intro node state parents
  rfl

/-- score 身份检查不钉音高；此计算却读取音高的精确坐标。歌词长度只是独立计算的示例。
这里只比较数值是否变化，并不把 MIDI 半音与频率比混作同一种乐理量。 -/
def scoreView : ComputationView graph ScoreAdapter.State Coord Coord where
  project state node :=
    if node.val = 0 then
      match state.note.pitch with
      | .midi semitones => semitones
      | .ratio ratio => ratio
    else if node.val = 2 then Int.ofNat ((state.note.lyric.getD "").length) else 0
  compute _ fact parents := fact + parents.sum

theorem body_annotation_preserves_result (state : BodyModel.ExplicitState)
    (annotation : String) (node : Fin graph.size) :
    bodyView.run state node = bodyView.run { state with annotation } node := by
  apply bodyView.run_unaffected
  have unchanged : bodyView.changed state { state with annotation } = fun _ => false := by
    funext n
    simp [ComputationView.changed, bodyView]
  rw [unchanged]
  exact affected_empty graph node

/-- 身份变化可令旧意图冲突，但这个视图不读取身份，计算仍保持。 -/
theorem score_identity_preserves_result (state : ScoreAdapter.State)
    (track : TrackId) (noteId : ElemId) (node : Fin graph.size) :
    scoreView.run state node =
      scoreView.run { state with track, note := { state.note with id := noteId } } node := by
  apply scoreView.run_unaffected
  have unchanged : scoreView.changed state
      { state with track, note := { state.note with id := noteId } } = fun _ => false := by
    funext n
    simp [ComputationView.changed, scoreView]
  rw [unchanged]
  exact affected_empty graph node

end NeumeCore.Instances.ComputationExamples

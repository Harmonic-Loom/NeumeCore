import NeumeCore.Instances.ScoreAdapter

set_option autoImplicit false

namespace NeumeCore.Instances.ScoreAdapter

open NeumeCore.Generic

/-- 适配器使用现有 base 的精确值，没有重新定义一个近似身份。 -/
theorem projection_is_existing_base (s : State) (target : Target) :
    dependencies.project s target = deriveScoreRegionV1 s.track s.note := rfl

/-- 一次性覆盖歌词、音高和绝对坐标变化；结论来自公共检查定理。 -/
theorem unrelated_edit_preserves_check (s : State) (lyric : Option String)
    (pitch : Pitch) (startTick endTick : Nat) (bound : BoundIntent Target ScoreRegionV1) :
    check dependencies s bound =
      check dependencies
        { s with note := { s.note with lyric, pitch, startTick, endTick } } bound :=
  check_of_same_facts dependencies _ _ bound rfl

/-- 换轨或换音符身份时，旧的绑定必定报告 baseChanged。 -/
theorem identity_change_conflicts (s t : State) (target : Target)
    (h : s.track ≠ t.track ∨ s.note.id ≠ t.note.id) :
    check dependencies t (bind dependencies s target) = .baseChanged := by
  have hne : dependencies.project t target ≠ dependencies.project s target := by
    intro heq
    rcases h with ht | hn
    · exact ht (congrArg ScoreRegionV1.trackId heq).symm
    · exact hn (congrArg ScoreRegionV1.noteId heq).symm
  simp only [check, Generic.bind]
  simp [hne]

end NeumeCore.Instances.ScoreAdapter

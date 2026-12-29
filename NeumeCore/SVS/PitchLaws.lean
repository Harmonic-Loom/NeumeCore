import NeumeCore.SVS.Pitch

/-!
# NeumeCore.PitchLaws

抽象音高构造与精确投影的基本定律：非法比例、零等分显式拒绝；精确投影
只在对应的精确域返回值，不会把另一侧的近似伪装成精确结果。
-/

set_option autoImplicit false

namespace NeumeCore

/-- 正频率比被接受为精确比例音高。 -/
theorem pitch_ofRatio_accepts_positive (value : Coord) (h : 0 < value) :
    Pitch.ofRatio value = .ok (.ratio value) := by
  simp [Pitch.ofRatio, h]

/-- 非正频率比显式拒绝，不静默截断或取绝对值。 -/
theorem pitch_ofRatio_rejects_nonpositive (value : Coord) (h : ¬ 0 < value) :
    Pitch.ofRatio value = .error (.nonPositiveRatio value) := by
  simp [Pitch.ofRatio, h]

/-- 零等分不能构成 EDO。 -/
theorem pitch_ofEdo_rejects_zero_divisions (step : Int) :
    Pitch.ofEdo 0 step = .error .zeroDivisions := by
  simp [Pitch.ofEdo]

/-- 正等分 N 的第 step 步得到精确的 `12 * step / N` 半音坐标。 -/
theorem pitch_ofEdo_accepts_positive_divisions (divisions : Nat) (step : Int)
    (h : divisions ≠ 0) :
    Pitch.ofEdo divisions step =
      .ok (.midi (Rat.divInt (12 * step) (divisions : Int))) := by
  simp [Pitch.ofEdo, h]

theorem pitch_exact_midi (semitones : Coord) :
    Pitch.exact (.midi semitones) = .midi semitones := rfl

theorem pitch_exact_ratio (ratio : Coord) :
    Pitch.exact (.ratio ratio) = .frequencyRatio ratio := rfl

theorem pitch_midi_has_no_ratio_projection (semitones : Coord) :
    Pitch.toFrequencyRatio? (.midi semitones) = none := rfl

theorem pitch_ratio_has_no_midi_projection (ratio : Coord) :
    Pitch.toMidi? (.ratio ratio) = none := rfl

/-- 精确投影保留抽象音高的精确域。 -/
theorem pitch_exact_preserves_projection (pitch : Pitch) :
    (pitch.exact.toMidi? = pitch.toMidi?) ∧
      (pitch.exact.toFrequencyRatio? = pitch.toFrequencyRatio?) := by
  cases pitch <;>
    simp [Pitch.exact, Pitch.toMidi?, Pitch.toFrequencyRatio?,
      PitchProjection.toMidi?, PitchProjection.toFrequencyRatio?]

end NeumeCore

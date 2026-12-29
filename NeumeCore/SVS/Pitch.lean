import NeumeCore.Temporal.Coord

/-!
# NeumeCore.Pitch

精确的抽象音高与精确投影，供 `PinNote.pitch` 等乐谱音高使用；MIDI 半音
整数不再是唯一的记谱音高。

- `Pitch.midi semitones`：12ET 半音坐标，值是精确有理数（`Coord`）。
  整数 MIDI 音号直接作为该坐标；EDO 的步进用 `12 * step / divisions`
  表达，因此 24-TET、31-TET 等仍是精确值。
- `Pitch.ratio ratio`：相对参考音（1/1）的精确频率比，用于纯律、五度相生律。
- `PitchProjection`：抽象音高能给出的精确投影。midi 型给出半音坐标，
  ratio 型给出频率比；另一侧的 Hz/MIDI 换算含指数或对数，由宿主在边界
  以参考频率和浮点完成，不进入本层。
-/

set_option autoImplicit false

namespace NeumeCore

/-- 构造抽象音高时的带标签错误。 -/
inductive PitchError where
  | nonPositiveRatio (value : Coord)
  | zeroDivisions
  deriving Repr, DecidableEq

/-- 精确的抽象音高。构造器不锁定律制；非法输入由 `ofRatio` / `ofEdo` 显式拒绝。 -/
inductive Pitch where
  | midi (semitones : Coord)
  | ratio (ratio : Coord)
  deriving Repr, DecidableEq

/-- 抽象音高的精确投影：MIDI 半音坐标或相对参考音的频率比。 -/
inductive PitchProjection where
  | midi (semitones : Coord)
  | frequencyRatio (ratio : Coord)
  deriving Repr, DecidableEq

namespace Pitch

/-- 相对 1/1 的有理频率比；零和负数显式拒绝。 -/
def ofRatio (value : Coord) : Except PitchError Pitch :=
  if 0 < value then .ok (.ratio value) else .error (.nonPositiveRatio value)

/-- N 等分八度中的第 `step` 步，投影为精确的 12ET 半音坐标 `12 * step / N`。 -/
def ofEdo (divisions : Nat) (step : Int) : Except PitchError Pitch :=
  if divisions = 0 then
    .error .zeroDivisions
  else
    .ok (.midi (Rat.divInt (12 * step) (divisions : Int)))

/-- 以音分给出的音高，投影为半音坐标 `cents / 100`。 -/
def ofCents (cents : Coord) : Pitch :=
  .midi (cents / 100)

/-- 抽象音高的精确投影；这是声明式的 `MIDI pitch or frequency` 分派。 -/
def exact : Pitch → PitchProjection
  | .midi semitones => .midi semitones
  | .ratio value => .frequencyRatio value

/-- 仅在精确等于 MIDI 半音坐标时返回值；纯律比例需由宿主近似。 -/
def toMidi? : Pitch → Option Coord
  | .midi semitones => some semitones
  | .ratio _ => none

/-- 仅在精确等于频率比时返回值；MIDI 半音坐标需由宿主近似。 -/
def toFrequencyRatio? : Pitch → Option Coord
  | .midi _ => none
  | .ratio value => some value

end Pitch

namespace PitchProjection

def toMidi? : PitchProjection → Option Coord
  | .midi semitones => some semitones
  | .frequencyRatio _ => none

def toFrequencyRatio? : PitchProjection → Option Coord
  | .midi _ => none
  | .frequencyRatio ratio => some ratio

end PitchProjection

end NeumeCore

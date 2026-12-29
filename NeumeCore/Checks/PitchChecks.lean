import NeumeCore.Checks.Support
import NeumeCore.SVS.PitchLaws

/-!
# NeumeCore.PitchChecks

抽象音高的可执行检查：精确比例、EDO 步进、纯律与五度相生律样例，
以及 `Pitch -> PitchProjection` 的精确 MIDI / 频率比分派。
-/

set_option autoImplicit false

namespace NeumeCore.PitchChecks

open NeumeCore.CheckSupport
open NeumeCore

private def q (num den : Int) : Coord := Rat.divInt num den

/-- 本套件用到的宿主回调（写入 conformance vector 的 `fixtures`）。 -/
def fixtures : List String := []

def run : IO Unit := do
  vec "P01 positive ratio accepted" "NeumeCore.Pitch.ofRatio" (q 3 2)
    Pitch.ofRatio
    (.ok (.ratio (q 3 2)))
  vec "P02 zero ratio rejected" "NeumeCore.Pitch.ofRatio" (0 : Coord)
    Pitch.ofRatio
    (.error (.nonPositiveRatio (0 : Coord)))
  vec "P03 negative ratio rejected" "NeumeCore.Pitch.ofRatio" (q (-3) 2)
    Pitch.ofRatio
    (.error (.nonPositiveRatio (q (-3) 2)))
  vec "P04 zero EDO divisions rejected" "NeumeCore.Pitch.ofEdo"
    ((0 : Nat), (1 : Int))
    (fun (divisions, step) => Pitch.ofEdo divisions step)
    (.error .zeroDivisions)
  vec "P05 12ET step is a semitone coordinate" "NeumeCore.Pitch.ofEdo"
    ((12 : Nat), (7 : Int))
    (fun (divisions, step) => Pitch.ofEdo divisions step)
    (.ok (.midi (7 : Coord)))
  vec "P06 24-TET first step is half a semitone" "NeumeCore.Pitch.ofEdo"
    ((24 : Nat), (1 : Int))
    (fun (divisions, step) => Pitch.ofEdo divisions step)
    (.ok (.midi (q 1 2)))
  vec "P07 31-TET fifth step is exact 60/31 semitones" "NeumeCore.Pitch.ofEdo"
    ((31 : Nat), (5 : Int))
    (fun (divisions, step) => Pitch.ofEdo divisions step)
    (.ok (.midi (q 60 31)))
  vec "P08 pure fifth is an exact frequency ratio" "NeumeCore.Pitch.exact"
    (Pitch.ratio (q 3 2)) Pitch.exact (.frequencyRatio (q 3 2))
  vec "P09 pure major third is the exact ratio 5/4" "NeumeCore.Pitch.exact"
    (Pitch.ratio (q 5 4)) Pitch.exact (.frequencyRatio (q 5 4))
  vec "P10 Pythagorean major third is the exact ratio 81/64" "NeumeCore.Pitch.exact"
    (Pitch.ratio (q 81 64)) Pitch.exact (.frequencyRatio (q 81 64))
  vec "P11 ratio has no exact MIDI projection" "NeumeCore.Pitch.toMidi?"
    (Pitch.ratio (q 3 2)) Pitch.toMidi? (none : Option Coord)
  vec "P12 MIDI has no exact frequency-ratio projection"
    "NeumeCore.Pitch.toFrequencyRatio?"
    (Pitch.midi (60 : Coord)) Pitch.toFrequencyRatio? (none : Option Coord)
  vec "P13 MIDI exact projection is its semitone coordinate" "NeumeCore.Pitch.exact"
    (Pitch.midi (q 19 2)) Pitch.exact (.midi (q 19 2))
  vec "P14 fifty cents are half a semitone" "NeumeCore.Pitch.ofCents"
    (q 50 1) Pitch.ofCents (.midi (q 1 2))

end NeumeCore.PitchChecks

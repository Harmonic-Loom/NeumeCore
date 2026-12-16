import NeumeCore.Generic.PinBindingLaws
import NeumeCore.SVS.PinTransfer
import NeumeCore.Checks.Support

set_option autoImplicit false

namespace NeumeCore.PinBindingChecks

open Generic.PinBinding
open PinLifecycle

private def check (name : String) (passed : Bool) : IO Unit :=
  NeumeCore.CheckSupport.checkBool name passed

structure Score where
  note : PinNote
  framesPerTick : Coord

def score : Adapter ElemId PinPayload Int ElemId Score (PinNote × Coord × PinPayload) PinTransfer.Error where
  align current target offset := if current.note.id == target then [offset] else []
  project current _ _ _ := current.note.id
  accepts := (· == ·)
  applicable current _ payload _ := match payload with
    | .scorePitchV2 points => PinTransfer.validate current.note points
    | _ => .error (.invalidPoints)
  artifactKey current _ payload := (current.note, current.framesPerTick, payload)

private inductive Intent where
  | harmonic (index : Nat)
  | frequency (hz : Nat)

private def overtone : Adapter Unit Intent Unit Unit Nat Nat (Nat × Intent) where
  align _ _ _ := [()]
  project _ _ _ _ := ()
  accepts := (· == ·)
  applicable fundamental _ intent _ :=
    let valid := match intent with
      | .harmonic index => decide (index > 0)
      | .frequency hz => fundamental != 0 && hz != 0 && hz % fundamental == 0
    if valid then .ok () else .error (fundamental, intent)
  artifactKey fundamental _ _ := fundamental

private def joint (fundamental : Nat) (intents : List (Unit × Intent × Unit)) : Except (List Nat) Unit :=
  let frequencies := intents.map fun (_, intent, _) => match intent with
    | .harmonic index => fundamental * index
    | .frequency hz => hz
  if frequencies.all (fun value => frequencies.head? == some value) then .ok () else .error frequencies

abbrev Frames := List Nat × List (Nat × Nat)

private def neighborhood (frames : List Nat) (span : Nat × Nat) : List Nat :=
  (frames.take (span.2 + 1)).drop (span.1 - 1)

def content : Adapter Unit Unit (Nat × Nat) (List Nat) Frames Frames Nat where
  align current _ _ := current.2
  project current _ _ span := neighborhood current.1 span
  accepts := (· == ·)
  applicable current _ _ span :=
    if span.1 < span.2 ∧ span.2 ≤ current.1.length then .ok () else .error current.1.length
  artifactKey current _ _ := (current.2.flatMap (neighborhood current.1), current.2)

/-- 本套件用到的宿主回调（写入 conformance vector 的 `fixtures`）。 -/
def fixtures : List String := []

def run : IO Unit := do
  let original : Score := ⟨⟨"note", 0, 480, 60, none, none, false⟩, 1/2⟩
  let pitch := Binding.mk "note" (PinPayload.scorePitchV2 [(120, 64)]) (0 : Int) "note"
  let cached := score.artifactKey original pitch.target pitch.payload
  check "NB01 tempo invalidates frames, not note ticks"
    (review score pitch cached { original with framesPerTick := 1/4 } == ⟨.accepted, true⟩)
  check "NB02 shorter note cannot express offset at its end"
    (decideBinding score pitch { original with note := { original.note with endTick := 120 } } == .inapplicable)
  check "NB03 replacement note is not a match"
    (decideBinding score pitch { original with note := { original.note with id := "other" } } == .missing)
  let harmonic := Binding.mk () (Intent.harmonic 2) () ()
  let absolute := Binding.mk () (Intent.frequency 400) () ()
  let feasible := fun fundamental pins => checkScope overtone fundamental pins joint
  check "NB04 harmonic and frequency agree initially" (feasible 200 [harmonic, absolute])
  check "NB05 individually possible intents can conflict together"
    (feasible 100 [harmonic] && feasible 100 [absolute] && !feasible 100 [harmonic, absolute])
  let token := Binding.mk () () (1, 2) [1, 2, 3]
  let key : Frames := ([1, 2, 3], [(1, 2)])
  check "NB06 outside receptive field remains fresh"
    (review content token key ([1, 2, 3, 99], [(1, 2)]) == ⟨.accepted, false⟩)
  check "NB07 neighbor changes support without touching selection"
    (review content token key ([9, 2, 3, 4], [(1, 2)]) == ⟨.needsRebind, true⟩)
  check "NB08 shifted span preserves local support"
    (review content token key ([0, 1, 2, 3], [(2, 3)]) == ⟨.transported (2, 3), true⟩)
  check "NB09 ambiguous spans are never silently chosen"
    (decideBinding content token ([1, 2, 3], [(1, 2), (0, 2)]) == .ambiguous (1, 2) (0, 2) [])

  let tempo := explain score pitch cached { original with framesPerTick := 1/4 }
  check "NB10 stale report retains both frame scales"
    (tempo.cached.2.1 == 1/2 && tempo.current.2.1 == 1/4 && tempo.summary == ⟨.accepted, true⟩)
  let short := { original with note := { original.note with endTick := 100 } }
  let rejection := inspectBinding score pitch short
  check "NB11 original lifecycle error retains offset and new length"
    (match rejection with
     | .rejected 0 (.pin (.pitchOffsetOutOfRange "note" 120 100)) => true
     | _ => false)
  check "NB12 changed support retains both neighborhoods"
    (inspectBinding content token ([9, 2, 3, 4], [(1, 2)]) == .changed (1, 2) [1, 2, 3] [9, 2, 3])
  check "NB13 transport retains both positions and projections"
    (inspectBinding content token ([0, 1, 2, 3], [(2, 3)]) == .matched (1, 2) (2, 3) [1, 2, 3] [1, 2, 3])

  let conflict := inspectScope overtone 100 [harmonic, absolute] joint
  check "NB14 conflicting frequencies retain input order"
    (conflict.result == .conflict [200, 400] && conflict.evidence.length == 2)
  let blocked := inspectScope overtone 150 [absolute, harmonic, absolute] joint
  check "NB15 blocked scope retains both failures and intervening success"
    (match blocked.result, blocked.evidence with
     | .blocked, [.rejected _ (150, .frequency 400), .matched .., .rejected _ (150, .frequency 400)] => true
     | _, _ => false)
  let shifted := inspectScope content ([0, 1, 2, 3], [(2, 3)]) [token] fun _ intents =>
    if intents == [((), (), (2, 3))] then .ok () else .error ()
  check "NB16 joint solver sees transported coordinates" (shifted.result == .applicable)
  let uncertain := inspectScope content ([1, 2, 3], [(1, 2), (0, 2)]) [token] fun _ _ => .error ()
  check "NB17 ambiguous binding blocks joint verdict without discarding candidates"
    (uncertain.result == .blocked && uncertain.evidence == [.ambiguous (1, 2) (0, 2) []])

end NeumeCore.PinBindingChecks

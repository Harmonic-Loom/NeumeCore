import NeumeCore.Generic.PinBindingLaws
import NeumeCore.SVS.PinTransfer
import NeumeCore.Checks.Support

set_option autoImplicit false

namespace NeumeCore.PinBindingChecks

open Generic.PinBinding
open PinLifecycle
open NeumeCore.CheckSupport

private def check (name : String) (passed : Bool) : IO Unit :=
  NeumeCore.CheckSupport.checkBool name passed

structure Score where
  note : PinNote
  framesPerTick : Coord
  deriving Repr, DecidableEq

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
  deriving Repr, DecidableEq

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
def fixtures : List String := ["joint"]

private def scoreReview (pin : Binding ElemId PinPayload Int ElemId)
    (cached : PinNote × Coord × PinPayload) (current : Score) : IO (Review Int) :=
  step "NeumeCore.Generic.PinBinding.review" (pin, cached, current)
    (fun (pin, cached, current) => review score pin cached current)

private def scoreDecide (pin : Binding ElemId PinPayload Int ElemId) (current : Score) :
    IO (Decision Int) :=
  step "NeumeCore.Generic.PinBinding.decideBinding" (pin, current)
    (fun (pin, current) => decideBinding score pin current)

private def scoreExplain (pin : Binding ElemId PinPayload Int ElemId)
    (cached : PinNote × Coord × PinPayload) (current : Score) :
    IO (Report Int ElemId PinTransfer.Error (PinNote × Coord × PinPayload)) :=
  step "NeumeCore.Generic.PinBinding.explain" (pin, cached, current)
    (fun (pin, cached, current) => explain score pin cached current)

private def scoreInspect (pin : Binding ElemId PinPayload Int ElemId) (current : Score) :
    IO (Evidence Int ElemId PinTransfer.Error) :=
  step "NeumeCore.Generic.PinBinding.inspectBinding" (pin, current)
    (fun (pin, current) => inspectBinding score pin current)

private def contentReview (pin : Binding Unit Unit (Nat × Nat) (List Nat))
    (cached : Frames) (current : Frames) : IO (Review (Nat × Nat)) :=
  step "NeumeCore.Generic.PinBinding.review" (pin, cached, current)
    (fun (pin, cached, current) => review content pin cached current)

private def contentDecide (pin : Binding Unit Unit (Nat × Nat) (List Nat))
    (current : Frames) : IO (Decision (Nat × Nat)) :=
  step "NeumeCore.Generic.PinBinding.decideBinding" (pin, current)
    (fun (pin, current) => decideBinding content pin current)

private def contentInspect (pin : Binding Unit Unit (Nat × Nat) (List Nat))
    (current : Frames) : IO (Evidence (Nat × Nat) (List Nat) Nat) :=
  step "NeumeCore.Generic.PinBinding.inspectBinding" (pin, current)
    (fun (pin, current) => inspectBinding content pin current)

private def overtoneCheck (fundamental : Nat) (pins : List (Binding Unit Intent Unit Unit)) :
    IO Bool :=
  step "NeumeCore.Generic.PinBinding.checkScope" (fundamental, pins)
    (fun (fundamental, pins) => checkScope overtone fundamental pins joint)

private def overtoneScope (fundamental : Nat) (pins : List (Binding Unit Intent Unit Unit)) :
    IO (ScopeReport Unit Unit (Nat × Intent) (List Nat)) :=
  step "NeumeCore.Generic.PinBinding.inspectScope" (fundamental, pins)
    (fun (fundamental, pins) => inspectScope overtone fundamental pins joint)

private def contentScope (current : Frames) (pins : List (Binding Unit Unit (Nat × Nat) (List Nat)))
    (jointName : String) : IO (ScopeReport (Nat × Nat) (List Nat) Nat Unit) :=
  step "NeumeCore.Generic.PinBinding.inspectScope" (current, pins, jointName)
    (fun (current, pins, jointName) =>
      match jointName with
      | "transported" =>
          inspectScope content current pins fun _ intents =>
            if intents == [((), (), (2, 3))] then .ok () else .error ()
      | _ => inspectScope content current pins fun _ _ => .error ())

def run : IO Unit := do
  let original : Score := ⟨⟨"note", 0, 480, .midi 60, none, none, false⟩, 1/2⟩
  let pitch := Binding.mk "note" (PinPayload.scorePitchV2 [(120, .midi 64)]) (0 : Int) "note"
  let cached := score.artifactKey original pitch.target pitch.payload
  let r01 ← scoreReview pitch cached { original with framesPerTick := 1/4 }
  check "NB01 tempo invalidates frames, not note ticks"
    (r01 == ⟨.accepted, true⟩)
  let d02 ← scoreDecide pitch { original with note := { original.note with endTick := 120 } }
  check "NB02 shorter note cannot express offset at its end"
    (d02 == .inapplicable)
  let d03 ← scoreDecide pitch { original with note := { original.note with id := "other" } }
  check "NB03 replacement note is not a match"
    (d03 == .missing)
  let harmonic := Binding.mk () (Intent.harmonic 2) () ()
  let absolute := Binding.mk () (Intent.frequency 400) () ()
  let c04 ← overtoneCheck 200 [harmonic, absolute]
  check "NB04 harmonic and frequency agree initially" c04
  let c05a ← overtoneCheck 100 [harmonic]
  let c05b ← overtoneCheck 100 [absolute]
  let c05c ← overtoneCheck 100 [harmonic, absolute]
  check "NB05 individually possible intents can conflict together"
    (c05a && c05b && !c05c)
  let token := Binding.mk () () (1, 2) [1, 2, 3]
  let key : Frames := ([1, 2, 3], [(1, 2)])
  let r06 ← contentReview token key ([1, 2, 3, 99], [(1, 2)])
  check "NB06 outside receptive field remains fresh"
    (r06 == ⟨.accepted, false⟩)
  let r07 ← contentReview token key ([9, 2, 3, 4], [(1, 2)])
  check "NB07 neighbor changes support without touching selection"
    (r07 == ⟨.needsRebind, true⟩)
  let r08 ← contentReview token key ([0, 1, 2, 3], [(2, 3)])
  check "NB08 shifted span preserves local support"
    (r08 == ⟨.transported (2, 3), true⟩)
  let d09 ← contentDecide token ([1, 2, 3], [(1, 2), (0, 2)])
  check "NB09 ambiguous spans are never silently chosen"
    (d09 == .ambiguous (1, 2) (0, 2) [])
  let tempo ← scoreExplain pitch cached { original with framesPerTick := 1/4 }
  check "NB10 stale report retains both frame scales"
    (tempo.cached.2.1 == 1/2 && tempo.current.2.1 == 1/4 && tempo.summary == ⟨.accepted, true⟩)
  let short := { original with note := { original.note with endTick := 100 } }
  let rejection ← scoreInspect pitch short
  check "NB11 original lifecycle error retains offset and new length"
    (match rejection with
     | .rejected 0 (.pin (.pitchOffsetOutOfRange "note" 120 100)) => true
     | _ => false)
  let i12 ← contentInspect token ([9, 2, 3, 4], [(1, 2)])
  check "NB12 changed support retains both neighborhoods"
    (i12 == .changed (1, 2) [1, 2, 3] [9, 2, 3])
  let i13 ← contentInspect token ([0, 1, 2, 3], [(2, 3)])
  check "NB13 transport retains both positions and projections"
    (i13 == .matched (1, 2) (2, 3) [1, 2, 3] [1, 2, 3])
  let conflict ← overtoneScope 100 [harmonic, absolute]
  check "NB14 conflicting frequencies retain input order"
    (conflict.result == .conflict [200, 400] && conflict.evidence.length == 2)
  let blocked ← overtoneScope 150 [absolute, harmonic, absolute]
  check "NB15 blocked scope retains both failures and intervening success"
    (match blocked.result, blocked.evidence with
     | .blocked, [.rejected _ (150, .frequency 400), .matched .., .rejected _ (150, .frequency 400)] => true
     | _, _ => false)
  let shifted ← contentScope ([0, 1, 2, 3], [(2, 3)]) [token] "transported"
  check "NB16 joint solver sees transported coordinates" (shifted.result == .applicable)
  let uncertain ← contentScope ([1, 2, 3], [(1, 2), (0, 2)]) [token] "reject"
  check "NB17 ambiguous binding blocks joint verdict without discarding candidates"
    (uncertain.result == .blocked && uncertain.evidence == [.ambiguous (1, 2) (0, 2) []])

end NeumeCore.PinBindingChecks

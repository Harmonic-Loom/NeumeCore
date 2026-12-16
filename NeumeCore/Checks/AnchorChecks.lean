import NeumeCore.Generic.Anchor
import NeumeCore.Checks.PinBindingChecks
import NeumeCore.Checks.Support

set_option autoImplicit false

namespace NeumeCore.AnchorChecks

open NeumeCore.Generic.Anchor
open NeumeCore.Generic.PinBinding
open NeumeCore.PinBindingChecks
open NeumeCore.CheckSupport
open NeumeCore.PinLifecycle

private def check (name : String) (passed : Bool) : IO Unit :=
  NeumeCore.CheckSupport.checkBool name passed

private def same {α : Type} [DecidableEq α] (left right : α) : Bool :=
  decide (left = right)

infixl:50 " ==? " => same

private def okOr {α E : Type} (what : String) : Except E α → IO α
  | .ok value => pure value
  | .error _ => throw (IO.userError what)

private abbrev ScoreCapture := Binding ElemId PinPayload Int ElemId

private def scoreAnchor :
    Interpreter ScoreCapture Score (Evidence Int ElemId PinTransfer.Error) where
  key := "check.scoreRegionV1"
  version := 1
  validate := fun _ => .ok ()
  evaluate := fun pin context => inspectBinding score pin context

private abbrev ContentCapture := Binding Unit Unit (Nat × Nat) (List Nat)

private abbrev ContentEvidence := Evidence (Nat × Nat) (List Nat) Nat

private def contentAnchor :
    Interpreter ContentCapture Frames ContentEvidence where
  key := "check.localFeatureV1"
  version := 1
  validate := fun pin =>
    if pin.support.isEmpty then .error "empty support" else .ok ()
  evaluate := fun pin context => inspectBinding content pin context

private def scoreRegistry := [scoreAnchor]
private def contentRegistry := [contentAnchor]

private inductive ArchiveCommand where
  | save (description : Description ContentCapture) (label : String)
  | cite (reference : String)
  deriving Repr, DecidableEq

private structure ArchiveState where
  saved : List (Description ContentCapture) := []
  citations : List String := []
  operations : List ArchiveCommand := []
  deriving Repr, DecidableEq

private def archiveExec (state : ArchiveState) :
    ArchiveCommand → Except String (ArchiveState × ArchiveCommand)
  | .save description label =>
      .ok ({ state with
        saved := description :: state.saved
        operations := .save description label :: state.operations },
        .save description label)
  | .cite reference =>
      .ok ({ state with
        citations := reference :: state.citations
        operations := .cite reference :: state.operations },
        .cite reference)

/-- 本套件用到的宿主回调（写入 conformance vector 的 `fixtures`）。 -/
def fixtures : List String := []

def run : IO Unit := do
  -- 5A：直接求值与经同一个 bind 入口求值得到同样的完整证据。
  let original : Score := ⟨⟨"note", 0, 480, 60, none, none, false⟩, 1/2⟩
  let pitch : ScoreCapture :=
    Binding.mk "note" (PinPayload.scorePitchV2 [(120, 64)]) (0 : Int) "note"
  let scoreSaved : Description ScoreCapture :=
    { interpreter := "check.scoreRegionV1", version := 1, capture := pitch }
  let scoreDirect := inspectBinding score pitch original
  let scoreBound := evaluate scoreRegistry scoreSaved original
  check "A01 bound structural reference equals direct evaluation"
    (scoreBound ==? .ok scoreDirect &&
     scoreBound ==? .ok (.matched 0 0 "note" "note"))

  let short := { original with note := { original.note with endTick := 100 } }
  let rejection := inspectBinding score pitch short
  check "A02 bound rejection keeps the original lifecycle error and position"
    (evaluate scoreRegistry scoreSaved short ==? .ok rejection &&
     rejection ==? .rejected 0 (.pin (.pitchOffsetOutOfRange "note" 120 100)))

  let token : ContentCapture := Binding.mk () () (1, 2) [1, 2, 3]
  let featureSaved : Description ContentCapture :=
    { interpreter := "check.localFeatureV1", version := 1, capture := token }
  let changedContext : Frames := ([9, 2, 3, 4], [(1, 2)])
  let changed := inspectBinding content token changedContext
  check "A03 bound local feature equals direct evaluation and keeps both neighborhoods"
    (evaluate contentRegistry featureSaved changedContext ==? .ok changed &&
     changed ==? .changed (1, 2) [1, 2, 3] [9, 2, 3])

  let movedContext : Frames := ([0, 1, 2, 3], [(2, 3)])
  let moved := inspectBinding content token movedContext
  check "A04 bound local feature preserves transported candidate coordinates"
    (evaluate contentRegistry featureSaved movedContext ==? .ok moved &&
     moved ==? .matched (1, 2) (2, 3) [1, 2, 3] [1, 2, 3])

  -- 5B：解析失败是独立的错误，不伪装成证据变化。
  let noRegistry : List (Interpreter ContentCapture Frames ContentEvidence) := []
  check "A05 missing interpreter is a resolution failure, not changed evidence"
    (evaluate noRegistry featureSaved changedContext ==?
      .error (.missingInterpreter "check.localFeatureV1"))

  let newer : Description ContentCapture := { featureSaved with version := 2 }
  check "A06 unsupported version is distinct and never falls back to the current version"
    (evaluate contentRegistry newer changedContext ==?
      .error (.unsupportedVersion "check.localFeatureV1" 2))

  let other := { contentAnchor with validate := fun _ => .error "conflicting registration" }
  check "A06a duplicate registration fails before validation in either order"
    ([ [contentAnchor, other], [other, contentAnchor] ].all fun registry =>
      evaluate registry featureSaved changedContext ==? .error (.duplicateInterpreter contentAnchor.key 1))
  check "A06b a different version does not shadow the requested interpreter"
    (evaluate [{ other with version := 2 }, contentAnchor] featureSaved changedContext ==? .ok changed)
  let malformed : Description ContentCapture :=
    { featureSaved with capture := { token with support := [] } }
  check "A07 invalid capture is distinct from feature change"
    (evaluate contentRegistry malformed changedContext ==?
      .error (.invalidCapture "check.localFeatureV1" 1 "empty support"))

  -- 5B：描述数据（不是闭包）穿过 History 快照、恢复、撤销、重做。
  let h0 : History ArchiveState ArchiveCommand := History.new {} 2 16
  let saveCommand := ArchiveCommand.save featureSaved "capture"
  let h1 ← okOr "history save" <| History.run archiveExec h0 saveCommand none (some "capture")
  let beforeRestore := evaluate contentRegistry featureSaved changedContext
  let snapshot := History.toSnapshot h1
  let restored ← okOr "history restore" <| History.restore archiveExec snapshot
  let restoredDescription := restored.present.saved.head?.getD featureSaved
  check "A08 saved description survives snapshot/restore with identical evidence"
    (restored.present.saved ==? [featureSaved] &&
     restored.present.operations ==? [saveCommand] &&
     History.toSnapshot restored ==? snapshot &&
     evaluate contentRegistry restoredDescription changedContext ==? beforeRestore)

  let undone ← okOr "history undo" <| History.undo archiveExec h1
  let redone ← okOr "history redo" <| History.redo archiveExec undone
  check "A09 undo removes the capture and redo restores the same data and evidence"
    (undone.present.saved ==? [] &&
     redone.present.saved ==? [featureSaved] &&
     redone.present.operations ==? [saveCommand] &&
     evaluate contentRegistry (redone.present.saved.head?.getD featureSaved) changedContext ==?
       beforeRestore)

  let missingAfterRestore :=
    evaluate noRegistry restoredDescription changedContext
  let savedRecord := (History.lookupNode restored.nodes 1).map (fun node => node.record)
  check "A10 removing the interpreter still leaves the raw description and operation record readable"
    (missingAfterRestore ==? .error (.missingInterpreter "check.localFeatureV1") &&
     restoredDescription ==? featureSaved &&
     savedRecord ==? some (some saveCommand))

  let badSnapshot := { snapshot with cursor := snapshot.seq + 1 }
  let failedRestore := History.restore archiveExec badSnapshot
  check "A11 failed restore does not overwrite the anchor or turn into a feature change"
    (failedRestore ==?
       .error (.invalidWindow snapshot.rootSeq (snapshot.seq + 1) snapshot.seq) &&
     h1.present.saved ==? [featureSaved] &&
     evaluate contentRegistry featureSaved changedContext ==? beforeRestore)

  let h2 ← okOr "history cite" <|
    History.run archiveExec h1 (ArchiveCommand.cite "reference-1") none (some "cite")
  let cited ← okOr "history restore citation" <| History.restore archiveExec (History.toSnapshot h2)
  check "A12 adding a creation citation changes neither the saved anchor nor its evidence"
    (cited.present.saved ==? h1.present.saved &&
     cited.present.citations ==? ["reference-1"] &&
     evaluate contentRegistry (cited.present.saved.head?.getD featureSaved) changedContext ==?
       beforeRestore)

  -- 5D：组合保留全部有序子证据；优先级固定为歧义 > 缺失 > 拒绝 > 需重绑。
  let ordered : Condition Nat Unit String := Condition.allOf (.leaf (Evidence.matched 1 1 () ()))
    [.leaf (Evidence.rejected 3 "not applicable"), .leaf (Evidence.missing 2)]
  check "A13 AllOf retains all ordered evidence without stopping at the first failure"
    (ordered.evidence ==?
       [Evidence.matched 1 1 () (), Evidence.rejected 3 "not applicable", Evidence.missing 2] &&
     ordered.summary ==? .missing 2)

  let withAmbiguous : Condition Nat Unit String := Condition.allOf (.leaf (Evidence.missing 1))
    [.leaf (Evidence.ambiguous 4 5 [6]), .leaf (Evidence.rejected 3 "not applicable")]
  check "A14 AllOf priority reports ambiguity over missing and rejection"
    (withAmbiguous.summary ==? .ambiguous 4 5 [6] &&
     withAmbiguous.evidence.length == 3 &&
     withAmbiguous.evidence.head? ==?
       some (Evidence.missing (Position := Nat) (Support := Unit) (Failure := String) 1))

  let rejectedFirst : Condition Nat Unit String := Condition.allOf (.leaf (Evidence.changed 2 () ()))
    [.leaf (Evidence.rejected 3 "not applicable")]
  check "A15 AllOf priority reports rejection over needs-rebind"
    (rejectedFirst.summary ==? .inapplicable 3)

  let adjacent : Condition Nat Unit String := Condition.allOf (.leaf (Evidence.matched 1 1 () ()))
    [.leaf (Evidence.matched 2 2 () ())]
  check "A16 AllOf reports ambiguity when successful conditions point at different positions"
    (adjacent.summary ==? .ambiguous 1 2 [])

  let alternatives : Condition Nat Unit String :=
    Condition.anyOf (.leaf (Evidence.matched 1 1 () ()))
    [.leaf (Evidence.matched 1 1 () ()), .leaf (Evidence.missing 9)]
  check "A17 AnyOf keeps collecting after its first success"
    (alternatives.evidence.length == 3 && alternatives.summary ==? .matched 1 1)

  let divergent : Condition Nat Unit String := Condition.anyOf (.leaf (Evidence.matched 1 1 () ()))
    [.leaf (Evidence.matched 1 2 () ())]
  check "A18 AnyOf does not pick the first of two successful positions"
    (divergent.summary ==? .ambiguous 1 2 [])

  let withAmbiguousAlternative : Condition Nat Unit String :=
    Condition.anyOf (.leaf (Evidence.matched 1 1 () ()))
    [.leaf (Evidence.ambiguous 2 3 [])]
  check "A19 an ambiguous alternative blocks even when another alternative matched"
    (withAmbiguousAlternative.summary ==? .ambiguous 2 3 [])

  let failedAlternatives : Condition Nat Unit String :=
    Condition.anyOf (.leaf (Evidence.rejected 1 "not applicable"))
    [.leaf (Evidence.missing 2)]
  check "A20 AnyOf failure priority reports missing over rejection"
    (failedAlternatives.summary ==? .missing 2)

  let lateSuccess : Condition Nat Unit String := Condition.anyOf (.leaf (Evidence.missing 1))
    [.leaf (Evidence.matched 1 1 () ()), .leaf (Evidence.matched 1 1 () ())]
  check "A21 AnyOf reaches a later success after an early failure"
    (lateSuccess.summary ==? .matched 1 1 && lateSuccess.evidence.length == 3)

  let blockedGate : Guarded Nat Unit String :=
    { gate := Gate.allOf (.leaf (Evidence.rejected 1 "gate"))
        [.leaf (Evidence.missing 2)]
      choice := some (Condition.leaf (Evidence.matched 1 1 () ())) }
  check "A22 a failed mandatory gate blocks success in the alternative and keeps both evidences"
    (blockedGate.summary ==? .missing 2 && !blockedGate.executes &&
     blockedGate.evidence ==?
       [Evidence.rejected 1 "gate", Evidence.missing 2,
        Evidence.matched 1 1 () ()])

  let openGate : Guarded Nat Unit String :=
    { gate := Gate.leaf (Evidence.matched 1 1 () ())
      choice := some (Condition.leaf (Evidence.matched 1 1 () ())) }
  check "A23 a satisfied mandatory gate lets the alternative execute"
    (openGate.summary ==? .matched 1 1 && openGate.executes &&
     openGate.evidence.length == 2)

end NeumeCore.AnchorChecks

/-! 批量重签的纯计划：失败保留原条目，成功才产生删除/挂载对，每项都有报告。 -/

set_option autoImplicit false

namespace NeumeCore.Generic

structure RepatchPolicy (Input Candidate Drop Attach Report Error : Type) where
  attempt : Input → Except Error Candidate
  discard : Input → Drop
  attachment : Candidate → Attach
  succeeded : Input → Candidate → Report
  degraded : Input → Error → Report

structure RepatchBatch (Drop Attach Report : Type) where
  discards : List Drop
  attaches : List Attach
  reports : List Report
  deriving Repr, DecidableEq

def planReplacementsAux {I C D A R E : Type} (p : RepatchPolicy I C D A R E)
    (discards : List D) (attaches : List A) (reports : List R) :
    List I → RepatchBatch D A R
  | [] => ⟨discards.reverse, attaches.reverse, reports.reverse⟩
  | input :: rest =>
      match p.attempt input with
      | .ok candidate =>
          planReplacementsAux p (p.discard input :: discards)
            (p.attachment candidate :: attaches) (p.succeeded input candidate :: reports) rest
      | .error err =>
          planReplacementsAux p discards attaches (p.degraded input err :: reports) rest

def planReplacements {I C D A R E : Type} (p : RepatchPolicy I C D A R E)
    (inputs : List I) : RepatchBatch D A R := planReplacementsAux p [] [] [] inputs

def replacementReport {I C D A R E : Type} (p : RepatchPolicy I C D A R E) (input : I) : R :=
  match p.attempt input with
  | .ok candidate => p.succeeded input candidate
  | .error err => p.degraded input err

/-- 不额外引入去重或 upsert；严格保留幸存条目次序并追加新条目。 -/
def replaceItems {Item Key : Type} [DecidableEq Key] (key : Item → Key)
    (items : List Item) (discards : List Key) (attaches : List Item) : List Item :=
  items.filter (fun item => !(key item ∈ discards)) ++ attaches

end NeumeCore.Generic

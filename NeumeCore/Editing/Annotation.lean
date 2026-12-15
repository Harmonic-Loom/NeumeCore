import NeumeCore.Editing.History

set_option autoImplicit false

namespace NeumeCore.Editing

structure Annotation (Ref : Type) where
  text : String
  source : Option Ref := none
  deriving Repr, DecidableEq

inductive SourceStatus (Ref : Type) where
  | unspecified
  | available (source : Ref)
  | unavailable (source : Ref)
  deriving Repr, DecidableEq

def Annotation.status {Ref : Type} (annotation : Annotation Ref) (available : Ref → Bool) :
    SourceStatus Ref :=
  match annotation.source with
  | none => .unspecified
  | some source => if available source then .available source else .unavailable source

def referenceCandidates {Ref : Type} [DecidableEq Ref] (recentFirst : List Ref)
    (available : Ref → Bool) : List Ref :=
  (recentFirst.filter available).eraseDups

end NeumeCore.Editing

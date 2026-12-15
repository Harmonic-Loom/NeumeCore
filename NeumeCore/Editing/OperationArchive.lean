import NeumeCore.Editing.History

set_option autoImplicit false

namespace NeumeCore.Editing

structure OperationArchive (State Command : Type) where
  nodes : NodeMap State Command := []
  deriving Repr, DecidableEq

namespace OperationArchive

variable {State Command Failure : Type}

def revisit (archive : OperationArchive State Command)
    (exec : State → Command → Except Failure (State × Command))
    (history : History State Command) (node : NodeId) : Except (HistoryError Failure) State :=
  match History.lookupNode archive.nodes node with
  | none => History.stateAt exec history node
  | some _ => History.stateAt exec { history with nodes := archive.nodes } node

def named (archive : OperationArchive State Command) (label : String) : List NodeId :=
  archive.nodes.filterMap fun (node, entry) =>
    if entry.record.isSome && entry.label == some label then some node else none

def record (archive : OperationArchive State Command) (before after : History State Command)
    (command : Command) (label : Option String) : OperationArchive State Command :=
  let parent := before.cursor
  let nodes := if (History.lookupNode archive.nodes parent).isSome then archive.nodes else
    (parent, ⟨none, none, some before.present, none⟩) :: archive.nodes
  let committed := History.lookupNode after.nodes after.cursor
  let entry : TreeNode State Command :=
    { parent := some parent, record := some ((committed.bind (·.record)).getD command),
      checkpoint := committed.bind (·.checkpoint), label := label }
  ⟨(after.cursor, entry) :: nodes⟩

def parentOf (archive : OperationArchive State Command) (history : History State Command)
    (node : NodeId) : Option NodeId :=
  ((History.lookupNode archive.nodes node).bind (·.parent)) <|>
    ((History.lookupNode history.nodes node).bind (·.parent))

inductive Origin where
  | changedAt (node : NodeId)
  | baseline (node : NodeId)
  | mismatch
  | unavailable
  | derived
  deriving Repr, DecidableEq

def origin (archive : OperationArchive State Command)
    (exec : State → Command → Except Failure (State × Command))
    (history : History State Command) (probe : NodeId → State → Option Bool)
    (node : NodeId) : Origin :=
  match (archive.revisit exec history node).toOption.bind (probe node) with
  | none => .unavailable
  | some false => .mismatch
  | some true =>
    match archive.parentOf history node with
    | none => .baseline node
    | some parent =>
      if _earlier : parent < node then
        match archive.origin exec history probe parent with
        | .mismatch => .changedAt node
        | result => result
      else .unavailable
termination_by node

def descendsFrom (archive : OperationArchive State Command) (history : History State Command)
    (ancestor node : NodeId) : Bool :=
  if node == ancestor then true else
  match archive.parentOf history node with
  | none => false
  | some parent => if _earlier : parent < node then archive.descendsFrom history ancestor parent else false
termination_by node

end OperationArchive
end NeumeCore.Editing

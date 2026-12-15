import NeumeCore.Editing.OperationArchive

set_option autoImplicit false

namespace NeumeCore.Editing.OperationArchive

variable {State Command Failure : Type} (archive : OperationArchive State Command)
    (exec : State → Command → Except Failure (State × Command))

theorem revisit_archived (before after : History State Command) (node : NodeId)
    (known : (History.lookupNode archive.nodes node).isSome) :
    archive.revisit exec before node = archive.revisit exec after node := by
  cases found : History.lookupNode archive.nodes node with
  | none => simp [found] at known
  | some entry => simp only [revisit, found]; rfl

theorem revisit_materialized (history : History State Command) (node : NodeId) (state : State)
    (known : (History.lookupNode archive.nodes node).isSome) :
    archive.revisit exec history node = .ok state ↔
      History.materializeAt exec archive.nodes node = some state := by
  cases found : History.lookupNode archive.nodes node with
  | none => simp [found] at known
  | some entry =>
    cases result : History.materializeAt exec archive.nodes node <;>
      simp [revisit, found, History.stateAt, result]

theorem record_parent (before after : History State Command) (command : Command) (label : Option String) :
    (archive.record before after command label).parentOf after after.cursor = some before.cursor := by
  simp [record, parentOf, History.lookupNode]

theorem unchanged_origin (history : History State Command) (probe : NodeId → State → Option Bool)
    (node parent : NodeId) (earlier : parent < node) (edge : archive.parentOf history node = some parent)
    (same : (archive.revisit exec history node).toOption.bind (probe node) = some true)
    (prior : archive.origin exec history probe parent ≠ .mismatch) :
    archive.origin exec history probe node = archive.origin exec history probe parent := by
  rw [origin]
  simp only [same, edge, earlier, ↓reduceDIte]

private theorem materialize_extend (old newer : NodeMap State Command)
    (retained : ∀ key entry, History.lookupNode old key = some entry →
      History.lookupNode newer key = some entry) (node : NodeId) (state : State)
    (original : History.materializeAt exec old node = some state) :
    History.materializeAt exec newer node = some state := by
  rw [History.materializeAt] at original ⊢
  cases found : History.lookupNode old node with
  | none => simp [found] at original
  | some entry =>
    rw [found] at original
    rw [retained node entry found]
    cases checkpoint : entry.checkpoint with
    | some snapshot => simpa only [checkpoint] using original
    | none =>
      cases parent : entry.parent with
      | none => simp [checkpoint, parent] at original
      | some previous =>
        cases cmd : entry.record with
        | none => simp [checkpoint, parent, cmd] at original
        | some command =>
          by_cases earlier : previous < node
          · cases result : History.materializeAt exec old previous with
            | none => simp [checkpoint, parent, cmd, earlier, result] at original
            | some prior =>
              have preserved := materialize_extend old newer retained previous prior result
              simp only [checkpoint, parent, cmd, earlier, ↓reduceDIte, result] at original
              simpa only [checkpoint, parent, cmd, earlier, ↓reduceDIte, preserved] using original
          · simp [checkpoint, parent, cmd, earlier] at original
termination_by node

theorem record_revisit (before after : History State Command) (command : Command) (label : Option String)
    (later : before.cursor < after.cursor)
    (fresh : History.lookupNode archive.nodes after.cursor = none)
    (consistent : (History.lookupNode archive.nodes before.cursor).isSome →
      History.materializeAt exec archive.nodes before.cursor = some before.present)
    (committed : let entry := History.lookupNode after.nodes after.cursor
                 match entry.bind (·.checkpoint) with
                 | some snapshot => snapshot = after.present
                 | none => ∃ resolved, exec before.present ((entry.bind (·.record)).getD command) =
                     .ok (after.present, resolved)) :
    let updated := archive.record before after command label
    updated.revisit exec after after.cursor = .ok after.present ∧
      ∀ node state, History.materializeAt exec archive.nodes node = some state →
        updated.revisit exec after node = .ok state := by
  let updated := archive.record before after command label
  have keep : ∀ key entry, History.lookupNode archive.nodes key = some entry →
      History.lookupNode updated.nodes key = some entry := by
    intro key entry found
    have different : after.cursor ≠ key := by intro equal; subst key; simp [fresh] at found
    by_cases same : before.cursor = key
    · subst key; simp [updated, record, History.lookupNode, different, found]
    · simp only [updated, record, History.lookupNode, different, ↓reduceIte]
      split <;> simp [History.lookupNode, same, found]
  have parent : History.materializeAt exec updated.nodes before.cursor = some before.present := by
    cases old : History.lookupNode archive.nodes before.cursor with
    | some entry => exact materialize_extend exec _ _ keep _ _ (consistent (by simp [old]))
    | none =>
      rw [History.materializeAt]
      simp [updated, record, History.lookupNode, old, Nat.ne_of_gt later]
  constructor
  · apply (revisit_materialized updated exec after after.cursor after.present (by
      simp [updated, record, History.lookupNode])).mpr
    rw [History.materializeAt]
    cases cp : (History.lookupNode after.nodes after.cursor).bind (·.checkpoint) with
    | some snapshot =>
      simp only [cp] at committed
      simp [updated, record, History.lookupNode, cp, committed]
    | none =>
      simp only [cp] at committed
      obtain ⟨resolved, replayed⟩ := committed
      simp only [updated, record, cp] at parent
      simp [updated, record, History.lookupNode, cp, later, parent, replayed]
  · intro node state previous
    have known : (History.lookupNode updated.nodes node).isSome := by
      cases old : History.lookupNode archive.nodes node with
      | none => rw [History.materializeAt, old] at previous; contradiction
      | some entry => simp [keep _ _ old]
    exact (revisit_materialized updated exec after node state known).mpr
      (materialize_extend exec _ _ keep _ _ previous)

end NeumeCore.Editing.OperationArchive

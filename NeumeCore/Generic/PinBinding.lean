set_option autoImplicit false

namespace NeumeCore.Generic.PinBinding

structure Binding (Target Payload Position Support : Type) where
  target : Target
  payload : Payload
  position : Position
  support : Support
  deriving Repr, DecidableEq

inductive Decision (Position : Type) where
  | missing
  | ambiguous (first second : Position) (rest : List Position)
  | needsRebind
  | inapplicable
  | accepted
  | transported (position : Position)
  deriving Repr, DecidableEq

structure Review (Position : Type) where
  decision : Decision Position
  stale : Bool
  deriving Repr, DecidableEq

variable {Target Payload Position Support Context Key : Type}

structure Adapter (Target Payload Position Support Context Key Failure : Type) where
  align : Context → Target → Position → List Position
  project : Context → Target → Payload → Position → Support
  accepts : Support → Support → Bool
  applicable : Context → Target → Payload → Position → Except Failure Unit
  artifactKey : Context → Target → Payload → Key

variable {Failure : Type}

inductive Evidence (Position Support Failure : Type) where
  | missing (original : Position)
  | ambiguous (first second : Position) (rest : List Position)
  | changed (position : Position) (expected observed : Support)
  | rejected (position : Position) (reason : Failure)
  | matched (original position : Position) (expected observed : Support)
  deriving Repr, DecidableEq

def Evidence.decision [DecidableEq Position] : Evidence Position Support Failure → Decision Position
  | .missing _ => .missing
  | .ambiguous first second rest => .ambiguous first second rest
  | .changed .. => .needsRebind
  | .rejected .. => .inapplicable
  | .matched original position _ _ => if position = original then .accepted else .transported position

def inspectAligned (original position : Position) (expected observed : Support)
    (accepts : Support → Support → Bool) (check : Unit → Except Failure Unit) :
    Evidence Position Support Failure :=
  if !accepts expected observed then .changed position expected observed
  else match check () with
    | .error reason => .rejected position reason
    | .ok () => .matched original position expected observed

def inspectBinding (adapter : Adapter Target Payload Position Support Context Key Failure)
    (pin : Binding Target Payload Position Support) (current : Context) : Evidence Position Support Failure :=
  match adapter.align current pin.target pin.position with
  | [] => .missing pin.position
  | first :: second :: rest => .ambiguous first second rest
  | [position] =>
    let observed := adapter.project current pin.target pin.payload position
    inspectAligned pin.position position pin.support observed adapter.accepts
      (fun _ => adapter.applicable current pin.target pin.payload position)

def decideBinding [DecidableEq Position]
    (adapter : Adapter Target Payload Position Support Context Key Failure)
    (pin : Binding Target Payload Position Support) (current : Context) : Decision Position :=
  (inspectBinding adapter pin current).decision

structure Report (Position Support Failure Key : Type) where
  evidence : Evidence Position Support Failure
  cached : Key
  current : Key
  deriving Repr, DecidableEq

def explain (adapter : Adapter Target Payload Position Support Context Key Failure)
    (pin : Binding Target Payload Position Support) (cached : Key) (current : Context) :
    Report Position Support Failure Key :=
  ⟨inspectBinding adapter pin current, cached, adapter.artifactKey current pin.target pin.payload⟩

def Report.summary [DecidableEq Position] [DecidableEq Key]
    (report : Report Position Support Failure Key) : Review Position :=
  ⟨report.evidence.decision, decide (report.cached ≠ report.current)⟩

def review [DecidableEq Position] [DecidableEq Key]
    (adapter : Adapter Target Payload Position Support Context Key Failure)
    (pin : Binding Target Payload Position Support) (cached : Key) (current : Context) : Review Position :=
  (explain adapter pin cached current).summary

inductive ScopeResult (Conflict : Type) where
  | blocked
  | conflict (reason : Conflict)
  | applicable
  deriving Repr, DecidableEq

structure ScopeReport (Position Support Failure Conflict : Type) where
  evidence : List (Evidence Position Support Failure)
  result : ScopeResult Conflict
  deriving Repr, DecidableEq

variable {Conflict : Type}

def inspectScope
    (adapter : Adapter Target Payload Position Support Context Key Failure)
    (current : Context) (pins : List (Binding Target Payload Position Support))
    (joint : Context → List (Target × Payload × Position) → Except Conflict Unit) :
    ScopeReport Position Support Failure Conflict :=
  let evidence := pins.map fun pin => inspectBinding adapter pin current
  let resolved := (pins.zip evidence).mapM fun (pin, item) =>
    match item with
    | .matched _ position _ _ => some (pin.target, pin.payload, position)
    | _ => none
  match resolved with
  | none => ⟨evidence, .blocked⟩
  | some intents => match joint current intents with
    | .error reason => ⟨evidence, .conflict reason⟩
    | .ok () => ⟨evidence, .applicable⟩

def checkScope (adapter : Adapter Target Payload Position Support Context Key Failure)
    (current : Context) (pins : List (Binding Target Payload Position Support))
    (joint : Context → List (Target × Payload × Position) → Except Conflict Unit) : Bool :=
  match (inspectScope adapter current pins joint).result with
  | .applicable => true
  | _ => false

def checkOrRedirect {Value Reason : Type} (check : Value → Except Reason Unit)
    (redirect : Value → Option Value) (payload : Value) : Except Reason (Value × Bool) :=
  match check payload with
  | .ok () => .ok (payload, false)
  | .error reason =>
      match redirect payload with
      | none => .error reason
      | some rewritten =>
          match check rewritten with
          | .ok () => .ok (rewritten, true)
          | .error _ => .error reason

abbrev exactSupport (expected observed : String) : Bool := expected == observed

end NeumeCore.Generic.PinBinding

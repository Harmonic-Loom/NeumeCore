import NeumeCore.Generic.Curve

/-!
# NeumeCore.Generic.CurveChannel

通用通道注册表与分桶合并协议。公共层不认识 Pitch、MIDI 或音素，也不硬编码任何
通道字符串；通道一律以 `String` id 表示，并在此注册表中解析出实例规格后调用回调。
-/

set_option autoImplicit false

namespace NeumeCore.Generic.CurveChannel

abbrev BucketMap (Target Lowered : Type) := List (String × List (Target × Lowered))

inductive RegistryError where
  | unknownChannel (channel : String)
  | duplicateChannel (channel : String)
  | unsupportedPayload
  deriving Repr, DecidableEq

structure Spec (Ctx Target Payload Desc Base Lowered FrameOut Err ProjErr : Type) where
  id : String
  «matches» : Payload → Bool
  describe : Payload → Except Err Desc
  deriveBase : Ctx → Target → Desc → Except Err Base
  supportAnchorKey : String
  expressible : Ctx → Target → Payload → Except Err Unit
  redirect : Ctx → Target → Payload → Option Payload := fun _ _ _ => none
  lower : Ctx → Target → Payload → Except Err Lowered
  mergeBucket : List (Target × Lowered) → Target → Lowered → Except Err (List (Target × Lowered))
  projectFrames : Ctx → Target → Payload → Except ProjErr (List FrameOut)
  requiresProbe : Bool := false
  isModelOutput : Payload → Bool := fun _ => false

variable {Ctx Target Payload Desc Base Lowered FrameOut Err ProjErr : Type}

variable {Key Value : Type}

def assocLookup [DecidableEq Key] (xs : List (Key × Value)) (key : Key) : Option Value :=
  match xs with
  | [] => none
  | (k, v) :: rest => if k = key then some v else assocLookup rest key

def assocPut [DecidableEq Key] (xs : List (Key × Value)) (key : Key) (value : Value) :
    List (Key × Value) :=
  match xs with
  | [] => [(key, value)]
  | (k, v) :: rest => if k = key then (key, value) :: rest else (k, v) :: assocPut rest key value

def resolve (onError : RegistryError → Err)
    (registry : List (Spec Ctx Target Payload Desc Base Lowered FrameOut Err ProjErr))
    (channel : String) : Except Err (Spec Ctx Target Payload Desc Base Lowered FrameOut Err ProjErr) :=
  match registry.filter fun s => s.id == channel with
  | [] => .error (onError (.unknownChannel channel))
  | [s] => .ok s
  | _ => .error (onError (.duplicateChannel channel))

def describePayload (onError : RegistryError → Err)
    (registry : List (Spec Ctx Target Payload Desc Base Lowered FrameOut Err ProjErr))
    (channel : String) (payload : Payload) : Except Err Desc :=
  (resolve onError registry channel).bind fun s => s.describe payload

def deriveBase (onError : RegistryError → Err)
    (registry : List (Spec Ctx Target Payload Desc Base Lowered FrameOut Err ProjErr))
    (ctx : Ctx) (target : Target) (channel : String) (desc : Desc) : Except Err Base :=
  (resolve onError registry channel).bind fun s => s.deriveBase ctx target desc

def findForPayload (onError : RegistryError → Err)
    (registry : List (Spec Ctx Target Payload Desc Base Lowered FrameOut Err ProjErr))
    (payload : Payload) : Except Err (Spec Ctx Target Payload Desc Base Lowered FrameOut Err ProjErr) :=
  match registry.filter fun s => s.«matches» payload with
  | [] => .error (onError .unsupportedPayload)
  | [s] => .ok s
  | s :: _ :: _ => .error (onError (.duplicateChannel s.id))

def expressible (onError : RegistryError → Err)
    (registry : List (Spec Ctx Target Payload Desc Base Lowered FrameOut Err ProjErr))
    (ctx : Ctx) (target : Target) (payload : Payload) : Except Err Unit :=
  (findForPayload onError registry payload).bind fun s => s.expressible ctx target payload

def expressibleOrRedirect (onError : RegistryError → Err)
    (registry : List (Spec Ctx Target Payload Desc Base Lowered FrameOut Err ProjErr))
    (ctx : Ctx) (target : Target) (payload : Payload) : Except Err (Payload × Bool) :=
  (findForPayload onError registry payload).bind fun s =>
    match s.expressible ctx target payload with
    | .ok _ => .ok (payload, false)
    | .error err =>
        match s.redirect ctx target payload with
        | none => .error err
        | some p =>
            match s.expressible ctx target p with
            | .ok _ => .ok (p, true)
            | .error _ => .error err

def lookupBucket (buckets : BucketMap Target Lowered) (channel : String) :
    List (Target × Lowered) :=
  match assocLookup buckets channel with
  | some b => b
  | none => []

def putChannelPin (onError : RegistryError → Err)
    (registry : List (Spec Ctx Target Payload Desc Base Lowered FrameOut Err ProjErr))
    (buckets : BucketMap Target Lowered) (channel : String)
    (target : Target) (value : Lowered) : Except Err (BucketMap Target Lowered) :=
  (resolve onError registry channel).bind fun s =>
    match s.mergeBucket (lookupBucket buckets channel) target value with
    | .error e => .error e
    | .ok updated => .ok (assocPut buckets channel updated)

/-- 普通后写覆盖。 -/
def laterWriteWins [DecidableEq Target] (bucket : List (Target × Lowered))
    (target : Target) (value : Lowered) : Except Err (List (Target × Lowered)) :=
  .ok (assocPut bucket target value)

/-- 同槽已有输出或新值为输出时拒绝，其余后写覆盖。 -/
def uniqueOrLaterWins [DecidableEq Target] (isOutput : Lowered → Bool) (mkError : Err)
    (bucket : List (Target × Lowered)) (target : Target) (value : Lowered) :
    Except Err (List (Target × Lowered)) :=
  match assocLookup bucket target with
  | some prev => if isOutput prev || isOutput value then .error mkError else laterWriteWins bucket target value
  | none => laterWriteWins bucket target value

end NeumeCore.Generic.CurveChannel

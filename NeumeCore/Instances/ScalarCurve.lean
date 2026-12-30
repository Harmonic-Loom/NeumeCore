import NeumeCore.Generic.Curve
import NeumeCore.Generic.CurveChannel
import NeumeCore.Temporal.Coord

/-!
# 标量曲线通道实例工厂

以 `TaggedCurve Int Coord` 作为统一载荷信封，把任意字符串通道名 + 值域区间变成一个
`Generic.CurveChannel.Spec`。同一个注册表里可以并存 `energy`、`breath`、`vibrato` 等任意实例，
不需要扩展 payload 枚举或修改分派引擎；本模块也不认识乐谱、音素或模型输出。
-/

set_option autoImplicit false

namespace NeumeCore.Instances.ScalarCurve

open NeumeCore.Generic

abbrev Payload := TaggedCurve Int Coord
abbrev OutCurve := Curve Int Coord

structure Ctx where
  trackId : String
  spans : List (String × (Int × Int))
  deriving Repr, DecidableEq

structure Base where
  trackId : String
  noteId : String
  channel : String
  deriving Repr, DecidableEq

inductive Error where
  | unknownNote (noteId : String)
  | wrongChannel (expected actual : String)
  | keyOutOfRange (key low high : Int)
  | valueOutOfRange (value low high : Coord)
  | unknownChannel (channel : String)
  | duplicateChannel (channel : String)
  | unsupportedPayload
  deriving Repr, DecidableEq

def onRegistryError : CurveChannel.RegistryError → Error
  | .unknownChannel ch => .unknownChannel ch
  | .duplicateChannel ch => .duplicateChannel ch
  | .unsupportedPayload => .unsupportedPayload

abbrev Spec := CurveChannel.Spec Ctx String Payload String Base OutCurve (Int × Coord) Error Error

def spanStart (ctx : Ctx) (noteId : String) : Option Int :=
  (CurveChannel.assocLookup ctx.spans noteId).map Prod.fst

def checkItems (keyHi : Int) (minVal maxVal : Coord) : List (Int × Coord) → Except Error Unit
  | [] => .ok ()
  | (k, v) :: rest =>
      if decide (0 ≤ k ∧ k < keyHi) then
        if decide (minVal ≤ v ∧ v ≤ maxVal) then
          checkItems keyHi minVal maxVal rest
        else
          .error (.valueOutOfRange v minVal maxVal)
      else
        .error (.keyOutOfRange k 0 keyHi)

/-- 由通道字符串与闭区间值域生成一个完整的曲线通道实例。 -/
def mkSpec (channel : String) (minVal maxVal : Coord) : Spec where
  id := channel
  «matches» := fun p => p.channel == channel
  describe := fun p =>
    if p.channel == channel then
      .ok channel
    else
      .error (.wrongChannel channel p.channel)
  deriveBase := fun ctx noteId _desc =>
    match CurveChannel.assocLookup ctx.spans noteId with
    | none => .error (.unknownNote noteId)
    | some _ => .ok { trackId := ctx.trackId, noteId := noteId, channel := channel }
  supportAnchorKey := "scalar_curve_v1"
  expressible := fun ctx noteId p =>
    match CurveChannel.assocLookup ctx.spans noteId with
    | none => .error (.unknownNote noteId)
    | some (startTick, endTick) =>
        checkItems ((endTick - startTick)) minVal maxVal p.curve.points
  redirect := fun _ _ _ => none
  lower := fun ctx noteId p =>
    match spanStart ctx noteId with
    | none => .error (.unknownNote noteId)
    | some startTick =>
        .ok { points := p.curve.points.map fun (k, v) => (startTick + k, v) }
  mergeBucket := CurveChannel.laterWriteWins
  projectFrames := fun ctx noteId p =>
    match spanStart ctx noteId with
    | none => .error (.unknownNote noteId)
    | some startTick =>
        .ok (p.curve.points.map fun (k, v) => (startTick + k, v))
  requiresProbe := false
  isModelOutput := fun _ => false

def energySpec : Spec := mkSpec "energy" 0 1
def breathSpec : Spec := mkSpec "breath" 0 1
def vibratoSpec : Spec := mkSpec "vibrato" (-2) 2

def defaultSpecs : List Spec := [energySpec, breathSpec, vibratoSpec]

/-- 默认标量曲线注册表上的纯数据参数入口（便于向量导出与跨语言回放）。 -/
def expressDefault (ctx : Ctx) (noteId : String) (p : Payload) : Except Error Unit :=
  CurveChannel.expressible onRegistryError defaultSpecs ctx noteId p

/-- 在默认注册表上额外挂载一个自定义值域的标量通道实例后再校验。 -/
def expressWith (extraChannel : String) (minVal maxVal : Coord)
    (ctx : Ctx) (noteId : String) (p : Payload) : Except Error Unit :=
  CurveChannel.expressible onRegistryError
    (mkSpec extraChannel minVal maxVal :: defaultSpecs) ctx noteId p

def describeDefault (channel : String) (p : Payload) : Except Error String :=
  CurveChannel.describePayload onRegistryError defaultSpecs channel p

def putDefaultBucket (buckets : CurveChannel.BucketMap String OutCurve)
    (channel target : String) (value : OutCurve) :
    Except Error (CurveChannel.BucketMap String OutCurve) :=
  CurveChannel.putChannelPin onRegistryError defaultSpecs buckets channel target value

end NeumeCore.Instances.ScalarCurve

import NeumeCore.Temporal.Coord

/-!
# NeumeCore.Generic.Curve

通用有序点曲线与合并策略。公共层只处理键值对，不认识 Pitch、MIDI 或音素；
具体语义由调用方提供的键比较、校验与合并回调决定。
-/

set_option autoImplicit false

namespace NeumeCore.Generic

structure Curve (Key Value : Type) where
  points : List (Key × Value)
  deriving Repr, DecidableEq

namespace Curve

variable {Key Value Value₂ Err : Type}

def empty : Curve Key Value := { points := [] }

def keys (c : Curve Key Value) : List Key := c.points.map Prod.fst

def values (c : Curve Key Value) : List Value := c.points.map Prod.snd

def mapValue (f : Value → Value₂) (c : Curve Key Value) : Curve Key Value₂ :=
  { points := c.points.map fun p => (p.1, f p.2) }

/--  pairwise 严格有序：每个头元素对全部后继都满足 `lt`。 -/
def isStrictlyOrderedBy (lt : Key → Key → Bool) : List Key → Bool
  | [] => true
  | k :: ks => (ks.all fun x => lt k x) && isStrictlyOrderedBy lt ks

def validatePoints (valid : Key → Except Err Unit) : List (Key × Value) → Except Err Unit
  | [] => .ok ()
  | p :: ps =>
      match valid p.1 with
      | .error e => .error e
      | .ok _ => validatePoints valid ps

def validateKeys (valid : Key → Except Err Unit) (c : Curve Key Value) : Except Err Unit :=
  validatePoints valid c.points

/-- 稳定插入：相等或较小键插在当前点之前。 -/
def insertSortedBy (le : Key → Key → Bool) (p : Key × Value) :
    List (Key × Value) → List (Key × Value)
  | [] => [p]
  | q :: qs => if le p.1 q.1 then p :: q :: qs else q :: insertSortedBy le p qs

def sortByKey (le : Key → Key → Bool) (ps : List (Key × Value)) : List (Key × Value) :=
  ps.foldr (fun p acc => insertSortedBy le p acc) []

def lookupEntry [DecidableEq Key] (k : Key) (xs : List (Key × Value)) : Option Value :=
  match xs with
  | [] => none
  | (k', v') :: rest => if k' = k then some v' else lookupEntry k rest

def replaceEntry [DecidableEq Key] (k : Key) (v : Value) (xs : List (Key × Value)) :
    List (Key × Value) :=
  match xs with
  | [] => [(k, v)]
  | (k', v') :: rest => if k' = k then (k, v) :: rest else (k', v') :: replaceEntry k v rest

def mergeStep [DecidableEq Key] (combine : Key → Value → Value → Except Err Value)
    (acc : Except Err (List (Key × Value))) (p : Key × Value) : Except Err (List (Key × Value)) :=
  acc.bind fun bucket =>
    match lookupEntry p.1 bucket with
    | none => .ok (bucket ++ [p])
    | some tv =>
        match combine p.1 tv p.2 with
        | .error e => .error e
        | .ok v => .ok (replaceEntry p.1 v bucket)

/-- 以 `target` 为基准按序合并 `source`，同键交给 `combine key targetVal sourceVal`。 -/
def mergeWith [DecidableEq Key] (le : Key → Key → Bool)
    (combine : Key → Value → Value → Except Err Value)
    (target source : Curve Key Value) : Except Err (Curve Key Value) :=
  let acc := source.points.foldl (mergeStep combine) (.ok target.points)
  acc.map fun pts => Curve.mk (sortByKey le pts)

/-- 闭区间容差策略：源值落在目标值加减容差内即接受。 -/
def coordAccepts (tolerance : Coord) (targetVal sourceVal : Coord) : Bool :=
  decide (targetVal - tolerance ≤ sourceVal ∧ sourceVal ≤ targetVal + tolerance)

/-- 容差内保留目标值、超容差返回冲突键 `Int` 的纯数据参数曲线合并入口。 -/
def mergeWithin (tolerance : Coord) (target source : Curve Int Coord) :
    Except Int (Curve Int Coord) :=
  mergeWith (fun a b : Int => a ≤ b)
    (fun k tv sv => if coordAccepts tolerance tv sv then .ok tv else .error k) target source

end Curve

/-- 带通道标签的通用曲线信封：同一工作区可用一个载荷类型承载任意多个标量曲线通道。 -/
structure TaggedCurve (Key Value : Type) where
  channel : String
  curve : Curve Key Value
  deriving Repr, DecidableEq

end NeumeCore.Generic

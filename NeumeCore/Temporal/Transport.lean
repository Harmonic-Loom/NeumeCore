import NeumeCore.Temporal.Anchor
import NeumeCore.Temporal.Space
import NeumeCore.Temporal.Warp

namespace NeumeCore
namespace Transport

/-- provider 为某坐标系的一条版本日志构造 Warp；失败会中止整个 fold。 -/
abbrev WarpProvider (Id CoordTag ProviderError : Type) :=
  CoordTag → Entry Id → Except ProviderError Warp

/-- Transport 的可恢复/调用方错误；引用正常消失不属于这里的 error。 -/
inductive Error (Id ProviderError : Type) where
  | futureVersion (version : Version)
  | logTruncated
  | unknownRef (id : Id)
  | provider (reason : ProviderError)
  | warpProviderRequired
  | invalidInterval
  | invalidLog
  deriving Repr, DecidableEq

/-- 锚所指对象消失的原因；outsideWarp 只由 Metric 产生。 -/
inductive UndefinedReason (Id : Type) where
  | deleted (id : Id)
  | boundaryMerged
  | adjacencyBroken
  | outsideWarp
  deriving Repr, DecidableEq

/-- 四类结果。ambiguous 为策略层预留，当前确定性内核不会主动产生。 -/
inductive Result (Id CoordTag : Type) where
  | ok (anchor : Anchor Id CoordTag)
  | clip (covered : List (Anchor.Metric CoordTag)) (lost : List Interval)
  | ambiguous (candidates : List (Anchor Id CoordTag))
  | undefined (reason : UndefinedReason Id)
  deriving Repr, DecidableEq

inductive CoreResult (Value Id : Type) where
  | ok (value : Value)
  | undefined (reason : UndefinedReason Id)

def remapError {Id ProviderError : Type} :
    LogError → Error Id ProviderError
  | .futureVersion version => .futureVersion version
  | .logTruncated => .logTruncated

def firstMissing {Id : Type} [DecidableEq Id] (ids : List Id) : List Id → Option Id
  | [] => none
  | ref :: rest => if ref ∈ ids then firstMissing ids rest else some ref

def firstLateRef {Id : Type} [DecidableEq Id] (refs : List Id) : List Id → Option Id
  | [] => none
  | id :: rest => if id ∈ refs then some id else firstLateRef refs rest

private def indexOf {Id : Type} [DecidableEq Id] (id : Id) : List Id → Nat
  | [] => 0
  | x :: xs => if x = id then 0 else 1 + indexOf id xs

private def insertNat (n : Nat) : List Nat → List Nat
  | [] => [n]
  | x :: xs => if n < x then n :: x :: xs else x :: insertNat n xs

private def sortNats : List Nat → List Nat
  | [] => []
  | x :: xs => insertNat x (sortNats xs)

/-- 与 Tamale 相同：adjacency 不看 refs 的书写顺序，只看排序后的 head 下标是否连续。 -/
def consecutive {Id : Type} [DecidableEq Id] (refs ids : List Id) : Bool :=
  let indices := sortNats (refs.map fun ref => indexOf ref ids)
  match indices with
  | [] => true
  | first :: _ => indices == List.range' first indices.length

def mergeRefs {Id : Type} [DecidableEq Id] (mergeIds : List Id) (into : Id) :
    List Id → Bool → List Id
  | [], _ => []
  | ref :: rest, done =>
      if ref ∈ mergeIds then
        if done then
          mergeRefs mergeIds into rest true
        else
          into :: mergeRefs mergeIds into rest true
      else
        ref :: mergeRefs mergeIds into rest done

def remapRefs {Id : Type} [DecidableEq Id] (refs : List Id) (op : Op Id) :
    Except (Error Id ProviderError) (CoreResult (List Id) Id) :=
  match op with
  | .delete id =>
      if id ∈ refs then .ok (.undefined (.deleted id)) else .ok (.ok refs)
  | .insert id _ =>
      if id ∈ refs then .error (.unknownRef id) else .ok (.ok refs)
  | .split id children =>
      match children with
      | [] => .error .invalidLog
      | first :: rest =>
          match firstLateRef refs rest with
          | some late => .error (.unknownRef late)
          | none => .ok (.ok (refs.map fun ref => if ref = id then first else ref))
  | .merge mergeIds into => .ok (.ok (mergeRefs mergeIds into refs false))
  | .move _ _ | .retime _ _ _ => .ok (.ok refs)

def remapAll {Id : Type} [DecidableEq Id] (refs : List Id) :
    List (Op Id) → Except (Error Id ProviderError) (CoreResult (List Id) Id)
  | [] => .ok (.ok refs)
  | op :: rest =>
      match remapRefs refs op with
      | .error error => .error error
      | .ok (.undefined reason) => .ok (.undefined reason)
      | .ok (.ok refs2) => remapAll refs2 rest

def finishOrdinal {Id : Type} [DecidableEq Id] (anchor : Anchor.Ordinal Id)
    (space : Space Id) (refs : List Id) :
    Except (Error Id ProviderError) (CoreResult (Anchor.Ordinal Id) Id) :=
  match firstMissing space.ids refs with
  | some bad => .error (.unknownRef bad)
  | none =>
      if anchor.adjacent && refs.length < anchor.refs.length then
        .ok (.undefined .boundaryMerged)
      else if anchor.adjacent && !(consecutive refs space.ids) then
        .ok (.undefined .adjacencyBroken)
      else
        .ok (.ok { anchor with refs := refs, atVersion := space.version })

def transportOrdinalCore {Id : Type} [DecidableEq Id] (anchor : Anchor.Ordinal Id)
    (space : Space Id) :
    Except (Error Id ProviderError) (CoreResult (Anchor.Ordinal Id) Id) :=
  match Space.logFrom space anchor.atVersion with
  | .error error => .error (remapError error)
  | .ok entries =>
      let ops := entries.flatMap fun (_version, ops) => ops
      match remapAll anchor.refs ops with
      | .error error => .error error
      | .ok (.undefined reason) => .ok (.undefined reason)
      | .ok (.ok refs) => finishOrdinal anchor space refs

def ordinalResult {Id CoordTag ProviderError : Type} (result :
    Except (Error Id ProviderError) (CoreResult (Anchor.Ordinal Id) Id)) :
    Except (Error Id ProviderError) (Result Id CoordTag) :=
  match result with
  | .error error => .error error
  | .ok (.undefined reason) => .ok (.undefined reason)
  | .ok (.ok ordinal) => .ok (.ok (.ordinal ordinal))

def transportRelativeCore {Id : Type} [DecidableEq Id] (anchor : Anchor.Relative Id)
    (space : Space Id) :
    Except (Error Id ProviderError) (CoreResult (Anchor.Relative Id) Id) :=
  let probe : Anchor.Ordinal Id := {
    refs := [anchor.ref]
    adjacent := false
    atVersion := anchor.atVersion
  }
  match transportOrdinalCore probe space with
  | .error error => .error error
  | .ok (.undefined reason) => .ok (.undefined reason)
  | .ok (.ok ordinal) =>
      match ordinal.refs with
      | [ref] =>
          .ok (.ok { anchor with ref := ref, atVersion := ordinal.atVersion })
      | _ => .error .invalidLog

def relativeResult {Id CoordTag ProviderError : Type} (result :
    Except (Error Id ProviderError) (CoreResult (Anchor.Relative Id) Id)) :
    Except (Error Id ProviderError) (Result Id CoordTag) :=
  match result with
  | .error error => .error error
  | .ok (.undefined reason) => .ok (.undefined reason)
  | .ok (.ok relative) => .ok (.ok (.relative relative))

/-- oldest-first 折叠；每条 entry 的新 Warp 是外层，已有累计 Warp 是内层。 -/
def foldWarp {Id : Type} [DecidableEq Id] (coord : CoordTag) (space : Space Id)
    (fromVersion : Version) (provider : WarpProvider Id CoordTag ProviderError) :
    Except (Error Id ProviderError) Warp :=
  match Space.logFrom space fromVersion with
  | .error error => .error (remapError error)
  | .ok entries =>
      let rec loop (acc : Warp) : List (Entry Id) → Except (Error Id ProviderError) Warp
        | [] => .ok acc
        | entry :: rest =>
            match provider coord entry with
            | .error reason => .error (.provider reason)
            | .ok warp => loop (Warp.compose warp acc) rest
      loop .identity entries

def transportMetric {Id : Type} [DecidableEq Id] (anchor : Anchor.Metric CoordTag)
    (space : Space Id) (provider : WarpProvider Id CoordTag ProviderError) :
    Except (Error Id ProviderError) (Result Id CoordTag) :=
  if anchor.stop < anchor.start then
    .error .invalidInterval
  else
    match foldWarp anchor.coord space anchor.atVersion provider with
    | .error error => .error error
    | .ok total =>
        match Warp.mapInterval total anchor.start anchor.stop with
        | .error .invalidInterval => .error .invalidInterval
        | .ok .undefined => .ok (.undefined .outsideWarp)
        | .ok (.ok (start, stop)) =>
            let mapped : Anchor.Metric CoordTag := {
              coord := anchor.coord
              start := start
              stop := stop
              atVersion := space.version
            }
            .ok (.ok (.metric mapped))
        | .ok (.clip covered lost) =>
            let anchors : List (Anchor.Metric CoordTag) := covered.map fun (start, stop) => {
              coord := anchor.coord
              start := start
              stop := stop
              atVersion := space.version
            }
            .ok (.clip anchors lost)

/-- 通用入口；Ordinal/Relative 不调用 provider，Metric 必须用它折叠日志 Warp。 -/
def transport {Id : Type} [DecidableEq Id] (anchor : Anchor Id CoordTag) (space : Space Id)
    (provider : WarpProvider Id CoordTag ProviderError) :
    Except (Error Id ProviderError) (Result Id CoordTag) :=
  match anchor with
  | .ordinal ordinal => ordinalResult (transportOrdinalCore ordinal space)
  | .relative relative => relativeResult (transportRelativeCore relative space)
  | .metric metric => transportMetric metric space provider

/-- 无 provider 入口；Metric 在任何日志折叠之前返回 warpProviderRequired。 -/
def transportNoProvider {Id : Type} [DecidableEq Id] (anchor : Anchor Id CoordTag) (space : Space Id) :
    Except (Error Id Unit) (Result Id CoordTag) :=
  match anchor with
  | .ordinal ordinal => ordinalResult (transportOrdinalCore ordinal space)
  | .relative relative => relativeResult (transportRelativeCore relative space)
  | .metric _ => .error .warpProviderRequired

end Transport
end NeumeCore

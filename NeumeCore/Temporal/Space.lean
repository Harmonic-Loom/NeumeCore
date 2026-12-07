import NeumeCore.Temporal.Op

set_option autoImplicit false

namespace NeumeCore

/-- 一条日志记录：成功批次产生的版本，以及该批次未经改写的操作列表。 -/
abbrev Entry (Id : Type) := Version × List (Op Id)

/--
线性身份空间：有序的活动 ID、追加式操作日志，以及所有出现过的 ID。
`seen` 是无重复的历史集合，删除活动 ID 时也不会移除其中的墓碑信息。
-/
structure Space (Id : Type) where
  ids : List Id
  version : Version := 0
  log : List (Entry Id) := []
  baseVersion : Version := 0
  seen : List Id := []
  deriving Repr, DecidableEq

/-- 身份空间操作的可预期失败；构造子顺序不改变参考实现的错误优先级。 -/
inductive SpaceError (Id : Type) where
  | duplicateIds
  | duplicateId (id : Id)
  | idReused (id : Id)
  | unknownId (id : Id)
  | splitTrivial
  | splitIdentity
  | splitDuplicateChildren
  | mergeTrivial
  | mergeInto
  | mergeDuplicateIds
  | mergeNotAdjacent
  | moveSelf
  | invalidSpan
  deriving Repr, DecidableEq

/-- 读取日志时的可预期失败。 -/
inductive LogError where
  | futureVersion (version : Version)
  | logTruncated
  deriving Repr, DecidableEq

namespace Space

/-- 仅用可判定相等性实现列表成员判断，避免给 ID 增加额外约束。 -/
def listMember {Id : Type} [DecidableEq Id] : List Id → Id → Bool
  | [], _ => false
  | x :: xs, id => if x = id then true else listMember xs id

/-- 检查列表没有重复项。 -/
def noDuplicates {Id : Type} [DecidableEq Id] : List Id → Bool
  | [] => true
  | x :: xs => !listMember xs x && noDuplicates xs

/-- 删除第一个匹配项；空间不变量保证活动 ID 至多出现一次。 -/
def deleteFirst {Id : Type} [DecidableEq Id] (id : Id) : List Id → List Id
  | [] => []
  | x :: xs => if x = id then xs else x :: deleteFirst id xs

/-- 在指定元素之后插入；`none` 对应 Tamale 的 `:head`。 -/
def insertAfter {Id : Type} [DecidableEq Id] (ids : List Id) (afterId : Option Id) (id : Id) : List Id :=
  match afterId with
  | none => id :: ids
  | some anchor => ids.flatMap fun x => if x = anchor then [x, id] else [x]

/-- 按给定顺序找出首个已经见过的 ID。 -/
def findSeen {Id : Type} [DecidableEq Id] (seen : List Id) : List Id → Option Id
  | [] => none
  | id :: rest => if listMember seen id then some id else findSeen seen rest

/-- 按给定顺序找出首个当前不活动的 ID。 -/
def findUnknown {Id : Type} [DecidableEq Id] (ids : List Id) : List Id → Option Id
  | [] => none
  | id :: rest => if listMember ids id then findUnknown ids rest else some id

/-- 判断前一列表是否为后一列表的前缀。 -/
def runPrefix {Id : Type} [DecidableEq Id] : List Id → List Id → Bool
  | [], _ => true
  | _ :: _, [] => false
  | r :: rs, x :: xs => if r = x then runPrefix rs xs else false

/-- 判断给定运行段是否原样、连续地出现在活动 ID 序列中。 -/
def adjacentRun {Id : Type} [DecidableEq Id] (ids run : List Id) : Bool :=
  match ids with
  | [] => false
  | _ :: rest => runPrefix run ids || adjacentRun rest run

/-- 依次从活动序列中删除指定 ID；`seen` 始终不变。 -/
def deleteAll {Id : Type} [DecidableEq Id] (ids : List Id) : List Id → List Id
  | [] => ids
  | id :: rest => deleteAll (deleteFirst id ids) rest

/-- 新区间和旧区间都必须满足严格的 `start < stop`。 -/
def validSpan (span : Interval) : Bool := decide (span.1 < span.2)

/--
把单个操作应用到批次内的运行状态。
这里只返回 `ids` 与 `seen`；版本和日志由整个批次成功后统一提交。
-/
def applyOne {Id : Type} [DecidableEq Id] (ids seen : List Id) (op : Op Id) :
    Except (SpaceError Id) (List Id × List Id) :=
  match op with
  | .insert id afterId =>
      -- 与 Tamale 相同：活动 ID 重复优先于历史 ID 复用，再检查插入锚点。
      if listMember seen id then
        if listMember ids id then .error (.duplicateId id) else .error (.idReused id)
      else
        match afterId with
        | none => .ok (id :: ids, seen ++ [id])
        | some anchor =>
            if listMember ids anchor then
              .ok (insertAfter ids afterId id, seen ++ [id])
            else
              .error (.unknownId anchor)
  | .delete id =>
      -- 删除只影响活动序列，历史集合永久保留该 ID。
      if listMember ids id then
        .ok (deleteFirst id ids, seen)
      else
        .error (.unknownId id)
  | .split id children =>
      -- 错误判断严格保持 Tamale 的先后顺序。
      if !listMember ids id then
        .error (.unknownId id)
      else if children.length < 2 then
        .error .splitTrivial
      else if children.head? != some id then
        .error .splitIdentity
      else if !noDuplicates children then
        .error .splitDuplicateChildren
      else
        let rest := children.drop 1
        match findSeen seen rest with
        | some reused => .error (.idReused reused)
        | none =>
            let ids2 := ids.flatMap fun x => if x = id then children else [x]
            -- 首子继承父 ID，因此只把其余子项加入历史集合。
            .ok (ids2, seen ++ rest)
  | .merge mergeIds into =>
      -- 未知项虽先定位，但只在前三类结构性检查通过后才报告。
      let unknown := findUnknown ids mergeIds
      if mergeIds.length < 2 then
        .error .mergeTrivial
      else if mergeIds.head? != some into then
        .error .mergeInto
      else if !noDuplicates mergeIds then
        .error .mergeDuplicateIds
      else
        match unknown with
        | some id => .error (.unknownId id)
        | none =>
            if !adjacentRun ids mergeIds then
              .error .mergeNotAdjacent
            else
              -- `into` 必须是首项，故只删除其余被吸收的 ID。
              .ok (deleteAll ids (mergeIds.drop 1), seen)
  | .move id afterId =>
      if !listMember ids id then
        .error (.unknownId id)
      else if afterId = some id then
        .error .moveSelf
      else
        match afterId with
        | none => .ok (id :: deleteFirst id ids, seen)
        | some anchor =>
            if !listMember ids anchor then
              .error (.unknownId anchor)
            else
              -- 先移除再插入，确保跨越原位置时锚点语义不变。
              .ok (insertAfter (deleteFirst id ids) afterId id, seen)
  | .retime id oldSpan newSpan =>
      -- 未活动的 ID 优先于非法区间；合法 Retime 不改变结构和身份。
      if !listMember ids id then
        .error (.unknownId id)
      else if !validSpan oldSpan || !validSpan newSpan then
        .error .invalidSpan
      else
        .ok (ids, seen)

/-- 顺序执行批次内操作；任一失败都会丢弃本批次已产生的运行状态。 -/
def runOps {Id : Type} [DecidableEq Id] (ids seen : List Id) : List (Op Id) →
    Except (SpaceError Id) (List Id × List Id)
  | [] => .ok (ids, seen)
  | op :: rest =>
      match applyOne ids seen op with
      | .error e => .error e
      | .ok (ids2, seen2) => runOps ids2 seen2 rest

/-- 创建空间；创世 ID 在版本零活动，重复时报告 `duplicateIds`。 -/
def new {Id : Type} [DecidableEq Id] (ids : List Id := []) : Except (SpaceError Id) (Space Id) :=
  if noDuplicates ids then
    .ok { ids := ids, seen := ids }
  else
    .error .duplicateIds

/--
原子地应用操作批次。空批次原样返回；非空批次全部成功后版本加一，
并把调用方提供的原始操作列表作为一个日志条目尾插。
-/
def applyBatch {Id : Type} [DecidableEq Id] (space : Space Id) (ops : List (Op Id)) :
    Except (SpaceError Id) (Space Id) :=
  match ops with
  | [] => .ok space
  | _ =>
      match runOps space.ids space.seen ops with
      | .error e => .error e
      | .ok (ids, seen) =>
          let version := space.version + 1
          .ok { space with
            ids := ids
            seen := seen
            version := version
            log := space.log ++ [(version, ops)] }

/-- 应用单个操作，等价于只含该操作的一个批次。 -/
def applyOp {Id : Type} [DecidableEq Id] (space : Space Id) (op : Op Id) :
    Except (SpaceError Id) (Space Id) :=
  applyBatch space [op]

/-- 判断 ID 当前是否活动；历史中仅作为墓碑存在不算活动。 -/
def member {Id : Type} [DecidableEq Id] (space : Space Id) (id : Id) : Bool :=
  listMember space.ids id

/--
按从旧到新的顺序读取版本严格大于 `fromVersion` 的日志。
未来版本错误优先于历史已截断错误。
-/
def logFrom {Id : Type} (space : Space Id) (fromVersion : Version) : Except LogError (List (Entry Id)) :=
  if fromVersion > space.version then
    .error (.futureVersion fromVersion)
  else if fromVersion < space.baseVersion then
    .error .logTruncated
  else
    .ok (space.log.filter fun entry => decide (entry.1 > fromVersion))

/--
丢弃版本不高于最旧存活锚点的日志。
目标版本被夹到 `[baseVersion, version]`，其余空间状态保持不变。
-/
def truncate {Id : Type} (space : Space Id) (oldestLiveVersion : Version) : Space Id :=
  let version := min (max oldestLiveVersion space.baseVersion) space.version
  { space with
    baseVersion := version
    log := space.log.filter fun entry => decide (entry.1 > version) }

end Space
end NeumeCore

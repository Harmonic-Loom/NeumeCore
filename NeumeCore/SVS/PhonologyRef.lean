import NeumeCore.SVS.SyllableLaws

/-!
# NeumeCore.PhonologyRef

稳定音素引用的纯派生、四级解析与机械重定向（镜像 `Neume.Phonology.Ref`）。

unit 是 D1 派生的组头音符 ID；segment 是组内成员序号与成员内音素序号。
音素序列由抽象 oracle 提供，本模块不运行 G2P，也不知道具体声库或 worker。
-/

set_option autoImplicit false

namespace NeumeCore

/-- unit ref：音节组头的稳定音符 ID。 -/
abbrev UnitRef := ElemId

/-- segment ref：unit 内第 `member` 个成员的第 `index` 个音素。 -/
structure SegmentRef where
  unit : UnitRef
  member : Nat
  index : Nat
  deriving Repr, DecidableEq

/-- 外部 runtime probe 提供的逐音符音素序列；本层只消费该抽象事实。 -/
abbrev NotePhonemes (Ph : Type) := ElemId → Option (List Ph)

/-- 某 membership 的第 `index` 个音素对应的稳定 segment ref。 -/
def segmentOf (membership : Membership) (index : Nat) : SegmentRef :=
  { unit := membership.headId
    member := membership.memberIndex
    index := index }

/-- 把 membership 插入按组内序号升序排列的列表；相等序号保持原先后顺序。 -/
def insertByMember (membership : Membership) : List Membership → List Membership
  | [] => [membership]
  | current :: rest =>
      if membership.memberIndex ≤ current.memberIndex then
        membership :: current :: rest
      else
        current :: insertByMember membership rest

/-- 本地稳定插入排序，避免为简单成员排序引入外部依赖。 -/
def sortByMember : List Membership → List Membership
  | [] => []
  | membership :: rest => insertByMember membership (sortByMember rest)

/-- 取某个 unit 的全部成员，按组内序号稳定升序排列。 -/
def membersOfUnit (unit : UnitRef) (memberships : List Membership) : List Membership :=
  sortByMember (memberships.filter (fun membership => decide (membership.headId = unit)))

/-- 本地 ID 去重；保留每个 ID 最后一次出现的相对顺序。 -/
def dedupUnits : List UnitRef → List UnitRef
  | [] => []
  | unit :: rest =>
      let deduped := dedupUnits rest
      if unit ∈ deduped then deduped else unit :: deduped

/-- 从组归属派生 unit 组成表；unit 顺序确定且键严格无重。 -/
def unitsFromGroups (memberships : List Membership) : List (UnitRef × List ElemId) :=
  (dedupUnits (memberships.map Membership.headId)).map fun unit =>
    (unit, (membersOfUnit unit memberships).map Membership.id)

/-- 四级确定性解析；任何一级失配都返回原始 ref，不静默选择其他目标。 -/
def resolve {Ph : Type} (ref : SegmentRef) (units : List (UnitRef × List ElemId))
    (notePhonemes : NotePhonemes Ph) : Except SegmentRef Ph :=
  match lookupAssoc units ref.unit with
  | none => .error ref
  | some members =>
      match members[ref.member]? with
      | none => .error ref
      | some noteId =>
          match notePhonemes noteId with
          | none => .error ref
          | some phonemes =>
              match phonemes[ref.index]? with
              | none => .error ref
              | some phoneme => .ok phoneme

/-- 组归属漂移后的机械重定：只改 unit/member，成员内音素序号保持不变。 -/
def redirect (anchorNoteId : ElemId) (memberships : List Membership)
    (ref : SegmentRef) : Option SegmentRef :=
  match memberships.find? (fun membership => decide (membership.id = anchorNoteId)) with
  | none => none
  | some membership => some (segmentOf membership ref.index)

end NeumeCore

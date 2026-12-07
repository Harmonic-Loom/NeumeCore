import NeumeCore.Editing.Track

/-!
# NeumeCore.Syllable

显式 melisma 跨音符音节组的纯派生（镜像 `Neume.Syllable`）。

组不是持久对象：只有输入音符上的 `flagged` 是事实，组头与组内序号均按时间序
重新派生。旗标仅在与直接前驱贴接时生效，否则静默失效并成为新组头。
-/

set_option autoImplicit false

namespace NeumeCore

/-- 派生输入项：音符身份、tick 区间与原始续音旗标。 -/
structure SyllableItem where
  id : ElemId
  startTick : Nat
  endTick : Nat
  flagged : Bool
  deriving Repr, DecidableEq

/-- 派生后的组归属；`isContinuation` 是实际生效的续音身份，而非原始旗标。 -/
structure Membership where
  id : ElemId
  headId : ElemId
  memberIndex : Nat
  isContinuation : Bool
  deriving Repr, DecidableEq

namespace Syllable

/-- 单趟派生所需的直接前驱信息。 -/
structure Previous where
  endTick : Nat
  headId : ElemId
  memberIndex : Nat
  deriving Repr, DecidableEq

/-- 原始旗标只有在存在直接前驱且区间贴接时才生效。 -/
def continues (previous : Option Previous) (item : SyllableItem) : Bool :=
  match previous with
  | none => false
  | some prev => item.flagged && decide (prev.endTick = item.startTick)

/-- 组头 membership：原始旗标在此已经失效或根本不存在。 -/
def headMembership (item : SyllableItem) : Membership :=
  { id := item.id
    headId := item.id
    memberIndex := 0
    isContinuation := false }

/-- 由直接前驱派生当前音符的组归属。 -/
def nextMembership (previous : Option Previous) (item : SyllableItem) : Membership :=
  if continues previous item then
    match previous with
    | some prev =>
        { id := item.id
          headId := prev.headId
          memberIndex := prev.memberIndex + 1
          isContinuation := true }
    | none => headMembership item
  else
    headMembership item

/-- 保留下一步派生所需的前驱字段。 -/
def previousOf (item : SyllableItem) (membership : Membership) : Previous :=
  { endTick := item.endTick
    headId := membership.headId
    memberIndex := membership.memberIndex }

/-- 从可选前驱出发，按输入顺序单趟派生全部组归属。 -/
def deriveGroupsFrom (previous : Option Previous) : List SyllableItem → List Membership
  | [] => []
  | item :: rest =>
      let membership := nextMembership previous item
      membership :: deriveGroupsFrom (some (previousOf item membership)) rest

/-- 派生一段输入后的直接前驱状态；它使任意后缀可以拼接到已有派生过程。 -/
def finalPrevious (previous : Option Previous) : List SyllableItem → Option Previous
  | [] => previous
  | item :: rest =>
      let membership := nextMembership previous item
      finalPrevious (some (previousOf item membership)) rest

end Syllable

/-- 对按时间升序排列的音符列表纯派生 melisma 组归属。 -/
def deriveGroups (notes : List SyllableItem) : List Membership :=
  Syllable.deriveGroupsFrom none notes

end NeumeCore

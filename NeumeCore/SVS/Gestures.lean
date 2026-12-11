import NeumeCore.SVS.PinLifecycleLaws

/-!
# NeumeCore.Gestures

手势降级联动模型（Batch 4），覆盖三类复合手势：
- 拆分（`Gesture.splitNote`）：右子自动补 melisma 续音旗标并接续原组；
- 合并（`Gesture.mergeNotes`）：`into` 保留自身内容、被吸收音符的 pin 由 `Transport` 自动重定向到 `into`，
  并通过 `MergeReport.movedPins` 显式报告，触发 `scoreRegionV1` 冲突与 `ambiguousOutputPins`；
- 跨轨拖动（`Gesture.dragAcross`）：内容整体复制、清除 melisma 旗标、源 pin 由写时 transport 判死进墓地、目标轨零迁移。

三类手势不再维护平行状态，而是编译为标准 `SvsCommand.batch`，经统一 `SvsHistory` 与
`Command.executeReplay` 在单一历史边内原子提交，一步 `undo` 精确还原谱面与 pin 状态。
-/

set_option autoImplicit false

namespace NeumeCore

namespace Gestures

open NeumeCore.PinLifecycle

-- ============================================================
-- 1. 手势与错误类型
-- ============================================================

inductive GestureError where
  | unknownTrack (trackId : TrackId)
  | sameTrack (trackId : TrackId)
  | unknownNote (noteId : ElemId)
  | duplicateId (noteId : ElemId)
  | invalidSplitPoint (atTick startTick endTick : Nat)
  | emptySelection
  | idsNotAdjacent (ids : List ElemId)
  | invalidSpan (startTick endTick : Nat)
  | noteOverlap (startTick endTick : Nat)
  deriving Repr, DecidableEq

inductive Gesture where
  | splitNote (trackId : TrackId) (noteId newId : ElemId) (atTick : Nat)
  | mergeNotes (trackId : TrackId) (noteIds : List ElemId)
  | dragAcross
      (fromTrackId : TrackId) (noteId : ElemId)
      (toTrackId : TrackId) (newId : ElemId) (spanStart spanEnd : Nat)
  deriving Repr, DecidableEq

namespace Gesture

def label : Gesture → String
  | .splitNote _ _ _ _ => "split_note"
  | .mergeNotes _ _ => "merge_notes"
  | .dragAcross _ _ _ _ _ _ => "drag_across_tracks"

end Gesture

inductive GestureFailure where
  | gesture (err : GestureError)
  | history (err : HistoryError WorkspaceError)
  deriving Repr, DecidableEq

-- ============================================================
-- 2. 纯列表与报告结构
-- ============================================================

structure MovedPin where
  patchId : PatchId
  channel : PinChannel
  fromNoteId : ElemId
  noteId : ElemId
  deriving Repr, DecidableEq

structure MergeReport where
  movedPins : List MovedPin
  deriving Repr, DecidableEq

inductive GestureReport where
  | split
  | merge (report : MergeReport)
  | drag
  deriving Repr, DecidableEq

/-- 拆分后的音符列表：左子继承原 id，右子自动获得 melisma 旗标。 -/
def splitNotesList (noteId newId : ElemId) (atTick : Nat) :
    List PinNote → Except GestureError (List PinNote)
  | [] => .error (.unknownNote noteId)
  | n :: rest =>
      if n.id == noteId then
        if n.startTick < atTick && atTick < n.endTick then
          let left : PinNote := { n with endTick := atTick }
          let right : PinNote :=
            { n with
              id := newId
              startTick := atTick
              melismaFlag := true }
          .ok (left :: right :: rest)
        else
          .error (.invalidSplitPoint atTick n.startTick n.endTick)
      else
        match splitNotesList noteId newId atTick rest with
        | .ok tail => .ok (n :: tail)
        | .error err => .error err

def isPrefixIds : List ElemId → List ElemId → Bool
  | [], _ => true
  | _ :: _, [] => false
  | id :: idRest, cur :: curRest => cur == id && isPrefixIds idRest curRest

/-- 在序列中按序匹配连续相邻的 `ids`（与 `Space.adjacentRun` 同序）。 -/
def hasAdjacentSlice (ids : List ElemId) : List ElemId → Bool
  | [] => false
  | seq@(_ :: rest) => isPrefixIds ids seq || hasAdjacentSlice ids rest

def minNat : List Nat → Nat
  | [] => 0
  | x :: rest => rest.foldl Nat.min x

def maxNat : List Nat → Nat
  | [] => 0
  | x :: rest => rest.foldl Nat.max x

def mergeNotesList (into : ElemId) (absorbed : List ElemId) (mergedStart mergedEnd : Nat) :
    List PinNote → List PinNote
  | [] => []
  | n :: rest =>
      if n.id == into then
        { n with startTick := mergedStart, endTick := mergedEnd } ::
          mergeNotesList into absorbed mergedStart mergedEnd rest
      else if n.id ∈ absorbed then
        mergeNotesList into absorbed mergedStart mergedEnd rest
      else
        n :: mergeNotesList into absorbed mergedStart mergedEnd rest

/-- Tamale Merge 锚重定签：被吸收音符的 pin 重指向 `into`，绝不静默吞掉。 -/
def relocatePatch (into : ElemId) (absorbed : List ElemId) (patch : SvsPatch) :
    SvsPatch × Option MovedPin :=
  if patch.noteId ∈ absorbed && patch.noteId ≠ into then
    let moved : MovedPin :=
      { patchId := patch.pid
        channel := patch.pinChannel
        fromNoteId := patch.noteId
        noteId := into }
    (patch.retargetNote into, some moved)
  else
    (patch, none)

def relocatePatches (into : ElemId) (absorbed : List ElemId) :
    List SvsPatch → List SvsPatch × List MovedPin
  | [] => ([], [])
  | p :: rest =>
      let (p', m?) := relocatePatch into absorbed p
      let (tailPatches, tailMoved) := relocatePatches into absorbed rest
      match m? with
      | some m => (p' :: tailPatches, m :: tailMoved)
      | none => (p' :: tailPatches, tailMoved)

def spansOverlap (s1 e1 s2 e2 : Nat) : Bool :=
  decide (s1 < e2 ∧ s2 < e1)

def insertSortedNote (note : PinNote) : List PinNote → List PinNote
  | [] => [note]
  | cur :: rest =>
      if pinNoteLe note cur then note :: cur :: rest
      else cur :: insertSortedNote note rest

/-- 计算在按时间有序的 `space.ids` 中插入新音符时应跟随的前驱 ID。 -/
def insertionAfter (copied : PinNote) (track : SvsTrack) : Option ElemId :=
  track.space.ids.reverse.find? fun id =>
    (findNote track.notes id).any (fun n => pinNoteLe n copied)

-- ============================================================
-- 3. 手势规划：编译为标准 SvsCommand.batch
-- ============================================================

def fetchSvsTrack (ws : SvsWorkspace) (trackId : TrackId) :
    Except GestureError SvsTrack :=
  match Workspace.fetchTrack ws trackId with
  | .ok track => .ok track
  | .error _ => .error (.unknownTrack trackId)

/-- 规划 `SplitNote`：左子缩短到 `atTick`，右子以 `melismaFlag := true` 接续。 -/
def planSplit (ws : SvsWorkspace) (trackId : TrackId) (noteId newId : ElemId) (atTick : Nat) :
    Except GestureError (SvsCommand × GestureReport) := do
  let track ← fetchSvsTrack ws trackId
  if newId ∈ track.usedIds then
    .error (.duplicateId newId)
  else
    let some note := findNote track.notes noteId
      | .error (.unknownNote noteId)
    if note.startTick < atTick && atTick < note.endTick then
      let left : PinNote := { note with endTick := atTick }
      let right : PinNote := { note with id := newId, startTick := atTick, melismaFlag := true }
      let ops : List (Op ElemId) :=
        [.split noteId [noteId, newId],
         .retime noteId ((note.startTick : Coord), (note.endTick : Coord))
           ((note.startTick : Coord), (atTick : Coord))]
      let changes : SideChanges PinNote PinPayload :=
        { elements := [(noteId, .upsert (.content left)), (newId, .upsert (.content right))]
          spanSnapshot :=
            [(noteId, .upsert ((note.startTick : Coord), (atTick : Coord))),
             (newId, .upsert ((atTick : Coord), (note.endTick : Coord)))] }
      .ok (.batch [(trackId, ops, changes)] "SplitNote", .split)
    else
      .error (.invalidSplitPoint atTick note.startTick note.endTick)

/-- 规划 `MergeNotes`：合并 span 并通过原生 `.merge` 操作让写时 transport 重定向被吸收 pin。 -/
def planMerge (ws : SvsWorkspace) (trackId : TrackId) (noteIds : List ElemId) :
    Except GestureError (SvsCommand × GestureReport) := do
  let track ← fetchSvsTrack ws trackId
  match noteIds with
  | [] => .error .emptySelection
  | into :: absorbed =>
      match noteIds.find? (fun id => (findNote track.notes id).isNone) with
      | some missing => .error (.unknownNote missing)
      | none =>
          if !hasAdjacentSlice noteIds track.space.ids then
            .error (.idsNotAdjacent noteIds)
          else
            let selected := noteIds.filterMap (findNote track.notes)
            let mergedStart := minNat (selected.map PinNote.startTick)
            let mergedEnd := maxNat (selected.map PinNote.endTick)
            let some intoNote := findNote track.notes into
              | .error (.unknownNote into)
            let mergedInto : PinNote := { intoNote with startTick := mergedStart, endTick := mergedEnd }
            let mergeOps := if absorbed.isEmpty then [] else [.merge noteIds into]
            let ops : List (Op ElemId) :=
              mergeOps ++
                [.retime into ((intoNote.startTick : Coord), (intoNote.endTick : Coord))
                  ((mergedStart : Coord), (mergedEnd : Coord))]
            let changes : SideChanges PinNote PinPayload :=
              { elements := (into, .upsert (.content mergedInto)) ::
                  absorbed.map (fun id => (id, .delete))
                spanSnapshot := (into, .upsert ((mergedStart : Coord), (mergedEnd : Coord))) ::
                  absorbed.map (fun id => (id, .delete)) }
            let movedPins := track.patches.filterMap fun p =>
              if p.noteId ∈ absorbed && p.noteId ≠ into then
                some { patchId := p.pid, channel := p.pinChannel, fromNoteId := p.noteId, noteId := into }
              else
                none
            .ok (.batch [(trackId, ops, changes)] "MergeNotes", .merge { movedPins := movedPins })

/-- 规划跨轨拖动：源轨 `.delete` 使源 pin 死进墓地，目标轨 `.insert` 插入清除 `melismaFlag` 的副本。 -/
def planDrag (ws : SvsWorkspace) (fromTrackId : TrackId) (noteId : ElemId)
    (toTrackId : TrackId) (newId : ElemId) (spanStart spanEnd : Nat) :
    Except GestureError (SvsCommand × GestureReport) := do
  if fromTrackId == toTrackId then
    .error (.sameTrack fromTrackId)
  else if !(spanStart < spanEnd) then
    .error (.invalidSpan spanStart spanEnd)
  else
    let fromTrack ← fetchSvsTrack ws fromTrackId
    let toTrack ← fetchSvsTrack ws toTrackId
    let some srcNote := findNote fromTrack.notes noteId
      | .error (.unknownNote noteId)
    if newId ∈ toTrack.usedIds then
      .error (.duplicateId newId)
    else if toTrack.notes.any (fun n => spansOverlap n.startTick n.endTick spanStart spanEnd) then
      .error (.noteOverlap spanStart spanEnd)
    else
      let copiedNote : PinNote :=
        { id := newId
          startTick := spanStart
          endTick := spanEnd
          pitch := srcNote.pitch
          lyric := srcNote.lyric
          explicitPhonemes := srcNote.explicitPhonemes
          melismaFlag := false }
      let afterId := insertionAfter copiedNote toTrack
      let batches : List (TrackBatch PinNote PinPayload) :=
        [(fromTrackId, [.delete noteId],
          { elements := [(noteId, .delete)], spanSnapshot := [(noteId, .delete)] }),
         (toTrackId, [.insert newId afterId],
          { elements := [(newId, .upsert (.content copiedNote))]
            spanSnapshot := [(newId, .upsert ((spanStart : Coord), (spanEnd : Coord)))] })]
      .ok (.batch batches "DragNoteAcrossTracks", .drag)

def planGesture (ws : SvsWorkspace) : Gesture → Except GestureError (SvsCommand × GestureReport)
  | .splitNote trackId noteId newId atTick => planSplit ws trackId noteId newId atTick
  | .mergeNotes trackId noteIds => planMerge ws trackId noteIds
  | .dragAcross fromTrackId noteId toTrackId newId spanStart spanEnd =>
      planDrag ws fromTrackId noteId toTrackId newId spanStart spanEnd

/-- 不经过历史、仅在工作区上执行手势并返回报告。 -/
def applyGesture (ws : SvsWorkspace) (g : Gesture) :
    Except GestureFailure (SvsWorkspace × GestureReport) := do
  let (cmd, report) ← planGesture ws g |>.mapError GestureFailure.gesture
  match Command.executeReplay defaultPatchIdMinter ws cmd with
  | .ok (ws', _) => .ok (ws', report)
  | .error err => .error (.history (.execFailed err))

/-- 在统一 `SvsHistory` 上提交手势：恰好产生一条历史边，一步 `undo` 完整还原。 -/
def runGesture (h : SvsHistory) (g : Gesture) (pin : Option NodeId := none) :
    Except GestureFailure SvsHistory := do
  let (cmd, _) ← planGesture h.present g |>.mapError GestureFailure.gesture
  History.run (Command.executeReplay defaultPatchIdMinter) h cmd pin (some g.label)
    |>.mapError GestureFailure.history

end Gestures

end NeumeCore

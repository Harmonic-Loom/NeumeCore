import NeumeCore.PinLifecycle

/-!
# NeumeCore.Gestures

手势降级联动模型（Batch 4），严格对照：
- `apps/neume/lib/neume/operations/split_note.ex`（右子自动补 melisma 续音旗标）
- `apps/coconut/lib/coconut/edit/operations/merge_notes.ex` & `apps/neume/lib/neume/editor.ex`（`merge_notes/2`：`into` 保留内容、被吸收音符 pin 重定签到 `into`、`moved_pins` 显式报告、触发 `scoreRegionV1` 冲突与 `ambiguousOutputPins`）
- `apps/coconut/lib/coconut/edit/operations/drag_note_across_tracks.ex` & `apps/neume/lib/neume/multi_track.ex`（`drag_note_across_tracks/7`：跨轨复制内容、清除 melisma 旗标、源 pin 死进墓地不迁移）

全部手势经 `NeumeCore.History` 单一历史边提交，一步 `undo` 精确还原谱面与 pin 状态。
-/

set_option autoImplicit false

namespace NeumeCore

namespace Gestures

open NeumeCore.PinLifecycle

-- ============================================================
-- 1. 轨道与多轨手势状态
-- ============================================================

structure ScoreTrack where
  trackId : TrackId
  notes : List PinNote := []
  patches : List TrackPatch := []
  deadPatches : List (TrackPatch × DeadReason) := []
  usedIds : List ElemId := []
  deriving Repr, DecidableEq

abbrev MultiTrackState := List ScoreTrack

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

def findTrack (tracks : MultiTrackState) (trackId : TrackId) : Option ScoreTrack :=
  tracks.find? (fun t => t.trackId == trackId)

def putTrack (tracks : MultiTrackState) (updated : ScoreTrack) : MultiTrackState :=
  match tracks with
  | [] => [updated]
  | t :: rest =>
      if t.trackId == updated.trackId then updated :: rest
      else t :: putTrack rest updated

-- ============================================================
-- 2. SplitNote：左子继承原 id，右子自动获得 melisma 旗标
-- ============================================================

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

/-- 对单轨执行 `Neume.Operations.SplitNote`：右子自动携带 `melismaFlag := true`。 -/
def splitNoteOnTrack (track : ScoreTrack) (noteId newId : ElemId) (atTick : Nat) :
    Except GestureError ScoreTrack :=
  if newId ∈ track.usedIds then
    .error (.duplicateId newId)
  else
    match splitNotesList noteId newId atTick track.notes with
    | .error err => .error err
    | .ok nextNotes =>
        .ok
          { track with
            notes := nextNotes
            usedIds := track.usedIds ++ [newId] }

-- ============================================================
-- 3. MergeNotes：into 留内容原样，被吸收音符 pin 重定签并显式报告
-- ============================================================

structure MovedPin where
  patchId : String
  channel : PinChannel
  fromNoteId : ElemId
  noteId : ElemId
  deriving Repr, DecidableEq

structure MergeReport where
  movedPins : List MovedPin
  deriving Repr, DecidableEq

def isPrefixIds : List ElemId → List PinNote → Bool
  | [], _ => true
  | _ :: _, [] => false
  | id :: idRest, n :: nRest => n.id == id && isPrefixIds idRest nRest

/-- 在轨道音符序列中按序匹配连续相邻的 `ids`。 -/
def hasAdjacentSlice (ids : List ElemId) : List PinNote → Bool
  | [] => false
  | notes@(_ :: rest) => isPrefixIds ids notes || hasAdjacentSlice ids rest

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
def relocatePatch (into : ElemId) (absorbed : List ElemId) (patch : TrackPatch) :
    TrackPatch × Option MovedPin :=
  if patch.noteId ∈ absorbed && patch.noteId ≠ into then
    let moved : MovedPin :=
      { patchId := patch.id
        channel := patch.channel
        fromNoteId := patch.noteId
        noteId := into }
    ({ patch with noteId := into }, some moved)
  else
    (patch, none)

def relocatePatches (into : ElemId) (absorbed : List ElemId) :
    List TrackPatch → List TrackPatch × List MovedPin
  | [] => ([], [])
  | p :: rest =>
      let (p', m?) := relocatePatch into absorbed p
      let (tailPatches, tailMoved) := relocatePatches into absorbed rest
      match m? with
      | some m => (p' :: tailPatches, m :: tailMoved)
      | none => (p' :: tailPatches, tailMoved)

/-- 对单轨执行 `MergeNotes`：校验相邻切片、合并 span、重定签 pin 并返回显式 `movedPins`。 -/
def mergeNotesOnTrack (track : ScoreTrack) (noteIds : List ElemId) :
    Except GestureError (ScoreTrack × MergeReport) :=
  match noteIds with
  | [] => .error .emptySelection
  | into :: absorbed =>
      match noteIds.find? (fun id => (findNote track.notes id).isNone) with
      | some missing => .error (.unknownNote missing)
      | none =>
          if !hasAdjacentSlice noteIds track.notes then
            .error (.idsNotAdjacent noteIds)
          else
            let selected := noteIds.filterMap (findNote track.notes)
            let mergedStart := minNat (selected.map PinNote.startTick)
            let mergedEnd := maxNat (selected.map PinNote.endTick)
            let nextNotes := mergeNotesList into absorbed mergedStart mergedEnd track.notes
            let (nextPatches, movedPins) := relocatePatches into absorbed track.patches
            .ok
              ({ track with
                 notes := nextNotes
                 patches := nextPatches },
               { movedPins := movedPins })

-- ============================================================
-- 4. DragNoteAcrossTracks：复制内容、清 melisma、源 pin 死进墓地
-- ============================================================

def spansOverlap (s1 e1 s2 e2 : Nat) : Bool :=
  decide (s1 < e2 ∧ s2 < e1)

def insertSortedNote (note : PinNote) : List PinNote → List PinNote
  | [] => [note]
  | cur :: rest =>
      if pinNoteLe note cur then note :: cur :: rest
      else cur :: insertSortedNote note rest

/-- 跨轨拖拽：源轨删音符并杀死其全部 pin；目标轨插入清除 `melismaFlag` 的内容副本。 -/
def dragNoteAcrossTracks (tracks : MultiTrackState) (fromTrackId : TrackId)
    (noteId : ElemId) (toTrackId : TrackId) (newId : ElemId) (spanStart spanEnd : Nat) :
    Except GestureError MultiTrackState :=
  if fromTrackId == toTrackId then
    .error (.sameTrack fromTrackId)
  else if !(spanStart < spanEnd) then
    .error (.invalidSpan spanStart spanEnd)
  else
    match findTrack tracks fromTrackId with
    | none => .error (.unknownTrack fromTrackId)
    | some fromTrack =>
        match findTrack tracks toTrackId with
        | none => .error (.unknownTrack toTrackId)
        | some toTrack =>
            match findNote fromTrack.notes noteId with
            | none => .error (.unknownNote noteId)
            | some srcNote =>
                if newId ∈ toTrack.usedIds then
                  .error (.duplicateId newId)
                else if toTrack.notes.any (fun n => spansOverlap n.startTick n.endTick spanStart spanEnd) then
                  .error (.noteOverlap spanStart spanEnd)
                else
                  let nextFromNotes := fromTrack.notes.filter (fun n => n.id != noteId)
                  let survivingPatches := fromTrack.patches.filter (fun p => p.noteId != noteId)
                  let newlyDead :=
                    (fromTrack.patches.filter (fun p => p.noteId == noteId)).map fun p =>
                      (p, DeadReason.discarded "deleted")
                  let nextFromTrack : ScoreTrack :=
                    { fromTrack with
                      notes := nextFromNotes
                      patches := survivingPatches
                      deadPatches := fromTrack.deadPatches ++ newlyDead }
                  let copiedNote : PinNote :=
                    { id := newId
                      startTick := spanStart
                      endTick := spanEnd
                      pitch := srcNote.pitch
                      lyric := srcNote.lyric
                      explicitPhonemes := srcNote.explicitPhonemes
                      melismaFlag := false }
                  let nextToTrack : ScoreTrack :=
                    { toTrack with
                      notes := insertSortedNote copiedNote toTrack.notes
                      usedIds := toTrack.usedIds ++ [newId] }
                  .ok (putTrack (putTrack tracks nextFromTrack) nextToTrack)

-- ============================================================
-- 5. 接入 History：全部手势单一历史边与一步 undo
-- ============================================================

inductive GestureCmd where
  | splitNote (trackId : TrackId) (noteId newId : ElemId) (atTick : Nat)
  | mergeNotes (trackId : TrackId) (noteIds : List ElemId)
  | dragAcross
      (fromTrackId : TrackId) (noteId : ElemId)
      (toTrackId : TrackId) (newId : ElemId) (spanStart spanEnd : Nat)
  deriving Repr, DecidableEq

def applyGesture (state : MultiTrackState) (cmd : GestureCmd) :
    Except GestureError (MultiTrackState × GestureCmd) :=
  match cmd with
  | .splitNote trackId noteId newId atTick =>
      match findTrack state trackId with
      | none => .error (.unknownTrack trackId)
      | some track =>
          match splitNoteOnTrack track noteId newId atTick with
          | .error err => .error err
          | .ok nextTrack => .ok (putTrack state nextTrack, cmd)
  | .mergeNotes trackId noteIds =>
      match findTrack state trackId with
      | none => .error (.unknownTrack trackId)
      | some track =>
          match mergeNotesOnTrack track noteIds with
          | .error err => .error err
          | .ok (nextTrack, _) => .ok (putTrack state nextTrack, cmd)
  | .dragAcross fromTrackId noteId toTrackId newId spanStart spanEnd =>
      match dragNoteAcrossTracks state fromTrackId noteId toTrackId newId spanStart spanEnd with
      | .error err => .error err
      | .ok nextState => .ok (nextState, cmd)

abbrev GestureHistory := History MultiTrackState GestureCmd

def runGesture (h : GestureHistory) (cmd : GestureCmd) (pin : Option NodeId := none) :
    Except (HistoryError GestureError) GestureHistory :=
  History.run applyGesture h cmd pin (some "gesture")

end Gestures

end NeumeCore

import NeumeCore.Editing.Workspace
import NeumeCore.Editing.History

/-!
# NeumeCore.Command

可记录的已解析工作区写命令（镜像 `Coconut.Edit.Command`，设计文档 §12.4）。

设计要点：
- 完整覆盖 Coconut 全部 11 种写命令；
- 实时写入与历史重放共用同一分派表 `execute`（§12.4 纪律 3：无重放专用实现）；
- `execute` 返回 `(newWorkspace, resolvedCommand)`：
  - `attachPatches` / `repatchPatches` 把铸造后的 patch ID 回填入 `resolvedCommand`；
  - `consumeDead` 把排空出的坟场条目回填入 `resolvedCommand`（重放时重新排空，忽略存储的旧 payload）；
  - `batch` 在重放模式（`expectedVersion = none`）下默认对齐当前 `ws.editVersion`；
- 由此直接满足 `History.ReplayConsistent (Command.executeReplay minter)`，无缝接入 C1 泛型 `History`。
-/

set_option autoImplicit false

namespace NeumeCore

/-- 全部 11 种可记录工作区写命令。 -/
inductive Command (V Meta Extras Payload : Type) where
  | batch (batches : List (TrackBatch V Payload)) (label : String := "Edit")
  | attachPatches (patches : List (EditPatch Payload)) (label : String := "AttachPatches")
  | discardPatches (entries : List (TrackId × PatchId × String)) (label : String := "DiscardPatches")
  | repatchPatches (discards : List (TrackId × PatchId × String))
      (patches : List (EditPatch Payload)) (label : String := "RepatchPatches")
  | addTrack (track : Track V Meta Extras Payload) (label : String := "AddTrack")
  | removeTrack (trackId : TrackId) (label : String := "RemoveTrack")
  | renameTrack (trackId : TrackId) (name : Option String) (label : String := "RenameTrack")
  | putTrackMetadata (trackId : TrackId) (metadata : Meta) (label : String := "PutTrackMetadata")
  | putTrackExtras (trackId : TrackId) (extras : Extras) (label : String := "PutTrackExtras")
  | setTimeSigs (events : List TimeSigEvent) (label : String := "SetTimeSigs")
  | consumeDead (drained : List (EditPatch Payload × DeadReason) := []) (label : String := "ConsumeDead")
  deriving Repr, DecidableEq

namespace Command

/-- 提取命令展示标签。 -/
def label {V Meta Extras Payload : Type} : Command V Meta Extras Payload → String
  | .batch _ l => l
  | .attachPatches _ l => l
  | .discardPatches _ l => l
  | .repatchPatches _ _ l => l
  | .addTrack _ l => l
  | .removeTrack _ l => l
  | .renameTrack _ _ l => l
  | .putTrackMetadata _ _ l => l
  | .putTrackExtras _ _ l => l
  | .setTimeSigs _ l => l
  | .consumeDead _ l => l

/--
统一命令执行入口（镜像 `Coconut.Edit.Command.execute/3`）：
- `expectedVersion = some v`：用于外部实时写入口校验乐观锁；
- `expectedVersion = none`：用于默认写入与历史重放（自动对齐当前 `ws.editVersion`）。
-/
def execute {V Meta Extras Payload : Type}
    (minter : PatchIdMinter)
    (ws : Workspace V Meta Extras Payload)
    (cmd : Command V Meta Extras Payload)
    (expectedVersion : Option Version := none) :
    Except WorkspaceError (Workspace V Meta Extras Payload × Command V Meta Extras Payload) :=
  match cmd with
  | .batch batches l =>
      let expected := expectedVersion.getD ws.editVersion
      match Workspace.applyBatches ws expected batches with
      | .ok ws' => .ok (ws', .batch batches l)
      | .error e => .error e
  | .attachPatches patches l =>
      match Workspace.attachPatches minter ws patches with
      | .ok (ws', minted) => .ok (ws', .attachPatches minted l)
      | .error e => .error e
  | .discardPatches entries l =>
      match Workspace.discardPatches ws entries with
      | .ok ws' => .ok (ws', .discardPatches entries l)
      | .error e => .error e
  | .repatchPatches discards patches l =>
      match Workspace.discardPatches ws discards with
      | .error e => .error e
      | .ok ws1 =>
          match Workspace.attachPatches minter ws1 patches with
          | .error e => .error e
          | .ok (ws2, minted) => .ok (ws2, .repatchPatches discards minted l)
  | .addTrack track l =>
      match Workspace.addTrack ws track with
      | .ok ws' => .ok (ws', .addTrack track l)
      | .error e => .error e
  | .removeTrack trackId l =>
      match Workspace.removeTrack ws trackId with
      | .ok ws' => .ok (ws', .removeTrack trackId l)
      | .error e => .error e
  | .renameTrack trackId name l =>
      match Workspace.renameTrack ws trackId name with
      | .ok ws' => .ok (ws', .renameTrack trackId name l)
      | .error e => .error e
  | .putTrackMetadata trackId metaVal l =>
      match Workspace.putTrackMetadata ws trackId metaVal with
      | .ok ws' => .ok (ws', .putTrackMetadata trackId metaVal l)
      | .error e => .error e
  | .putTrackExtras trackId extrasVal l =>
      match Workspace.putTrackExtras ws trackId extrasVal with
      | .ok ws' => .ok (ws', .putTrackExtras trackId extrasVal l)
      | .error e => .error e
  | .setTimeSigs events l =>
      match Workspace.setTimeSigs ws events with
      | .ok ws' => .ok (ws', .setTimeSigs events l)
      | .error e => .error e
  | .consumeDead _ l =>
      let (dead, ws') := Workspace.takeDeadPatches ws
      .ok (ws', .consumeDead dead l)

/-- 供 `NeumeCore.History` 直接消费的标准执行函数（`expectedVersion := none`）。 -/
def executeReplay {V Meta Extras Payload : Type} (minter : PatchIdMinter) :
    Workspace V Meta Extras Payload →
    Command V Meta Extras Payload →
    Except WorkspaceError (Workspace V Meta Extras Payload × Command V Meta Extras Payload) :=
  fun ws cmd => execute minter ws cmd none

/-- 排空工作区坟场：有死 patch 时作为一条 `consumeDead` 历史边提交；为空时不落边（镜像 `History.take_dead_patches/1`）。 -/
def takeDeadPatchesInHistory {V Meta Extras Payload : Type}
    (minter : PatchIdMinter)
    (h : History (Workspace V Meta Extras Payload) (Command V Meta Extras Payload)) :
    List (EditPatch Payload × DeadReason) ×
      History (Workspace V Meta Extras Payload) (Command V Meta Extras Payload) :=
  let (dead, ws') := Workspace.takeDeadPatches h.present
  if dead.isEmpty then
    ([], h)
  else
    let resolved := Command.consumeDead dead "ConsumeDead"
    (dead, History.commit (executeReplay minter) h resolved ws' (some "ConsumeDead"))

end Command
end NeumeCore

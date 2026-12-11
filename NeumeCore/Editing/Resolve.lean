import NeumeCore.Editing.Workspace
import NeumeCore.Generic.CheckEngine

/-!
# NeumeCore.Resolve

引擎无关的两阶段检查与端口折叠（镜像 `Coconut.Render.Resolve` 与 `Tamale.Patch.resolve/2`）。

通用裁决算法（`ChannelSpec`、`resolveOne`、`resolveAll`、`foldResolved`、`runCheckWith`）
位于 `NeumeCore.Generic.CheckEngine`，不依赖 `Workspace`；本模块将其实例化到
`Workspace V Meta Extras Payload` 上，提供基于 `WarpProvider` 的检查期 Transport。

设计要点：
- **两阶段流水线（`runCheck`）**：
  1. **Transport（`transportAll`）**：遍历工作区全部轨道（`Workspace.allTracks`，含 globals），
     复用既有 `WarpProvider.forCoord` 与 `Track.transportPatches`；传输失败者转化为
     `CheckEntryKind.transport` 条目。
  2. **Resolve（`resolveAll`）**：对幸存 patch 按 `channel` 查找调用方传入的 `ChannelSpec`：
     - 未注册 channel → `CheckEntryKind.unknownChannel`；
     - `resolveStage = .probe` → 跳过静态 digest 裁决（不调用 `projection` / `digest`），原样放行 payload；
     - `resolveStage = .static` → 调用 `projection ws patch` 产出当前底料，再以 `digest` 与
       `patch.baseDigest` 零容忍比对，失配记 `CheckEntryKind.conflict`，投影失败记 `CheckEntryKind.projectionFailed`。
- **无短路聚合 + 单条一票否决**：两阶段全部条目合并聚合，仅当合并列表为空时返回
  `Verdict.passed interventions survivors`；存在任意一条失败即整体返回 `Verdict.failed entries`。
- **端口折叠（`foldResolved`）**：通过裁决的 `(patch, payload)` 经各 channel 的 `target` 扇出为
  `(PortRef, Val)` 绑定列表，按遍历序以 `putAssoc` 折叠（同端口后写覆盖前写，端口键无重复）。
- 本模块保持彻底引擎无关：不引入语音学、音素、声库、ONNX 或运行时执行身份。
-/

set_option autoImplicit false

namespace NeumeCore
namespace Resolve

export NeumeCore.Generic
  (ResolveStage PortRef DigestCheckResult resolveDigest ChannelSpec ChannelRegistry
    CheckEntryKind CheckEntry Verdict mkTransportEntry resolveOne resolvePatch resolveAll
    putBindings foldChannel foldResolved runCheckWith)

/-- 统计工作区全部轨道（含 globals）上的存活 patch 总数。 -/
def totalPatches {V Meta Extras Payload : Type}
    (ws : Workspace V Meta Extras Payload) : Nat :=
  ((Workspace.allTracks ws).map (fun (_, t) => t.patches.length)).sum

-- ============================================================
-- 阶段一：Transport
-- ============================================================

/-- 对单条轨道执行检查期 Transport（空 patch 列表快速短路返回空对）。 -/
def transportTrack {V Meta Extras Payload ProjErr : Type}
    (ws : Workspace V Meta Extras Payload)
    (track : Track V Meta Extras Payload) :
    List (EditPatch Payload) × List (CheckEntry Payload ProjErr) :=
  if track.patches.isEmpty then
    ([], [])
  else
    let provider :=
      WarpProvider.forCoord track.coordDomain track.spansByVersion (Track.metricAnchors track.patches)
        (Workspace.warpContext ws track)
    let (survivors, dead) := Track.transportPatches track (some provider)
    let entries := dead.map (fun (p, reason) => mkTransportEntry p reason)
    (survivors, entries)

/-- 对轨道列表顺序执行检查期 Transport，保持轨道与轨道内 patch 的原始顺序。 -/
def transportTracks {V Meta Extras Payload ProjErr : Type}
    (ws : Workspace V Meta Extras Payload) :
    List (TrackId × Track V Meta Extras Payload) →
    List (EditPatch Payload) × List (CheckEntry Payload ProjErr)
  | [] => ([], [])
  | (_, track) :: rest =>
      let (surv, entries) := transportTrack (ProjErr := ProjErr) ws track
      let (survRest, entriesRest) := transportTracks ws rest
      (surv ++ survRest, entries ++ entriesRest)

/-- 对工作区全部轨道（globals 在前，tracks 在后）执行检查期 Transport。 -/
def transportAll {V Meta Extras Payload ProjErr : Type}
    (ws : Workspace V Meta Extras Payload) :
    List (EditPatch Payload) × List (CheckEntry Payload ProjErr) :=
  transportTracks ws (Workspace.allTracks ws)

-- ============================================================
-- 总入口（通用引擎的 Workspace 实例）
-- ============================================================

/--
两阶段检查总入口（镜像 `Coconut.Render.Resolve.run_check/3`）：
1. 对全工作区轨道跑 Transport；
2. 对幸存 patch 无短路跑 Resolve；
3. 合并两阶段条目：空则折叠端口返回 `.passed`，非空则一票否决返回 `.failed`。
-/
def runCheck {V Meta Extras Payload Base ProjErr Node Port Val : Type}
    [DecidableEq Node] [DecidableEq Port]
    (digest : Base → String)
    (ws : Workspace V Meta Extras Payload)
    (channels : ChannelRegistry (Workspace V Meta Extras Payload) Payload Base ProjErr Node Port Val) :
    Verdict Payload ProjErr Node Port Val :=
  runCheckWith (transportAll (ProjErr := ProjErr)) digest ws channels

theorem runCheck_eq {V Meta Extras Payload Base ProjErr Node Port Val : Type}
    [DecidableEq Node] [DecidableEq Port]
    (digest : Base → String)
    (ws : Workspace V Meta Extras Payload)
    (channels : ChannelRegistry (Workspace V Meta Extras Payload) Payload Base ProjErr Node Port Val) :
    runCheck digest ws channels =
      let (survivors, transportEntries) := transportAll (ProjErr := ProjErr) ws
      let (resolved, resolveEntries) := resolveAll digest ws channels survivors
      match transportEntries ++ resolveEntries with
      | [] => .passed (foldResolved channels resolved) survivors
      | entries => .failed entries := rfl

end Resolve
end NeumeCore

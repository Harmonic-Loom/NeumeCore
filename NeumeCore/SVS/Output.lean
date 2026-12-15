import NeumeCore.Generic.PinBinding
import NeumeCore.SVS.OutputPipeline

/-! 输出编辑与 schema 隔离；保留原模块作为输出 API 的统一入口。 -/
set_option autoImplicit false

namespace NeumeCore
namespace Output

-- ============================================================
-- 7. `Neume.Output.split` / `pins?`：与 普通 轨道分流
-- ============================================================

structure ChannelPinRef where
  noteId : ElemId
  schema : PayloadSchema
  deriving Repr, DecidableEq

def isOutputSchema (schema : PayloadSchema) : Bool :=
  schema == .modelOutputV1

/-- 严格对照 `Neume.Output.split/1`：按 `modelOutputV1` 将同轨 pin 分为 output 与非 output 两簇。 -/
def splitPins (pins : List ChannelPinRef) : List ChannelPinRef × List ChannelPinRef :=
  (pins.filter (fun p => isOutputSchema p.schema),
   pins.filter (fun p => !isOutputSchema p.schema))

def hasOutputPins (pins : List ChannelPinRef) : Bool :=
  pins.any (fun p => isOutputSchema p.schema)

-- ============================================================
-- 8. `Neume.OutputEditor`：提取、显式写入、重挂与双向隔离墙
-- ============================================================

structure ExtractedRegion where
  projection : OutputProjection
  blocked : Bool
  deriving Repr, DecidableEq

structure ExtractedOutput where
  regions : List ((ElemId × OutputChannel) × ExtractedRegion)
  entries : List OutputEntry
  deriving Repr, DecidableEq

inductive OutputEditorError where
  | upstreamOutputConflict
  | outputRegionUnavailable (noteId : ElemId) (channel : OutputChannel)
  | outputContextChanged
  | ordinaryPinRequiresExplicitRemoval
  | outputPinNotFound (patchId : String)
  | invalidPayload (reason : OutputConflictReason)
  | invalidFeature
  deriving Repr, DecidableEq

/-- 轨道在册 patch 的输出编辑器视图（覆盖 普通与模型输出）。 -/
structure SlotPatch where
  id : String
  noteId : ElemId
  channel : OutputChannel
  schema : PayloadSchema
  baseDigest : String
  payload : Option OutputPayload
  feature : Option (OutputBase × Coord) := none
  anchorVersion : Nat := outputAnchorVersion
  deriving Repr, DecidableEq

def SlotPatch.toOutputPin (patch : SlotPatch) : Except OutputEditorError (ElemId × OutputPin) := do
  if patch.schema != .modelOutputV1 then throw .ordinaryPinRequiresExplicitRemoval
  let some payload := patch.payload | throw (.outputPinNotFound patch.id)
  return (patch.noteId, { patchId := some patch.id, channel := patch.channel,
                          baseDigest := patch.baseDigest, payload := payload, feature := patch.feature,
                          anchorVersion := patch.anchorVersion })

inductive OutputRepatchStatus where
  | repatched
  | degraded (reason : OutputEditorError)
  deriving Repr, DecidableEq

def hasDurationEntry (entries : List OutputEntry) : Bool :=
  entries.any (fun e => e.channel == .duration)

def extractPacketRegions (packet : OutputPacket)
    (acc : List ((ElemId × OutputChannel) × ExtractedRegion)) :
    List ((ElemId × OutputChannel) × ExtractedRegion) :=
  packet.projections.foldl
    (fun regAcc (ch, table) =>
      table.foldl
        (fun innerAcc (noteId, res) =>
          match res with
          | .ok proj =>
              let blocked := ch == .pitch && hasDurationEntry packet.entries
              putAssoc innerAcc (noteId, ch) { projection := proj, blocked := blocked }
          | .error _ => innerAcc)
        regAcc)
    acc

/-- 严格对照 `OutputEditor.extract/1`：从各乐句输出 packet 汇总 `(noteId, channel)` 投影与阻断标记。 -/
def extractFromPackets (packets : List OutputPacket) : ExtractedOutput :=
  { regions := packets.foldl (fun acc pkt => extractPacketRegions pkt acc) []
    entries := packets.flatMap (fun pkt => pkt.entries) }

/-- 严格对照 `OutputEditor.projection/3`：被上游 duration 冲突阻断的 pitch 区域禁止写入/重挂。 -/
def fetchRegion (extracted : ExtractedOutput) (noteId : ElemId) (channel : OutputChannel) :
    Except OutputEditorError OutputProjection :=
  match lookupAssoc extracted.regions (noteId, channel) with
  | some region =>
      if region.blocked then
        .error .upstreamOutputConflict
      else
        .ok region.projection
  | none => .error (.outputRegionUnavailable noteId channel)

def sameSlot (noteId : ElemId) (channel : OutputChannel) (p : SlotPatch) : Bool :=
  p.channel == channel && p.noteId == noteId

/-- 严格对照 `OutputEditor.put_projection/5`：
1. 校验 payload 合法性；
2. 同槽所有在册 patch 必须全为 `modelOutputV1`，否则返回 `:ordinary_pin_requires_explicit_removal`；
3. 丢弃同槽旧输出 pin 并挂上以新底料签名的新输出 pin。 -/
def putProjection (digest : OutputBase → String) (patches : List SlotPatch)
    (newPatchId : String) (noteId : ElemId) (channel : OutputChannel)
    (payload : OutputPayload) (proj : OutputProjection) (expected : Option String := none)
    (tolerance : Option Coord := none) :
    Except OutputEditorError (List SlotPatch) :=
  let observed := digest proj.base
  match checkOutput channel payload proj (expected.getD observed) observed with
  | .error .baseChanged => .error .outputContextChanged
  | .error reason => .error (.invalidPayload reason)
  | .ok () =>
      let existing := patches.filter (sameSlot noteId channel)
      if existing.all (fun p => isOutputSchema p.schema) then
        if tolerance.any (fun value => channel != .pitch || !acceptsFrames proj.base proj.base value) then
          .error .invalidFeature
        else
          let kept := patches.filter (fun p => !sameSlot noteId channel p)
          let fresh : SlotPatch :=
            { id := newPatchId
              noteId := noteId
              channel := channel
              schema := .modelOutputV1
              baseDigest := observed
              anchorVersion := outputAnchorVersion
              payload := some payload
              feature := tolerance.map (fun value => (proj.base, value)) }
          .ok (kept ++ [fresh])
      else
        .error .ordinaryPinRequiresExplicitRemoval

/-- 严格对照 `OutputEditor.put/5`：先查未阻断区域，再校验 `expectedDigest` 防陈旧上下文，最后落库。 -/
def outputPut (digest : OutputBase → String) (extracted : ExtractedOutput)
    (patches : List SlotPatch) (newPatchId : String) (noteId : ElemId)
    (channel : OutputChannel) (payload : OutputPayload) (expectedDigest : String) (tolerance : Option Coord := none) :
    Except OutputEditorError (List SlotPatch) :=
  match fetchRegion extracted noteId channel with
  | .error err => .error err
  | .ok proj =>
      putProjection digest patches newPatchId noteId channel payload proj (some expectedDigest) tolerance

/-- 严格对照 `OutputEditor.repatch/2`：
- 未找到目标输出 pin 返回 `.error (.outputPinNotFound patchId)`；
- 区域不可用或被上游阻断返回对应 `.error`；
- 区域可用但 `putProjection` 失败（如预算变化）时降级返回 `.ok (patches, .degraded reason)`，原 patch 列表保持不变。 -/
def outputRepatch (digest : OutputBase → String) (extracted : ExtractedOutput)
    (patches : List SlotPatch) (patchId newPatchId : String) :
    Except OutputEditorError (List SlotPatch × OutputRepatchStatus) :=
  match patches.find? (fun p => p.id == patchId) with
  | none => .error (.outputPinNotFound patchId)
  | some patch =>
      match patch.schema, patch.payload with
      | .modelOutputV1, some payload =>
          match fetchRegion extracted patch.noteId patch.channel with
          | .error err => .error err
          | .ok proj =>
              match putProjection digest patches newPatchId patch.noteId patch.channel payload proj none (patch.feature.map Prod.snd) with
              | .ok nextPatches => .ok (nextPatches, .repatched)
              | .error reason => .ok (patches, .degraded reason)
      | _, _ => .error (.outputPinNotFound patchId)

end Output

end NeumeCore

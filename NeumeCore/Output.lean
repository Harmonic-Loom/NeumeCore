import NeumeCore.Pin

/-!
# NeumeCore.Output

D5：模型输出干预（`model_output_v1`）、`OutputPipeline`（Duration → Pitch → Result
有向级联）与 `OutputEditor`（提取、显式写入、重挂与 legacy/v2 双向隔离墙）的纯语义模型。

严格对照：
- `apps/neume/lib/neume/output.ex`
- `apps/neume/lib/neume/output_pipeline.ex`
- `apps/neume/lib/neume/output_editor.ex`

所有连续数值均保持精确 `Coord`（有理数），不引入 IEEE 754 浮点近似或运行身份字段。
-/

set_option autoImplicit false

namespace NeumeCore

namespace Output

/-- 输出干预支持的模型阶段通道。 -/
inductive OutputChannel where
  | duration
  | pitch
  deriving Repr, DecidableEq

/-- packet 中单个音素段的帧区间（局部帧轴）。 -/
structure OutputSegment where
  noteId : Option ElemId
  language : String
  symbol : String
  startFrame : Nat
  endFrame : Nat
  deriving Repr, DecidableEq

/-- 投影底料中规范化的音素段形状（相对该音符首帧偏移）。 -/
structure SegmentShape where
  language : String
  phoneme : String
  startOffset : Nat
  endOffset : Nat
  deriving Repr, DecidableEq

/-- 模型输出的精确值序列：duration 为逐段帧长，pitch 为逐帧 MIDI。 -/
inductive PacketValues where
  | duration (frames : List Nat)
  | pitch (frames : List Coord)
  deriving Repr, DecidableEq

/-- `model_output_base_v1`：局部输出底料，钉绝对帧起止、帧率、段形状与输出值，不含运行身份。 -/
structure OutputBase where
  channel : OutputChannel
  startFrame : Int
  endFrame : Int
  frameRate : Coord
  segments : List SegmentShape
  values : PacketValues
  deriving Repr, DecidableEq

/-- 单个音符在一个输出阶段上的局部投影。 -/
structure OutputProjection where
  base : OutputBase
  values : PacketValues
  segments : List SegmentShape
  startFrame : Nat
  endFrame : Nat
  indices : List Nat
  frameRate : Coord
  deriving Repr, DecidableEq

/-- 用户写入 `model_output_v1` pin 的负载。 -/
inductive OutputPayload where
  | duration (frames : List Int)
  | pitch (points : List (Int × Coord))
  deriving Repr, DecidableEq

/-- 输出阶段冲突与模型失败原因。 -/
inductive OutputConflictReason where
  | upstreamOutputConflict
  | outputRegionUnavailable (noteId : ElemId)
  | baseChanged
  | invalidDurationBudget
  | invalidOutputPitchPoints
  | invalidOutputValues
  | modelFailed (reason : String)
  deriving Repr, DecidableEq

inductive OutputEntryKind where
  | conflict
  | model
  deriving Repr, DecidableEq

/-- 输出阶段聚合条目（冲突或下游模型失败）。 -/
structure OutputEntry where
  kind : OutputEntryKind
  channel : OutputChannel
  patchId : Option String
  noteId : Option ElemId
  reason : OutputConflictReason
  deriving Repr, DecidableEq

/-- 参与 `merge` 的输出型 pin 记录。 -/
structure OutputPin where
  patchId : Option String
  channel : OutputChannel
  baseDigest : String
  payload : OutputPayload
  deriving Repr, DecidableEq

abbrev ProjectionTable := List (ElemId × Except OutputConflictReason OutputProjection)

instance : DecidableEq (Except OutputConflictReason OutputProjection)
  | .ok left, .ok right =>
      if heq : left = right then
        isTrue (by subst heq; rfl)
      else
        isFalse (by intro h; cases h; exact heq rfl)
  | .error left, .error right =>
      if heq : left = right then
        isTrue (by subst heq; rfl)
      else
        isFalse (by intro h; cases h; exact heq rfl)
  | .ok _, .error _ => isFalse (by intro h; cases h)
  | .error _, .ok _ => isFalse (by intro h; cases h)

/-- 在 Duration → Pitch → Result 间流动的纯数据包。 -/
structure OutputPacket where
  channel : OutputChannel
  values : PacketValues
  segments : List OutputSegment
  entries : List OutputEntry
  projections : List (OutputChannel × ProjectionTable)
  frameRate : Coord
  frameOffset : Int
  available : Bool := true
  deriving Repr, DecidableEq

-- ============================================================
-- 1. 通用关联列表与算术辅助
-- ============================================================

def putAssoc {κ α : Type} [DecidableEq κ] (assoc : List (κ × α)) (k : κ) (v : α) :
    List (κ × α) :=
  match assoc with
  | [] => [(k, v)]
  | (k', v') :: rest =>
      if k' = k then (k, v) :: rest else (k', v') :: putAssoc rest k v

def sumNat : List Nat → Nat
  | [] => 0
  | x :: rest => x + sumNat rest

def sumInt : List Int → Int
  | [] => 0
  | x :: rest => x + sumInt rest

def allNonNeg (vals : List Int) : Bool :=
  vals.all (fun v => decide (0 ≤ v))

def minStartAux (cur : Nat) : List OutputSegment → Nat
  | [] => cur
  | seg :: rest => minStartAux (Nat.min cur seg.startFrame) rest

def maxEndAux (cur : Nat) : List OutputSegment → Nat
  | [] => cur
  | seg :: rest => maxEndAux (Nat.max cur seg.endFrame) rest

def matchingIndicesAux (noteId : ElemId) (idx : Nat) : List OutputSegment → List Nat
  | [] => []
  | seg :: rest =>
      if seg.noteId = some noteId then
        idx :: matchingIndicesAux noteId (idx + 1) rest
      else
        matchingIndicesAux noteId (idx + 1) rest

def durationValuesAt (frames : List Nat) (indices : List Nat) : List Nat :=
  indices.map (fun i => frames[i]?.getD 0)

def pitchSlice (frames : List Coord) (first last : Nat) : List Coord :=
  (frames.drop first).take (last - first)

def collectNoteIdsAux (seen : List ElemId) : List OutputSegment → List ElemId
  | [] => []
  | seg :: rest =>
      match seg.noteId with
      | none => collectNoteIdsAux seen rest
      | some id =>
          if id ∈ seen then
            collectNoteIdsAux seen rest
          else
            id :: collectNoteIdsAux (id :: seen) rest

def collectNoteIds (segs : List OutputSegment) : List ElemId :=
  collectNoteIdsAux [] segs

-- ============================================================
-- 2. `Neume.Output.project/2`：局部底料投影
-- ============================================================

def projectValues (packet : OutputPacket) (first last : Nat) (indices : List Nat) :
    PacketValues :=
  match packet.channel, packet.values with
  | .pitch, .pitch frames => .pitch (pitchSlice frames first last)
  | .duration, .duration frames => .duration (durationValuesAt frames indices)
  | .pitch, .duration _ => .pitch []
  | .duration, .pitch _ => .duration []

/-- 按音符实际音素边界投影局部底料与帧范围；找不到匹配段则返回 `:output_region_unavailable`。 -/
def project (packet : OutputPacket) (noteId : ElemId) :
    Except OutputConflictReason OutputProjection :=
  match packet.segments.filter (fun seg => seg.noteId == some noteId) with
  | [] => .error (.outputRegionUnavailable noteId)
  | seg :: rest =>
      let first := minStartAux seg.startFrame rest
      let last := maxEndAux seg.endFrame rest
      let indices := matchingIndicesAux noteId 0 packet.segments
      let vals := projectValues packet first last indices
      let shape :=
        (seg :: rest).map fun s =>
          { language := s.language
            phoneme := s.symbol
            startOffset := s.startFrame - first
            endOffset := s.endFrame - first }
      let base : OutputBase :=
        { channel := packet.channel
          startFrame := (first : Int) + packet.frameOffset
          endFrame := (last : Int) + packet.frameOffset
          frameRate := packet.frameRate
          segments := shape
          values := vals }
      .ok
        { base := base
          values := vals
          segments := shape
          startFrame := first
          endFrame := last
          indices := indices
          frameRate := packet.frameRate }

/-- 一次性投影 packet 中所有非空 `noteId` 的底料快照。 -/
def projectAll (packet : OutputPacket) : ProjectionTable :=
  (collectNoteIds packet.segments).map (fun id => (id, project packet id))

-- ============================================================
-- 3. `Neume.Output.validate/3`：预算与点列合法性校验
-- ============================================================

def strictlyIncreasingFrames : List (Int × Coord) → Bool
  | [] => true
  | [_] => true
  | (a, _) :: (b, y) :: rest => decide (a < b) && strictlyIncreasingFrames ((b, y) :: rest)

def validPitchPoint (frames : Nat) (pt : Int × Coord) : Bool :=
  decide (0 ≤ pt.1) &&
    decide (pt.1 < (frames : Int)) &&
    decide ((0 : Coord) ≤ pt.2) &&
    decide (pt.2 ≤ (127 : Coord))

/-- 严格对照 `Neume.Output.validate/3`：
- duration：长度一致、全非负整数、总和 > 0 且保持原预算；
- pitch：点数在 `1..256`、帧偏移在 `[0, frames)`、MIDI 在 `[0, 127]` 且帧严格递增。 -/
def validate (channel : OutputChannel) (payload : OutputPayload) (proj : OutputProjection) :
    Except OutputConflictReason Unit :=
  match channel, payload with
  | .duration, .duration vals =>
      match proj.values with
      | .duration baseVals =>
          if vals.length == baseVals.length &&
             allNonNeg vals &&
             decide (0 < sumInt vals) &&
             decide (sumInt vals = (sumNat baseVals : Int)) then
            .ok ()
          else
            .error .invalidDurationBudget
      | .pitch _ => .error .invalidOutputValues
  | .pitch, .pitch pts =>
      if 1 ≤ pts.length && pts.length ≤ 256 then
        let frames := proj.endFrame - proj.startFrame
        if pts.all (validPitchPoint frames) && strictlyIncreasingFrames pts then
          .ok ()
        else
          .error .invalidOutputPitchPoints
      else
        .error .invalidOutputValues
  | _, _ => .error .invalidOutputValues

-- ============================================================
-- 4. `apply_values` 与精确线性插值
-- ============================================================

def replaceByIndex {α : Type} (repls : List (Nat × α)) (idx : Nat) : List α → List α
  | [] => []
  | v :: rest => (lookupAssoc repls idx).getD v :: replaceByIndex repls (idx + 1) rest

/-- 按逐段时长从 `cursor` 累计重排音素段 `[startFrame, endFrame)` 边界。 -/
def rebuildSegments (cursor : Nat) : List OutputSegment → List Nat → List OutputSegment
  | seg :: segs, dur :: durs =>
      { seg with startFrame := cursor, endFrame := cursor + dur } ::
        rebuildSegments (cursor + dur) segs durs
  | _, _ => []

/-- 精确有理数分段线性插值（对照 `Neume.Output.interpolate/2`）。 -/
def interpolate : List (Int × Coord) → Int → Coord
  | [], _ => 0
  | [(_, midi)], _ => midi
  | (a, x) :: (b, y) :: tail, frame =>
      if frame ≤ b then
        if b = a then x
        else x + (y - x) * ((frame - a : Int) : Coord) / ((b - a : Int) : Coord)
      else
        interpolate ((b, y) :: tail) frame

def intRangeAux (cur : Int) : Nat → List Int
  | 0 => []
  | n + 1 => cur :: intRangeAux (cur + 1) n

def intRangeInclusive (first last : Int) : List Int :=
  if first ≤ last then
    intRangeAux first ((last - first).toNat + 1)
  else
    []

def pitchReplacements (startFrame : Nat) (points : List (Int × Coord)) : List (Nat × Coord) :=
  match points with
  | [] => []
  | (first, v) :: tail =>
      let last := (((first, v) :: tail).getLast (List.cons_ne_nil _ _)).1
      (intRangeInclusive first last).map fun frame =>
        (startFrame + frame.toNat, interpolate ((first, v) :: tail) frame)

/-- 将已校验通过的输出 pin 负载写回 packet。 -/
def applyValues (packet : OutputPacket) (proj : OutputProjection) (payload : OutputPayload) :
    OutputPacket :=
  match packet.channel, packet.values, payload with
  | .duration, .duration durs, .duration vals =>
      let repls := proj.indices.zip (vals.map Int.toNat)
      let nextDurs := replaceByIndex repls 0 durs
      let nextSegs := rebuildSegments 0 packet.segments nextDurs
      { packet with values := .duration nextDurs, segments := nextSegs }
  | .pitch, .pitch frames, .pitch pts =>
      let repls := pitchReplacements proj.startFrame pts
      let nextFrames := replaceByIndex repls 0 frames
      { packet with values := .pitch nextFrames }
  | _, _, _ => packet

-- ============================================================
-- 5. `Neume.Output.merge/2`：同阶段快照隔离与上游一票否决
-- ============================================================

def conflictEntry (channel : OutputChannel) (patchId : Option String) (noteId : ElemId)
    (reason : OutputConflictReason) : OutputEntry :=
  { kind := .conflict
    channel := channel
    patchId := patchId
    noteId := some noteId
    reason := reason }

def mergeLoop (digest : OutputBase → String) (upstreamClean : Bool)
    (projs : ProjectionTable) (acc : OutputPacket) :
    List (ElemId × OutputPin) → OutputPacket
  | [] => acc
  | (noteId, pin) :: rest =>
      let next :=
        if !upstreamClean then
          { acc with
            entries :=
              acc.entries ++ [conflictEntry acc.channel pin.patchId noteId .upstreamOutputConflict] }
        else
          match lookupAssoc projs noteId with
          | none =>
              { acc with
                entries :=
                  acc.entries ++
                    [conflictEntry acc.channel pin.patchId noteId (.outputRegionUnavailable noteId)] }
          | some (.error reason) =>
              { acc with
                entries := acc.entries ++ [conflictEntry acc.channel pin.patchId noteId reason] }
          | some (.ok proj) =>
              if digest proj.base != pin.baseDigest then
                { acc with
                  entries :=
                    acc.entries ++ [conflictEntry acc.channel pin.patchId noteId .baseChanged] }
              else
                match validate acc.channel pin.payload proj with
                | .ok () => applyValues acc proj pin.payload
                | .error reason =>
                    { acc with
                      entries :=
                        acc.entries ++ [conflictEntry acc.channel pin.patchId noteId reason] }
      mergeLoop digest upstreamClean projs next rest

/-- 严格对照 `Neume.Output.merge/2`：
1. 若 `packet.available = false`，不伪造投影（记录空表 `[]`）；
2. 所有同阶段 pin 共享进入 `merge` 时的原始 producer 投影快照；
3. 上游检查看进入本阶段前的 `packet.entries.isEmpty`，同阶段单音符冲突不误伤同阶段其他音符。 -/
def merge (digest : OutputBase → String) (packet : OutputPacket)
    (pins : List (ElemId × OutputPin)) : OutputPacket :=
  let projs := if packet.available then projectAll packet else []
  let seeded :=
    { packet with projections := putAssoc packet.projections packet.channel projs }
  mergeLoop digest packet.entries.isEmpty projs seeded pins

-- ============================================================
-- 6. `Neume.OutputPipeline.run`：Duration → Pitch → Result 级联
-- ============================================================

/-- 抽象的阶段模型生产者（不涉及 worker / ONNX / Oi 进程）。 -/
structure OutputProducer where
  runDuration : Except String OutputPacket
  runPitch : OutputPacket → Except String OutputPacket

/-- 严格对照 `Neume.OutputPipeline`：
1. 先执行 `runDuration` 并立刻合并 `durationPins`；
2. 将合并后的 duration packet 传入 `runPitch`；
3. 若 `runPitch` 失败，不抹掉已取得的 `duration` 投影，置 `channel := .pitch`、`values := .pitch []`、
   `available := false` 并追加 `kind := .model` 条目，再执行 pitch 阶段 `merge`（投影表为空）。 -/
def runPipeline (digest : OutputBase → String) (producer : OutputProducer)
    (durationPins pitchPins : List (ElemId × OutputPin)) : Except String OutputPacket :=
  match producer.runDuration with
  | .error reason => .error reason
  | .ok durPacket =>
      let afterDur := merge digest durPacket durationPins
      let pitchPacket :=
        match producer.runPitch afterDur with
        | .ok p =>
            -- 保留上游已记录的 duration 投影与条目，同时推进到 pitch 阶段。
            { p with
              channel := .pitch
              projections := afterDur.projections }
        | .error reason =>
            let entry : OutputEntry :=
              { kind := .model
                channel := .pitch
                patchId := none
                noteId := none
                reason := .modelFailed reason }
            { afterDur with
              channel := .pitch
              values := .pitch []
              entries := afterDur.entries ++ [entry]
              available := false }
      .ok (merge digest pitchPacket pitchPins)

-- ============================================================
-- 7. `Neume.Output.split` / `pins?`：与 legacy/v2 轨道分流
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
  | legacyPinRequiresExplicitRemoval
  | outputPinNotFound (patchId : String)
  | invalidPayload (reason : OutputConflictReason)
  deriving Repr, DecidableEq

/-- 轨道在册 patch 的输出编辑器视图（覆盖 legacy/v2/modelOutputV1 三代）。 -/
structure SlotPatch where
  id : String
  noteId : ElemId
  channel : OutputChannel
  schema : PayloadSchema
  baseDigest : String
  payload : Option OutputPayload
  deriving Repr, DecidableEq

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
2. 同槽所有在册 patch 必须全为 `modelOutputV1`，否则返回 `:legacy_pin_requires_explicit_removal`；
3. 丢弃同槽旧输出 pin 并挂上以新底料签名的新输出 pin。 -/
def putProjection (digest : OutputBase → String) (patches : List SlotPatch)
    (newPatchId : String) (noteId : ElemId) (channel : OutputChannel)
    (payload : OutputPayload) (proj : OutputProjection) :
    Except OutputEditorError (List SlotPatch) :=
  match validate channel payload proj with
  | .error reason => .error (.invalidPayload reason)
  | .ok () =>
      let existing := patches.filter (sameSlot noteId channel)
      if existing.all (fun p => isOutputSchema p.schema) then
        let kept := patches.filter (fun p => !sameSlot noteId channel p)
        let fresh : SlotPatch :=
          { id := newPatchId
            noteId := noteId
            channel := channel
            schema := .modelOutputV1
            baseDigest := digest proj.base
            payload := some payload }
        .ok (kept ++ [fresh])
      else
        .error .legacyPinRequiresExplicitRemoval

/-- 严格对照 `OutputEditor.put/5`：先查未阻断区域，再校验 `expectedDigest` 防陈旧上下文，最后落库。 -/
def outputPut (digest : OutputBase → String) (extracted : ExtractedOutput)
    (patches : List SlotPatch) (newPatchId : String) (noteId : ElemId)
    (channel : OutputChannel) (payload : OutputPayload) (expectedDigest : String) :
    Except OutputEditorError (List SlotPatch) :=
  match fetchRegion extracted noteId channel with
  | .error err => .error err
  | .ok proj =>
      if expectedDigest == digest proj.base then
        putProjection digest patches newPatchId noteId channel payload proj
      else
        .error .outputContextChanged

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
              match putProjection digest patches newPatchId patch.noteId patch.channel payload proj with
              | .ok nextPatches => .ok (nextPatches, .repatched)
              | .error reason => .ok (patches, .degraded reason)
      | _, _ => .error (.outputPinNotFound patchId)

end Output

end NeumeCore

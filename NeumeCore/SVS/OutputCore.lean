import NeumeCore.Generic.PinBinding
import NeumeCore.Generic.Intervention
import NeumeCore.Generic.Anchor
import NeumeCore.Temporal.Warp
import NeumeCore.SVS.Pin

/-!
# 输出数据与投影

D5：模型输出干预（`model_output_v1`）、`OutputPipeline`（Duration → Pitch → Result
有向级联）与 `OutputEditor`（提取、显式写入、重挂与 普通 双向隔离墙）的纯语义模型。

本层对应上游实现中的三个模块：输出投影（局部截取与精确插值）、输出管线（有向级联）、
输出编辑器（提取 / 显式写入 / 重挂与 普通 隔离墙）。逐模块对照见 `docs/PROVENANCE.md`。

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
  | anchorResolutionFailed (reason : Generic.Anchor.Error)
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

def outputAnchorVersion : Nat := 1

/-- 参与 `merge` 的输出型 pin 记录。 -/
structure OutputPin where
  patchId : Option String
  channel : OutputChannel
  baseDigest : String
  payload : OutputPayload
  feature : Option (OutputBase × Coord) := none
  anchorVersion : Nat := outputAnchorVersion
  deriving Repr, DecidableEq

structure RenderContext where
  frameWarp : ElemId → OutputPin → Warp := fun _ _ => .identity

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

private def coversTranslation (start stop delta : Coord) (warp : Warp) : Bool := Id.run do
  match warp with
  | .identity => return delta == 0
  | .pieces pieces =>
    let mut cursor := start
    for piece in pieces do
      if piece.oldStop < start || stop < piece.oldStart then continue
      if piece.oldStart ≥ piece.oldStop || piece.oldStart > cursor ||
          (cursor != start && piece.oldStart != cursor) ||
          piece.newStart != piece.oldStart + delta || piece.newStop != piece.oldStop + delta then
        return false
      cursor := piece.oldStop
    return decide (stop ≤ cursor)

def acceptsFrames (reference observed : OutputBase) (tolerance : Coord)
    (warp : Warp := .identity) : Bool :=
  match reference.values, observed.values with
  | .pitch before, .pitch after =>
    reference.channel == .pitch && decide (0 ≤ tolerance) &&
      { reference with values := observed.values, startFrame := observed.startFrame, endFrame := observed.endFrame } == observed &&
      !before.isEmpty && before.length == after.length &&
      reference.endFrame - reference.startFrame == Int.ofNat before.length &&
      observed.endFrame - observed.startFrame == Int.ofNat after.length &&
      coversTranslation reference.startFrame reference.endFrame
        (observed.startFrame - reference.startFrame : Int) warp &&
      (before.zip after).all fun (left, right) =>
        decide (left ≤ right + tolerance ∧ right ≤ left + tolerance)
  | _, _ => false

def inspectOutput (channel : OutputChannel)
    (expected observed : String) (accepts : String → String → Bool := Generic.PinBinding.exactSupport) :
    Generic.PinBinding.Evidence OutputChannel String OutputConflictReason :=
  Generic.PinBinding.inspectAligned channel channel expected observed accepts
    (fun _ => .ok ())

def admitOutput (evidence : Generic.PinBinding.Evidence OutputChannel String OutputConflictReason)
    (payload : OutputPayload) (proj : OutputProjection) :
    Except OutputConflictReason Unit :=
  match Generic.Intervention.realize evidence payload (fun _ current intent => validate current intent proj) with
  | .ok result => .ok result
  | .error (.rejected _ reason) => .error reason
  | .error _ => .error .baseChanged

def checkOutput (channel : OutputChannel) (payload : OutputPayload) (proj : OutputProjection)
    (expected observed : String) (accepts : String → String → Bool := Generic.PinBinding.exactSupport) :
    Except OutputConflictReason Unit :=
  admitOutput (inspectOutput channel expected observed accepts) payload proj

def outputAnchorKey : String := "svs.modelOutputBaseV1"

structure OutputAnchorCapture where
  expected : String
  feature : Option (OutputBase × Coord) := none
  deriving Repr, DecidableEq

structure OutputAnchorContext where
  packetChannel : OutputChannel
  pinChannel : OutputChannel
  projection : OutputProjection
  warp : Warp

abbrev OutputAnchorEvidence :=
  Generic.PinBinding.Evidence OutputChannel String OutputConflictReason

def validateOutputCapture (capture : OutputAnchorCapture) : Except String Unit := do
  if let some (reference, tolerance) := capture.feature then
    if tolerance < 0 then throw "negative tolerance"
    if reference.channel != .pitch then throw "unsupported feature channel"
    let .pitch values := reference.values | throw "invalid feature values"
    if values.isEmpty || reference.endFrame - reference.startFrame != Int.ofNat values.length then
      throw "invalid feature extent"

def modelOutputInterpreter (digest : OutputBase → String) :
    Generic.Anchor.Interpreter OutputAnchorCapture OutputAnchorContext OutputAnchorEvidence where
  key := outputAnchorKey
  version := outputAnchorVersion
  validate := validateOutputCapture
  evaluate := fun capture context =>
    let accepts := match capture.feature with
      | none => Generic.PinBinding.exactSupport
      | some (reference, tolerance) => fun expected _ =>
          context.pinChannel == context.packetChannel &&
          context.packetChannel == .pitch &&
          digest reference == expected &&
          acceptsFrames reference context.projection.base tolerance context.warp
    inspectOutput context.packetChannel capture.expected (digest context.projection.base) accepts

def outputAnchorRegistry (digest : OutputBase → String) :
    List (Generic.Anchor.Interpreter OutputAnchorCapture OutputAnchorContext OutputAnchorEvidence) :=
  [modelOutputInterpreter digest]

/-- 模型输出底料的版本化锚求值；解析失败与特征变化保持可区分。 -/
def evaluateOutputAnchor (digest : OutputBase → String) (channel : OutputChannel)
    (pin : OutputPin) (proj : OutputProjection) (warp : Warp := .identity) :
    Except Generic.Anchor.Error OutputAnchorEvidence := do
  let saved : Generic.Anchor.Description OutputAnchorCapture :=
    { interpreter := outputAnchorKey
      version := pin.anchorVersion
      capture := { expected := pin.baseDigest, feature := pin.feature } }
  let closure ← Generic.Anchor.bind (outputAnchorRegistry digest) saved
  return closure.run
    { packetChannel := channel
      pinChannel := pin.channel
      projection := proj
      warp := warp }

def checkPinOutput (digest : OutputBase → String) (channel : OutputChannel)
    (pin : OutputPin) (proj : OutputProjection) (warp : Warp := .identity) :
    Except OutputConflictReason Unit :=
  match evaluateOutputAnchor digest channel pin proj warp with
  | .error reason => .error (.anchorResolutionFailed reason)
  | .ok evidence => admitOutput evidence pin.payload proj

def mergeLoop (context : RenderContext) (digest : OutputBase → String) (upstreamClean : Bool)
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
              match checkPinOutput digest acc.channel pin proj (context.frameWarp noteId pin) with
              | .ok () => applyValues acc proj pin.payload
              | .error reason =>
                  { acc with entries := acc.entries ++ [conflictEntry acc.channel pin.patchId noteId reason] }
      mergeLoop context digest upstreamClean projs next rest

/-- 严格对照 `Neume.Output.merge/2`：
1. 若 `packet.available = false`，不伪造投影（记录空表 `[]`）；
2. 所有同阶段 pin 共享进入 `merge` 时的原始 producer 投影快照；
3. 上游检查看进入本阶段前的 `packet.entries.isEmpty`，同阶段单音符冲突不误伤同阶段其他音符。 -/
def merge (digest : OutputBase → String) (packet : OutputPacket)
    (pins : List (ElemId × OutputPin)) (context : RenderContext := {}) : OutputPacket :=
  let projs := if packet.available then projectAll packet else []
  let seeded :=
    { packet with projections := putAssoc packet.projections packet.channel projs }
  mergeLoop context digest packet.entries.isEmpty projs seeded pins

end Output

end NeumeCore

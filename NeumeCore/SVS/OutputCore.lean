import NeumeCore.Generic.PinBinding
import NeumeCore.Generic.Intervention
import NeumeCore.Generic.Anchor
import NeumeCore.Temporal.Warp
import NeumeCore.SVS.Pin

/-!
# 输出数据与投影

D5：模型输出干预（`model_output_v1`）、可注册输出阶段合并与 `OutputEditor` 的纯语义模型。

`OutputChannel` 是字符串标签；投影、校验、写回、特征容差和上游阻断均通过 `OutputStageSpec`
注册表回调分派，不再按闭合枚举匹配通道。内置 duration / pitch 只是两个默认 `OutputStageSpec`
实例，可通过 `stages` 参数替换或追加其他阶段。所有连续数值保持精确 `Coord`。
-/

set_option autoImplicit false

namespace NeumeCore

namespace Output

/-- 模型阶段通道标签；实例用字符串注册新阶段。 -/
abbrev OutputChannel := String

namespace OutputChannel
def duration : OutputChannel := "duration"
def pitch : OutputChannel := "pitch"
end OutputChannel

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

/-- 默认 SVS 模型的值序列 codec：duration 为逐段帧长，pitch 为逐帧 MIDI。 -/
inductive PacketValues where
  | duration (frames : List Nat)
  | pitch (frames : List Coord)
  deriving Repr, DecidableEq

/-- `model_output_base_v1`：局部输出底料；值类型由 `Values` 参数开放给自定义阶段实例。 -/
structure OutputBase (Values : Type := PacketValues) where
  channel : OutputChannel
  startFrame : Int
  endFrame : Int
  frameRate : Coord
  segments : List SegmentShape
  values : Values
  deriving Repr, DecidableEq

/-- 单个音符在一个输出阶段上的局部投影。 -/
structure OutputProjection (Values : Type := PacketValues) where
  base : OutputBase Values
  values : Values
  segments : List SegmentShape
  startFrame : Nat
  endFrame : Nat
  indices : List Nat
  frameRate : Coord
  deriving Repr, DecidableEq

/-- 默认 SVS 模型的输出 pin 写入载荷 codec。 -/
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
  | unknownChannel (channel : OutputChannel)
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
structure OutputPin (Values : Type := PacketValues) (Payload : Type := OutputPayload) where
  patchId : Option String
  channel : OutputChannel
  baseDigest : String
  payload : Payload
  feature : Option (OutputBase Values × Coord) := none
  anchorVersion : Nat := outputAnchorVersion
  deriving Repr, DecidableEq

structure RenderContext (Values : Type := PacketValues) (Payload : Type := OutputPayload) where
  frameWarp : ElemId → OutputPin Values Payload → Warp := fun _ _ => .identity

abbrev ProjectionTable (Values : Type := PacketValues) :=
  List (ElemId × Except OutputConflictReason (OutputProjection Values))

instance {Values : Type} [DecidableEq Values] :
    DecidableEq (Except OutputConflictReason (OutputProjection Values))
  | .ok left, .ok right =>
      if heq : left = right then
        isTrue (by cases heq; rfl)
      else
        isFalse (by intro h; cases h; exact heq rfl)
  | .error left, .error right =>
      if heq : left = right then
        isTrue (by cases heq; rfl)
      else
        isFalse (by intro h; cases h; exact heq rfl)
  | .ok _, .error _ => isFalse (by intro h; cases h)
  | .error _, .ok _ => isFalse (by intro h; cases h)

/-- 阶段通道实例规约：所有领域行为均由此记录提供，合并与检查引擎不判断具体阶段名。 -/
structure OutputStageSpec (Values : Type) (Payload : Type) where
  channel : OutputChannel
  projectValues : Values → Nat → Nat → List Nat → Values
  validate : Payload → OutputProjection Values → Except OutputConflictReason Unit
  applyValues :
    List OutputSegment → Values → OutputProjection Values → Payload → Values × List OutputSegment
  featureAccepts :
    Option (OutputBase Values → OutputBase Values → Coord → Warp → Bool) := none
  validateFeature : Option (OutputBase Values → Coord → Bool) := none
  upstreamBlockers : List OutputChannel := []
  pinChannel : Option String := none

/-- 在模型阶段间流动的纯数据包。 -/
structure OutputPacket (Values : Type := PacketValues) where
  channel : OutputChannel
  values : Values
  segments : List OutputSegment
  entries : List OutputEntry
  projections : List (OutputChannel × ProjectionTable Values)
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

variable {Values Payload : Type}

def lookupStageSpec (stages : List (OutputStageSpec Values Payload)) (channel : OutputChannel) :
    Option (OutputStageSpec Values Payload) :=
  stages.find? (fun s => s.channel == channel)

-- ============================================================
-- 内置 duration / pitch 阶段实例回调（仅作为默认 spec 的字段）
-- ============================================================

def projectDurationValues (vals : PacketValues) (_first _last : Nat) (indices : List Nat) :
    PacketValues :=
  match vals with
  | .duration frames => .duration (durationValuesAt frames indices)
  | .pitch _ => .duration []

def projectPitchValues (vals : PacketValues) (first last : Nat) (_indices : List Nat) :
    PacketValues :=
  match vals with
  | .pitch frames => .pitch (pitchSlice frames first last)
  | .duration _ => .pitch []

def validateDurationPayload (payload : OutputPayload) (proj : OutputProjection) :
    Except OutputConflictReason Unit :=
  match payload, proj.values with
  | .duration vals, .duration baseVals =>
      if vals.length == baseVals.length &&
         allNonNeg vals &&
         decide (0 < sumInt vals) &&
         decide (sumInt vals = (sumNat baseVals : Int)) then
        .ok ()
      else
        .error .invalidDurationBudget
  | _, _ => .error .invalidOutputValues

def strictlyIncreasingFrames : List (Int × Coord) → Bool
  | [] => true
  | [_] => true
  | (a, _) :: (b, y) :: rest => decide (a < b) && strictlyIncreasingFrames ((b, y) :: rest)

def validPitchPoint (frames : Nat) (pt : Int × Coord) : Bool :=
  decide (0 ≤ pt.1) &&
    decide (pt.1 < (frames : Int)) &&
    decide ((0 : Coord) ≤ pt.2) &&
    decide (pt.2 ≤ (127 : Coord))

def validatePitchPayload (payload : OutputPayload) (proj : OutputProjection) :
    Except OutputConflictReason Unit :=
  match payload with
  | .pitch pts =>
      if 1 ≤ pts.length && pts.length ≤ 256 then
        let frames := proj.endFrame - proj.startFrame
        if pts.all (validPitchPoint frames) && strictlyIncreasingFrames pts then
          .ok ()
        else
          .error .invalidOutputPitchPoints
      else
        .error .invalidOutputValues
  | .duration _ => .error .invalidOutputValues

def replaceByIndex {α : Type} (repls : List (Nat × α)) (idx : Nat) : List α → List α
  | [] => []
  | v :: rest => (lookupAssoc repls idx).getD v :: replaceByIndex repls (idx + 1) rest

def rebuildSegments (cursor : Nat) : List OutputSegment → List Nat → List OutputSegment
  | seg :: segs, dur :: durs =>
      { seg with startFrame := cursor, endFrame := cursor + dur } ::
        rebuildSegments (cursor + dur) segs durs
  | _, _ => []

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

def applyDurationValues (segs : List OutputSegment) (vals : PacketValues)
    (proj : OutputProjection) (payload : OutputPayload) : PacketValues × List OutputSegment :=
  match vals, payload with
  | .duration durs, .duration newDurs =>
      let repls := proj.indices.zip (newDurs.map Int.toNat)
      let nextDurs := replaceByIndex repls 0 durs
      (.duration nextDurs, rebuildSegments 0 segs nextDurs)
  | _, _ => (vals, segs)

def applyPitchValues (segs : List OutputSegment) (vals : PacketValues)
    (proj : OutputProjection) (payload : OutputPayload) : PacketValues × List OutputSegment :=
  match vals, payload with
  | .pitch frames, .pitch pts =>
      let repls := pitchReplacements proj.startFrame pts
      (.pitch (replaceByIndex repls 0 frames), segs)
  | _, _ => (vals, segs)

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

/-- pitch 实例的逐帧容差与等距帧窗平移判定。 -/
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

def validatePitchFeature (reference : OutputBase) (tolerance : Coord) : Bool :=
  decide (0 ≤ tolerance) &&
    match reference.values with
    | .pitch values =>
        !values.isEmpty && reference.endFrame - reference.startFrame == Int.ofNat values.length
    | .duration _ => false

def durationStageSpec : OutputStageSpec PacketValues OutputPayload where
  channel := .duration
  projectValues := projectDurationValues
  validate := validateDurationPayload
  applyValues := applyDurationValues
  upstreamBlockers := []
  pinChannel := some OutputChannel.duration

def pitchStageSpec : OutputStageSpec PacketValues OutputPayload where
  channel := .pitch
  projectValues := projectPitchValues
  validate := validatePitchPayload
  applyValues := applyPitchValues
  featureAccepts := some (fun ref obs tol warp => acceptsFrames ref obs tol warp)
  validateFeature := some validatePitchFeature
  upstreamBlockers := [.duration]
  pinChannel := some OutputChannel.pitch

/-- 默认阶段注册表：只是列表字面值，不含引擎特判。 -/
def defaultOutputStages : List (OutputStageSpec PacketValues OutputPayload) :=
  [durationStageSpec, pitchStageSpec]

-- ============================================================
-- 2. 注册表驱动的局部底料投影
-- ============================================================

def projectValuesWith (stages : List (OutputStageSpec Values Payload)) (packet : OutputPacket Values)
    (first last : Nat) (indices : List Nat) : Except OutputConflictReason Values :=
  match lookupStageSpec stages packet.channel with
  | some spec => .ok (spec.projectValues packet.values first last indices)
  | none => .error (.unknownChannel packet.channel)

def projectValues (packet : OutputPacket) (first last : Nat) (indices : List Nat) : PacketValues :=
  match projectValuesWith defaultOutputStages packet first last indices with
  | .ok vals => vals
  | .error _ => .pitch []

def projectWith (stages : List (OutputStageSpec Values Payload)) (packet : OutputPacket Values)
    (noteId : ElemId) : Except OutputConflictReason (OutputProjection Values) :=
  match packet.segments.filter (fun seg => seg.noteId == some noteId) with
  | [] => .error (.outputRegionUnavailable noteId)
  | seg :: rest => do
      let first := minStartAux seg.startFrame rest
      let last := maxEndAux seg.endFrame rest
      let indices := matchingIndicesAux noteId 0 packet.segments
      let vals ← projectValuesWith stages packet first last indices
      let shape :=
        (seg :: rest).map fun s =>
          { language := s.language
            phoneme := s.symbol
            startOffset := s.startFrame - first
            endOffset := s.endFrame - first }
      let base : OutputBase Values :=
        { channel := packet.channel
          startFrame := (first : Int) + packet.frameOffset
          endFrame := (last : Int) + packet.frameOffset
          frameRate := packet.frameRate
          segments := shape
          values := vals }
      pure
        { base := base
          values := vals
          segments := shape
          startFrame := first
          endFrame := last
          indices := indices
          frameRate := packet.frameRate }

def project (packet : OutputPacket) (noteId : ElemId)
    (stages : List (OutputStageSpec PacketValues OutputPayload) := defaultOutputStages) :
    Except OutputConflictReason OutputProjection :=
  projectWith stages packet noteId

def projectAllWith (stages : List (OutputStageSpec Values Payload)) (packet : OutputPacket Values) :
    ProjectionTable Values :=
  (collectNoteIds packet.segments).map (fun id => (id, projectWith stages packet id))

def projectAll (packet : OutputPacket)
    (stages : List (OutputStageSpec PacketValues OutputPayload) := defaultOutputStages) :
    ProjectionTable :=
  projectAllWith stages packet

-- ============================================================
-- 3. 注册表驱动的校验与写回
-- ============================================================

def validateWith (stages : List (OutputStageSpec Values Payload)) (channel : OutputChannel)
    (payload : Payload) (proj : OutputProjection Values) : Except OutputConflictReason Unit :=
  match lookupStageSpec stages channel with
  | some spec => spec.validate payload proj
  | none => .error (.unknownChannel channel)

def validate (channel : OutputChannel) (payload : OutputPayload) (proj : OutputProjection)
    (stages : List (OutputStageSpec PacketValues OutputPayload) := defaultOutputStages) :
    Except OutputConflictReason Unit :=
  validateWith stages channel payload proj

def applyValuesWith (stages : List (OutputStageSpec Values Payload)) (packet : OutputPacket Values)
    (proj : OutputProjection Values) (payload : Payload) : OutputPacket Values :=
  match lookupStageSpec stages packet.channel with
  | some spec =>
      let (vals, segs) := spec.applyValues packet.segments packet.values proj payload
      { packet with values := vals, segments := segs }
  | none => packet

def applyValues (packet : OutputPacket) (proj : OutputProjection) (payload : OutputPayload)
    (stages : List (OutputStageSpec PacketValues OutputPayload) := defaultOutputStages) :
    OutputPacket :=
  applyValuesWith stages packet proj payload

def supportsFeature (channel : OutputChannel) (base : OutputBase) (tolerance : Coord)
    (stages : List (OutputStageSpec PacketValues OutputPayload) := defaultOutputStages) : Bool :=
  match lookupStageSpec stages channel with
  | some spec =>
      match spec.validateFeature, spec.featureAccepts with
      | some valid, some accepts => valid base tolerance && accepts base base tolerance .identity
      | _, _ => false
  | none => false

-- ============================================================
-- 4. `merge`：同阶段快照隔离与上游一票否决
-- ============================================================

def conflictEntry (channel : OutputChannel) (patchId : Option String) (noteId : ElemId)
    (reason : OutputConflictReason) : OutputEntry :=
  { kind := .conflict
    channel := channel
    patchId := patchId
    noteId := some noteId
    reason := reason }

def inspectOutput (channel : OutputChannel)
    (expected observed : String) (accepts : String → String → Bool := Generic.PinBinding.exactSupport) :
    Generic.PinBinding.Evidence OutputChannel String OutputConflictReason :=
  Generic.PinBinding.inspectAligned channel channel expected observed accepts
    (fun _ => .ok ())

def admitOutputWith (stages : List (OutputStageSpec Values Payload))
    (evidence : Generic.PinBinding.Evidence OutputChannel String OutputConflictReason)
    (payload : Payload) (proj : OutputProjection Values) :
    Except OutputConflictReason Unit :=
  match Generic.Intervention.realize evidence payload
      (fun _ current intent => validateWith stages current intent proj) with
  | .ok result => .ok result
  | .error (.rejected _ reason) => .error reason
  | .error _ => .error .baseChanged

def admitOutput (evidence : Generic.PinBinding.Evidence OutputChannel String OutputConflictReason)
    (payload : OutputPayload) (proj : OutputProjection) : Except OutputConflictReason Unit :=
  admitOutputWith defaultOutputStages evidence payload proj

def checkOutputWith (stages : List (OutputStageSpec Values Payload)) (channel : OutputChannel)
    (payload : Payload) (proj : OutputProjection Values)
    (expected observed : String) (accepts : String → String → Bool := Generic.PinBinding.exactSupport) :
    Except OutputConflictReason Unit :=
  admitOutputWith stages (inspectOutput channel expected observed accepts) payload proj

def checkOutput (channel : OutputChannel) (payload : OutputPayload) (proj : OutputProjection)
    (expected observed : String) (accepts : String → String → Bool := Generic.PinBinding.exactSupport) :
    Except OutputConflictReason Unit :=
  checkOutputWith defaultOutputStages channel payload proj expected observed accepts

def outputAnchorKey : String := "svs.modelOutputBaseV1"

structure OutputAnchorCapture (Values : Type := PacketValues) where
  expected : String
  feature : Option (OutputBase Values × Coord) := none
  deriving Repr, DecidableEq

structure OutputAnchorContext (Values : Type := PacketValues) where
  packetChannel : OutputChannel
  pinChannel : OutputChannel
  projection : OutputProjection Values
  warp : Warp

abbrev OutputAnchorEvidence :=
  Generic.PinBinding.Evidence OutputChannel String OutputConflictReason

def validateOutputCaptureWith (stages : List (OutputStageSpec Values Payload))
    (capture : OutputAnchorCapture Values) : Except String Unit := do
  if let some (reference, tolerance) := capture.feature then
    if tolerance < 0 then throw "negative tolerance"
    let some spec := lookupStageSpec stages reference.channel
      | throw "unsupported feature channel"
    if spec.featureAccepts.isNone then throw "unsupported feature channel"
    let some valid := spec.validateFeature | throw "unsupported feature channel"
    if !valid reference tolerance then throw "invalid feature extent"

def validateOutputCapture (capture : OutputAnchorCapture)
    (stages : List (OutputStageSpec PacketValues OutputPayload) := defaultOutputStages) :
    Except String Unit :=
  validateOutputCaptureWith stages capture

def modelOutputInterpreterWith (digest : OutputBase Values → String)
    (stages : List (OutputStageSpec Values Payload)) :
    Generic.Anchor.Interpreter (OutputAnchorCapture Values) (OutputAnchorContext Values)
      OutputAnchorEvidence where
  key := outputAnchorKey
  version := outputAnchorVersion
  validate := fun capture => validateOutputCaptureWith stages capture
  evaluate := fun capture context =>
    let accepts := match capture.feature with
      | none => Generic.PinBinding.exactSupport
      | some (reference, tolerance) => fun expected _ =>
          context.pinChannel == context.packetChannel &&
          digest reference == expected &&
          match lookupStageSpec stages context.packetChannel with
          | some spec =>
              match spec.featureAccepts with
              | some featureAccepts =>
                  featureAccepts reference context.projection.base tolerance context.warp
              | none => false
          | none => false
    inspectOutput context.packetChannel capture.expected (digest context.projection.base) accepts

def modelOutputInterpreter (digest : OutputBase → String)
    (stages : List (OutputStageSpec PacketValues OutputPayload) := defaultOutputStages) :
    Generic.Anchor.Interpreter OutputAnchorCapture OutputAnchorContext OutputAnchorEvidence :=
  modelOutputInterpreterWith digest stages

def outputAnchorRegistryWith (digest : OutputBase Values → String)
    (stages : List (OutputStageSpec Values Payload)) :
    List (Generic.Anchor.Interpreter (OutputAnchorCapture Values) (OutputAnchorContext Values)
      OutputAnchorEvidence) :=
  [modelOutputInterpreterWith digest stages]

def outputAnchorRegistry (digest : OutputBase → String)
    (stages : List (OutputStageSpec PacketValues OutputPayload) := defaultOutputStages) :
    List (Generic.Anchor.Interpreter OutputAnchorCapture OutputAnchorContext OutputAnchorEvidence) :=
  outputAnchorRegistryWith digest stages

/-- 模型输出底料的版本化锚求值；解析失败与特征变化保持可区分。 -/
def evaluateOutputAnchorWith (digest : OutputBase Values → String) (channel : OutputChannel)
    (pin : OutputPin Values Payload) (proj : OutputProjection Values) (warp : Warp)
    (stages : List (OutputStageSpec Values Payload)) :
    Except Generic.Anchor.Error OutputAnchorEvidence := do
  let saved : Generic.Anchor.Description (OutputAnchorCapture Values) :=
    { interpreter := outputAnchorKey
      version := pin.anchorVersion
      capture := { expected := pin.baseDigest, feature := pin.feature } }
  let closure ← Generic.Anchor.bind (outputAnchorRegistryWith digest stages) saved
  return closure.run
    { packetChannel := channel
      pinChannel := pin.channel
      projection := proj
      warp := warp }

def evaluateOutputAnchor (digest : OutputBase → String) (channel : OutputChannel)
    (pin : OutputPin) (proj : OutputProjection) (warp : Warp := .identity)
    (stages : List (OutputStageSpec PacketValues OutputPayload) := defaultOutputStages) :
    Except Generic.Anchor.Error OutputAnchorEvidence :=
  evaluateOutputAnchorWith digest channel pin proj warp stages

def checkPinOutputWith (stages : List (OutputStageSpec Values Payload))
    (digest : OutputBase Values → String) (channel : OutputChannel)
    (pin : OutputPin Values Payload) (proj : OutputProjection Values) (warp : Warp) :
    Except OutputConflictReason Unit :=
  match evaluateOutputAnchorWith digest channel pin proj warp stages with
  | .error reason => .error (.anchorResolutionFailed reason)
  | .ok evidence => admitOutputWith stages evidence pin.payload proj

def checkPinOutput (digest : OutputBase → String) (channel : OutputChannel)
    (pin : OutputPin) (proj : OutputProjection) (warp : Warp := .identity)
    (stages : List (OutputStageSpec PacketValues OutputPayload) := defaultOutputStages) :
    Except OutputConflictReason Unit :=
  checkPinOutputWith stages digest channel pin proj warp

def mergeLoopWith (stages : List (OutputStageSpec Values Payload))
    (context : RenderContext Values Payload) (digest : OutputBase Values → String)
    (upstreamClean : Bool) (projs : ProjectionTable Values) (acc : OutputPacket Values)
    (pins : List (ElemId × OutputPin Values Payload)) : OutputPacket Values :=
  match pins with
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
              match checkPinOutputWith stages digest acc.channel pin proj
                  (context.frameWarp noteId pin) with
              | .ok () => applyValuesWith stages acc proj pin.payload
              | .error reason =>
                  { acc with entries := acc.entries ++ [conflictEntry acc.channel pin.patchId noteId reason] }
      mergeLoopWith stages context digest upstreamClean projs next rest

def mergeWith (stages : List (OutputStageSpec Values Payload))
    (digest : OutputBase Values → String) (packet : OutputPacket Values)
    (pins : List (ElemId × OutputPin Values Payload))
    (context : RenderContext Values Payload) : OutputPacket Values :=
  let projs := if packet.available then projectAllWith stages packet else []
  let seeded :=
    { packet with projections := putAssoc packet.projections packet.channel projs }
  mergeLoopWith stages context digest packet.entries.isEmpty projs seeded pins

def mergeLoop (context : RenderContext) (digest : OutputBase → String) (upstreamClean : Bool)
    (projs : ProjectionTable) (acc : OutputPacket)
    (pins : List (ElemId × OutputPin))
    (stages : List (OutputStageSpec PacketValues OutputPayload) := defaultOutputStages) :
    OutputPacket :=
  mergeLoopWith stages context digest upstreamClean projs acc pins

/-- 同阶段 pin 共享进入 merge 时的原始 producer 投影快照；上游冲突一票否决本阶段写入。 -/
def merge (digest : OutputBase → String) (packet : OutputPacket)
    (pins : List (ElemId × OutputPin)) (context : RenderContext := {})
    (stages : List (OutputStageSpec PacketValues OutputPayload) := defaultOutputStages) :
    OutputPacket :=
  mergeWith stages digest packet pins context

end Output

end NeumeCore

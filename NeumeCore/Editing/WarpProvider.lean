import NeumeCore.Temporal.Transport
import NeumeCore.Temporal.Theorems

set_option autoImplicit false

namespace NeumeCore

/-- Coconut 非 ripple 编辑轨道支持的原生坐标系标识。 -/
inductive CoordDomain where
  | tick
  | frame
  deriving Repr, DecidableEq

/-- 按版本稀疏记录的元素区间快照表；允许按从旧到新或任意顺序存放。 -/
abbrev TrackSpans (Id : Type) := List (Version × List (Id × Interval))

/-- Warp 构造期可预期失败，对应 `Coconut.Edit.WarpProvider` 的错误类型。 -/
inductive WarpConstructionError where
  | assembly (error : AssemblyError)
  | missingTempoEvents
  | invalidTempoSteps
  | invalidFrameRate
  deriving Repr, DecidableEq

/-- `WarpProvider` 面对 `Transport` 的统一错误类型。 -/
inductive WarpProviderError where
  | constructionFailed (reason : WarpConstructionError)
  | warpProviderRequired
  deriving Repr, DecidableEq

/-- 单个编辑操作在非 ripple 坐标系中产生的局部意图。 -/
inductive WarpIntent where
  | hole (old : Interval)
  | segment (old new : Interval)
  deriving Repr, DecidableEq

namespace WarpIntent

/-- 合法意图要求旧区间严格递增；若是分段映射，新区间也必须严格递增。 -/
@[reducible]
def Valid : WarpIntent → Prop
  | .hole old => old.1 < old.2
  | .segment old new => old.1 < old.2 ∧ new.1 < new.2

def oldSpan : WarpIntent → Interval
  | .hole old => old
  | .segment old _ => old

def rank : WarpIntent → Nat
  | .hole _ => 0
  | .segment _ _ => 1

end WarpIntent

namespace WarpProvider

private def lookupSpan {Id : Type} [DecidableEq Id] : List (Id × Interval) → Id → Option Interval
  | [], _ => none
  | (x, span) :: rest, id => if x = id then some span else lookupSpan rest id

/-- 取版本号不超过 `version` 的最新一份区间快照；找不到则返回空表。 -/
def spansAt {Id : Type} (trackSpans : TrackSpans Id) (version : Version) : List (Id × Interval) :=
  let rec loop (best : Option (Version × List (Id × Interval))) :
      List (Version × List (Id × Interval)) → List (Id × Interval)
    | [] =>
        match best with
        | none => []
        | some (_, spans) => spans
    | (v, spans) :: rest =>
        if v ≤ version then
          match best with
          | none => loop (some (v, spans)) rest
          | some (bestV, _) =>
              if v ≥ bestV then loop (some (v, spans)) rest else loop best rest
        else
          loop best rest
  loop none trackSpans

/--
把单个 `Op` 转成局部 Warp 意图：
- `retime` 自携新旧区间；非正长度旧区间忽略，非正长度新区间退化为空洞。
- `delete` 从批次前快照查旧区间并形成空洞；缺失则忽略。
- `insert` / `split` / `merge` / `move` 在 v1 非 ripple 模型下不产生形变。
-/
def intent {Id : Type} [DecidableEq Id] (oldSpans : List (Id × Interval)) :
    Op Id → List WarpIntent
  | .retime _ oldSpan newSpan =>
      if !(decide (oldSpan.1 < oldSpan.2)) then
        []
      else if !(decide (newSpan.1 < newSpan.2)) then
        [.hole oldSpan]
      else
        [.segment oldSpan newSpan]
  | .delete id =>
      match lookupSpan oldSpans id with
      | some span => [.hole span]
      | none => []
  | _ => []

private def listMemIntent : List WarpIntent → WarpIntent → Bool
  | [], _ => false
  | x :: xs, y => if x = y then true else listMemIntent xs y

private def dedupIntentsAcc (seen : List WarpIntent) : List WarpIntent → List WarpIntent
  | [] => seen.reverse
  | x :: xs =>
      if listMemIntent seen x then dedupIntentsAcc seen xs
      else dedupIntentsAcc (x :: seen) xs

/-- 保持首次出现顺序的去重，对应 `Enum.uniq/1`。 -/
def dedupIntents (xs : List WarpIntent) : List WarpIntent :=
  dedupIntentsAcc [] xs

/-- 收集整批操作在 `version` 下产生的去重局部意图。 -/
def batchIntents {Id : Type} [DecidableEq Id] (trackSpans : TrackSpans Id)
    (version : Version) (ops : List (Op Id)) : List WarpIntent :=
  let oldSpans := if version = 0 then [] else spansAt trackSpans (version - 1)
  dedupIntents (ops.flatMap (intent oldSpans))

/-- 计算覆盖全部快照区间、存活 Metric 锚与局部意图的闭区间边界 `[lower, upper]`。 -/
def domain {Id CoordTag : Type} (trackSpans : TrackSpans Id)
    (anchors : List (Anchor.Metric CoordTag)) (intents : List WarpIntent) : Interval :=
  let spanCoords := trackSpans.flatMap fun (_, spans) =>
    spans.flatMap fun (_, (s, e)) => [s, e]
  let anchorCoords := anchors.flatMap fun a => [a.start, a.stop]
  let intentCoords := intents.flatMap fun
    | .segment (o0, o1) (n0, n1) => [o0, o1, n0, n1]
    | .hole (o0, o1) => [o0, o1]
  let allCoords := spanCoords ++ anchorCoords ++ intentCoords
  let lower := allCoords.foldl min (0 : Coord)
  let upper := allCoords.foldl max (0 : Coord)
  (lower, upper)

private def intentLe (a b : WarpIntent) : Bool :=
  let (a0, a1) := a.oldSpan
  let (b0, b1) := b.oldSpan
  decide (a0 < b0 ∨ (a0 = b0 ∧ (a1 < b1 ∨ (a1 = b1 ∧ a.rank ≤ b.rank))))

private def insertIntent (x : WarpIntent) : List WarpIntent → List WarpIntent
  | [] => [x]
  | y :: ys => if intentLe x y then x :: y :: ys else y :: insertIntent x ys

def sortIntents (intents : List WarpIntent) : List WarpIntent :=
  intents.foldl (fun acc x => insertIntent x acc) []

private def addIntent (item : WarpIntent) : List WarpIntent → List WarpIntent
  | [] => [item]
  | prev :: rest =>
      let (o0, o1) := item.oldSpan
      let (h0, h1) := prev.oldSpan
      if o0 < h1 then
        .hole (min h0 o0, max h1 o1) :: rest
      else
        item :: prev :: rest

/-- 重叠的受影响旧定义域折叠为一个空洞；仅端点接触的区间保持独立。 -/
def mergeOverlaps (intents : List WarpIntent) : List WarpIntent :=
  ((sortIntents intents).foldl (fun acc item => addIntent item acc) []).reverse

private def gapPiece (cursor stop : Coord) : List Piece :=
  if cursor < stop then
    [{ oldStart := cursor, oldStop := stop, newStart := cursor, newStop := stop }]
  else
    []

private def tileLoop (cursor : Coord) (acc : List Piece) :
    List WarpIntent → Coord → List Piece
  | [], upper => acc ++ gapPiece cursor upper
  | .segment (o0, o1) (n0, n1) :: rest, upper =>
      let acc' := acc ++ gapPiece cursor o0 ++
        [{ oldStart := o0, oldStop := o1, newStart := n0, newStop := n1 }]
      tileLoop o1 acc' rest upper
  | .hole (o0, o1) :: rest, upper =>
      let acc' := acc ++ gapPiece cursor o0
      tileLoop o1 acc' rest upper

/-- 用恒等段填平 `[lower, upper]` 内的未受影响空隙；空洞不生成分段。 -/
def tile (affected : List WarpIntent) (lower upper : Coord) : List Piece :=
  tileLoop lower [] affected upper

private def enforceLoop (wm : Option Coord) (acc : List Piece) : List Piece → List Piece
  | [] => acc
  | p :: rest =>
      match wm with
      | none =>
          enforceLoop (some p.newStop) (acc ++ [p]) rest
      | some w =>
          if w ≤ p.newStart then
            enforceLoop (some p.newStop) (acc ++ [p]) rest
          else if p.oldStart = p.newStart ∧ p.oldStop = p.newStop ∧ w < p.oldStop then
            let truncated : Piece :=
              { oldStart := w, oldStop := p.oldStop, newStart := w, newStop := p.oldStop }
            enforceLoop (some p.oldStop) (acc ++ [truncated]) rest
          else
            enforceLoop wm acc rest

/--
按旧定义域顺序强制像单调：先占有某像区的分段保留，后续恒等段在水线处截断，
冲突的后续变动段被丢弃使其旧定义域化为空洞。
-/
def enforceMonotone (pieces : List Piece) : List Piece :=
  enforceLoop none [] pieces

/-- 从局部意图列表与定义域边界装配 `Warp`。 -/
def warpFromIntents (intents : List WarpIntent) (lower upper : Coord) :
    Except WarpConstructionError Warp :=
  let pieces := enforceMonotone (tile (mergeOverlaps intents) lower upper)
  let segments := pieces.map fun p => ((p.oldStart, p.oldStop), (p.newStart, p.newStop))
  match Warp.fromSegments segments with
  | .ok warp => .ok warp
  | .error err => .error (.assembly err)

/-- 针对单个日志条目构造非 ripple 坐标系下的 Warp。 -/
def buildWarp {Id CoordTag : Type} [DecidableEq Id]
    (trackSpans : TrackSpans Id) (anchors : List (Anchor.Metric CoordTag))
    (version : Version) (ops : List (Op Id)) : Except WarpConstructionError Warp :=
  match batchIntents trackSpans version ops with
  | [] => .ok .identity
  | intents =>
      let (lower, upper) := domain trackSpans anchors intents
      warpFromIntents intents lower upper

/-- Tempo 阶梯事件：`(tick, milli_bpm)` 对，首项在 `tick = 0`，`tick` 严格递增且 `milli_bpm > 0`。 -/
abbrev TempoStep := Nat × Nat

/-- `frame_over_tick` 所需的上下文：各版本前后 tempo 对、帧率与 TPQN。 -/
structure FrameContext where
  tempoPairAt : Version → Option (List TempoStep × List TempoStep)
  frameRate : Coord
  tpqn : Nat

private def wrapProviderError :
    Except WarpConstructionError Warp → Except WarpProviderError Warp
  | .ok w => .ok w
  | .error e => .error (.constructionFailed e)

def strictlyAscendingNat : List Nat → Bool
  | [] => true
  | [_] => true
  | a :: b :: rest => decide (a < b) && strictlyAscendingNat (b :: rest)

def validStepBool : TempoStep → Bool
  | (_, milli) => decide (0 < milli)

/-- 校验 tempo 阶梯列表：非空、首项在 `tick = 0`、`milli_bpm > 0` 且 `tick` 严格递增。 -/
def checkTempoSteps : Option (List TempoStep) → Except WarpConstructionError (List TempoStep)
  | none => .error .missingTempoEvents
  | some [] => .error .missingTempoEvents
  | some ((0, milli) :: rest) =>
      let steps := (0, milli) :: rest
      if steps.all validStepBool && strictlyAscendingNat (steps.map Prod.fst) then
        .ok steps
      else
        .error .invalidTempoSteps
  | some _ => .error .invalidTempoSteps

/-- 校验帧率严格大于 0；`Coord` 在类型层已排除浮点。 -/
def castFrameRate (rate : Coord) : Except WarpConstructionError Coord :=
  if 0 < rate then .ok rate else .error .invalidFrameRate

/-- 精确每 tick 帧数：`(60_000 * fps) / (milli * tpqn)`。 -/
def framesPerTick (milli : Nat) (fps : Coord) (tpqn : Nat) : Coord :=
  (60000 : Coord) * fps / ((milli : Coord) * (tpqn : Coord))

def tempoPieces (steps : List TempoStep) (fps : Coord) (tpqn : Nat)
    (tUpper fCur : Coord) : List Piece :=
  match steps with
  | [] => []
  | (tCurNat, milli) :: rest =>
      let tCur : Coord := (tCurNat : Coord)
      let tStop :=
        match rest with
        | (tNextNat, _) :: _ => min (tNextNat : Coord) tUpper
        | [] => tUpper
      if tCur < tStop then
        let fStop := fCur + framesPerTick milli fps tpqn * (tStop - tCur)
        { oldStart := tCur, oldStop := tStop, newStart := fCur, newStop := fStop } ::
          tempoPieces rest fps tpqn tUpper fStop
      else
        []

/-- 由精确 tempo 阶梯构造覆盖 `[0, tUpper]` 的 `tick → frame` 阶梯 Warp。 -/
def tempoWarp (steps : List TempoStep) (fps : Coord) (tpqn : Nat) (tUpper : Coord) :
    Except WarpConstructionError Warp :=
  let ps := tempoPieces steps fps tpqn tUpper (0 : Coord)
  let segments := ps.map fun p => ((p.oldStart, p.oldStop), (p.newStart, p.newStop))
  match Warp.fromSegments segments with
  | .ok w => .ok w
  | .error e => .error (.assembly e)

/-- 计算所有存活 `:frame` Metric 锚在给定 tempo 阶梯下的最坏 tick 原像上界。 -/
def tickPreimageBound (anchors : List (Anchor.Metric CoordDomain))
    (steps : List TempoStep) (fps : Coord) (tpqn : Nat) : Coord :=
  let frameCoords := anchors.flatMap fun a =>
    if a.coord = .frame then [a.start, a.stop] else []
  let maxFrame := frameCoords.foldl max (0 : Coord)
  let maxMilli : Nat := steps.foldl (fun acc (_, m) => max acc m) 0
  maxFrame * ((maxMilli : Coord) * (tpqn : Coord)) / ((60000 : Coord) * fps)

/-- 计算包含全部静态域与两端 tempo 最坏 frame 原像上界的 `[lower, upper]`。 -/
def frameDomain {Id : Type} (trackSpans : TrackSpans Id)
    (anchors : List (Anchor.Metric CoordDomain)) (intents : List WarpIntent)
    (stepsList : List (List TempoStep)) (fps : Coord) (tpqn : Nat) : Interval :=
  let (lower, upper) := domain trackSpans anchors intents
  let upper' := stepsList.foldl
    (fun acc steps => max acc (tickPreimageBound anchors steps fps tpqn))
    upper
  (lower, upper')

/-- 纯 tempo 变更引起的跨坐标系回声运输 Warp：`T_new ∘ T_old⁻¹`。 -/
def tempoShift (stepsOld stepsNew : Option (List TempoStep))
    (frameRate : Coord) (tpqn : Nat) (anchors : List (Anchor.Metric CoordDomain)) :
    Except WarpConstructionError Warp := do
  let fps ← castFrameRate frameRate
  let sOld ← checkTempoSteps stepsOld
  let sNew ← checkTempoSteps stepsNew
  if sOld == sNew then
    .ok .identity
  else
    let upper := [sOld, sNew].foldl
      (fun acc steps => max acc (tickPreimageBound anchors steps fps tpqn))
      (0 : Coord)
    let tOld ← tempoWarp sOld fps tpqn upper
    let tNew ← tempoWarp sNew fps tpqn upper
    .ok (Warp.compose tNew (Warp.invert tOld))

/-- 对单个 tick 域日志条目构造 `:frame` 映射：`W_frame = T_new ∘ W_tick ∘ T_old⁻¹`。 -/
def buildFrameOverTick {Id : Type} [DecidableEq Id]
    (trackSpans : TrackSpans Id) (anchors : List (Anchor.Metric CoordDomain))
    (ctx : FrameContext) (version : Version) (ops : List (Op Id)) :
    Except WarpConstructionError Warp :=
  match batchIntents trackSpans version ops with
  | [] => .ok .identity
  | intents => do
      let pair ← match ctx.tempoPairAt version with
        | some p => .ok p
        | none => .error .missingTempoEvents
      let sOld ← checkTempoSteps (some pair.1)
      let sNew ← checkTempoSteps (some pair.2)
      let fps ← castFrameRate ctx.frameRate
      let (lower, upper) := frameDomain trackSpans anchors intents [sOld, sNew] fps ctx.tpqn
      let wTick ← warpFromIntents intents lower upper
      let tOld ← tempoWarp sOld fps ctx.tpqn upper
      let tNew ← tempoWarp sNew fps ctx.tpqn upper
      .ok (Warp.compose tNew (Warp.compose wTick (Warp.invert tOld)))

/-- `:tick` 坐标系的 `WarpProvider`（v1 非 ripple）。 -/
def tick {Id : Type} [DecidableEq Id]
    (trackSpans : TrackSpans Id) (anchors : List (Anchor.Metric CoordDomain) := []) :
    Transport.WarpProvider Id CoordDomain WarpProviderError :=
  fun _coord (version, ops) => wrapProviderError (buildWarp trackSpans anchors version ops)

/-- `:frame` 坐标系的原生 `WarpProvider`（音频轨自身为 frame 域，不涉及 tempo）。 -/
def frame {Id : Type} [DecidableEq Id]
    (trackSpans : TrackSpans Id) (anchors : List (Anchor.Metric CoordDomain) := []) :
    Transport.WarpProvider Id CoordDomain WarpProviderError :=
  fun _coord (version, ops) => wrapProviderError (buildWarp trackSpans anchors version ops)

/-- 经由 tempo 阶梯复合把 tick 域日志服务于 `:frame` 锚的 `WarpProvider`。 -/
def frameOverTick {Id : Type} [DecidableEq Id]
    (trackSpans : TrackSpans Id) (anchors : List (Anchor.Metric CoordDomain))
    (ctx : FrameContext) : Transport.WarpProvider Id CoordDomain WarpProviderError :=
  fun _coord (version, ops) =>
    wrapProviderError (buildFrameOverTick trackSpans anchors ctx version ops)

/-- 与 `Coconut.Edit.WarpProvider.supported_coords/0` 一致的有序支持列表。 -/
def supportedCoords : List CoordDomain := [.frame, .tick]

/-- 按轨道坐标系与可选 `FrameContext` 分派 `WarpProvider`；`:tick` 轨无上下文时对 `:frame` 显式报错。 -/
def forCoord {Id : Type} [DecidableEq Id] (coord : CoordDomain)
    (trackSpans : TrackSpans Id) (anchors : List (Anchor.Metric CoordDomain) := [])
    (frameCtx : Option FrameContext := none) :
    Transport.WarpProvider Id CoordDomain WarpProviderError :=
  match coord with
  | .tick =>
      let native := tick trackSpans anchors
      match frameCtx with
      | some ctx =>
          let composed := frameOverTick trackSpans anchors ctx
          fun reqCoord entry =>
            match reqCoord with
            | .tick => native .tick entry
            | .frame => composed .frame entry
      | none =>
          fun reqCoord entry =>
            match reqCoord with
            | .tick => native .tick entry
            | .frame => .error .warpProviderRequired
  | .frame => frame trackSpans anchors

/-! ## 构造正确性定理 -/

private theorem intentLe_oldStart {a b : WarpIntent} (h : intentLe a b = true) :
    a.oldSpan.1 ≤ b.oldSpan.1 := by
  simp only [intentLe, decide_eq_true_eq] at h
  rcases h with hlt | ⟨heq, _⟩
  · exact Rat.le_of_lt hlt
  · rw [heq]
    exact Rat.le_refl

private theorem not_intentLe_oldStart {a b : WarpIntent} (h : intentLe a b = false) :
    b.oldSpan.1 ≤ a.oldSpan.1 := by
  simp only [intentLe, decide_eq_false_iff_not] at h
  by_cases hlt : b.oldSpan.1 < a.oldSpan.1
  · exact Rat.le_of_lt hlt
  · by_cases heq : a.oldSpan.1 = b.oldSpan.1
    · rw [heq]
      exact Rat.le_refl
    · exfalso
      have hle : a.oldSpan.1 ≤ b.oldSpan.1 := Rat.not_lt.mp hlt
      have hlt2 : a.oldSpan.1 < b.oldSpan.1 := by grind
      exact h (Or.inl hlt2)

private theorem mem_insertIntent {x r : WarpIntent} : ∀ {xs : List WarpIntent},
    r ∈ insertIntent x xs → r = x ∨ r ∈ xs
  | [], h => by simpa [insertIntent] using h
  | y :: ys, h => by
      by_cases hxy : intentLe x y = true
      · simpa [insertIntent, hxy] using h
      · have hxy' : intentLe x y = false := by
          cases hb : intentLe x y
          · rfl
          · exact False.elim (hxy hb)
        simp only [insertIntent, hxy', Bool.false_eq_true, ↓reduceIte, List.mem_cons] at h
        cases h with
        | inl hry => exact Or.inr (List.mem_cons.mpr (Or.inl hry))
        | inr hrys =>
            cases mem_insertIntent hrys with
            | inl hrx => exact Or.inl hrx
            | inr hrys' => exact Or.inr (List.mem_cons.mpr (Or.inr hrys'))

private theorem pairwise_insertIntent (x : WarpIntent) : ∀ {xs : List WarpIntent},
    xs.Pairwise (fun a b => a.oldSpan.1 ≤ b.oldSpan.1) →
    (insertIntent x xs).Pairwise (fun a b => a.oldSpan.1 ≤ b.oldSpan.1)
  | [], _ => by simp [insertIntent]
  | y :: ys, h => by
      rw [List.pairwise_cons] at h
      by_cases hxy : intentLe x y = true
      · simp only [insertIntent, hxy, ↓reduceIte]
        rw [List.pairwise_cons]
        refine ⟨?_, ?_⟩
        · intro r hr
          simp only [List.mem_cons] at hr
          cases hr with
          | inl hry =>
              subst r
              exact intentLe_oldStart hxy
          | inr hrys =>
              exact Rat.le_trans (intentLe_oldStart hxy) (h.1 r hrys)
        · exact List.Pairwise.cons h.1 h.2
      · have hxy' : intentLe x y = false := by
          cases hb : intentLe x y
          · rfl
          · exact False.elim (hxy hb)
        simp only [insertIntent, hxy', Bool.false_eq_true, ↓reduceIte]
        rw [List.pairwise_cons]
        refine ⟨?_, pairwise_insertIntent x h.2⟩
        intro r hr
        cases mem_insertIntent hr with
        | inl hrx =>
            subst r
            exact not_intentLe_oldStart hxy'
        | inr hrys => exact h.1 r hrys

private theorem foldl_insertIntent_invariants : ∀ (xs acc : List WarpIntent),
    (∀ i ∈ xs, i.Valid) →
    (∀ i ∈ acc, i.Valid) →
    acc.Pairwise (fun a b => a.oldSpan.1 ≤ b.oldSpan.1) →
    (∀ i ∈ xs.foldl (fun acc x => insertIntent x acc) acc, i.Valid) ∧
      (xs.foldl (fun acc x => insertIntent x acc) acc).Pairwise
        (fun a b => a.oldSpan.1 ≤ b.oldSpan.1)
  | [], acc, _, hacc, hsorted => ⟨hacc, hsorted⟩
  | x :: xs, acc, hxs, hacc, hsorted =>
      foldl_insertIntent_invariants xs (insertIntent x acc)
        (fun r hr => hxs r (by simp [hr]))
        (fun r hr => by
          cases mem_insertIntent hr with
          | inl hrx =>
              subst r
              exact hxs x (by simp)
          | inr hracc => exact hacc r hracc)
        (pairwise_insertIntent x hsorted)

private theorem sortIntents_invariants {xs : List WarpIntent} (h : ∀ i ∈ xs, i.Valid) :
    (∀ i ∈ sortIntents xs, i.Valid) ∧
      (sortIntents xs).Pairwise (fun a b => a.oldSpan.1 ≤ b.oldSpan.1) :=
  foldl_insertIntent_invariants xs [] h (fun _ hr => by simp at hr) .nil

private theorem intent_valid_oldLt {i : WarpIntent} (h : i.Valid) :
    i.oldSpan.1 < i.oldSpan.2 := by
  cases i with
  | hole old => exact h
  | segment old new => exact h.1

private theorem addIntent_invariants {xs revAcc : List WarpIntent}
    (hxs : ∀ i ∈ xs, i.Valid)
    (hxSorted : xs.Pairwise (fun a b => a.oldSpan.1 ≤ b.oldSpan.1))
    (hrevValid : ∀ i ∈ revAcc, i.Valid)
    (hrevPair : revAcc.Pairwise (fun b a => a.oldSpan.2 ≤ b.oldSpan.1))
    (hcross : ∀ a ∈ revAcc, ∀ x ∈ xs, a.oldSpan.1 ≤ x.oldSpan.1) :
    (∀ i ∈ xs.foldl (fun acc item => addIntent item acc) revAcc, i.Valid) ∧
      (xs.foldl (fun acc item => addIntent item acc) revAcc).Pairwise
        (fun b a => a.oldSpan.2 ≤ b.oldSpan.1) := by
  induction xs generalizing revAcc with
  | nil => exact ⟨hrevValid, hrevPair⟩
  | cons item rest ih =>
      rw [List.pairwise_cons] at hxSorted
      have hItemV : item.Valid := hxs item (by simp)
      have hRestV : ∀ i ∈ rest, i.Valid := fun i hi => hxs i (by simp [hi])
      simp only [List.foldl_cons]
      cases revAcc with
      | nil =>
          refine ih hRestV hxSorted.2 ?_ (List.pairwise_singleton _ _) ?_
          · intro i hi
            simp only [addIntent, List.mem_singleton] at hi
            subst i
            exact hItemV
          · intro a ha x hx
            simp only [addIntent, List.mem_singleton] at ha
            subst a
            exact hxSorted.1 x hx
      | cons prev prevRest =>
          rw [List.pairwise_cons] at hrevPair
          have hPrevV : prev.Valid := hrevValid prev (by simp)
          have hPrevItem : prev.oldSpan.1 ≤ item.oldSpan.1 :=
            hcross prev (by simp) item (by simp)
          by_cases hov : item.oldSpan.1 < prev.oldSpan.2
          · have hMergedLt : min prev.oldSpan.1 item.oldSpan.1 < max prev.oldSpan.2 item.oldSpan.2 := by
              have h1 : prev.oldSpan.1 < prev.oldSpan.2 := intent_valid_oldLt hPrevV
              grind
            have hAdd : addIntent item (prev :: prevRest) =
                .hole (min prev.oldSpan.1 item.oldSpan.1, max prev.oldSpan.2 item.oldSpan.2) :: prevRest := by
              simp [addIntent, hov]
            rw [hAdd]
            refine ih hRestV hxSorted.2 ?_ ?_ ?_
            · intro i hi
              simp only [List.mem_cons] at hi
              cases hi with
              | inl him =>
                  subst i
                  exact hMergedLt
              | inr hirest => exact hrevValid i (by simp [hirest])
            · rw [List.pairwise_cons]
              refine ⟨?_, hrevPair.2⟩
              intro a ha
              have haPrev : a.oldSpan.2 ≤ prev.oldSpan.1 := hrevPair.1 a ha
              have hmin : min prev.oldSpan.1 item.oldSpan.1 = prev.oldSpan.1 := by grind
              change a.oldSpan.2 ≤ min prev.oldSpan.1 item.oldSpan.1
              rw [hmin]
              exact haPrev
            · intro a ha x hx
              simp only [List.mem_cons] at ha
              cases ha with
              | inl ham =>
                  subst a
                  have h1 : prev.oldSpan.1 ≤ x.oldSpan.1 := hcross prev (by simp) x (by simp [hx])
                  have h2 : item.oldSpan.1 ≤ x.oldSpan.1 := hxSorted.1 x hx
                  have hmin : min prev.oldSpan.1 item.oldSpan.1 ≤ x.oldSpan.1 := by grind
                  simpa [WarpIntent.oldSpan] using hmin
              | inr harest => exact hcross a (by simp [harest]) x (by simp [hx])
          · have hNoOv : prev.oldSpan.2 ≤ item.oldSpan.1 := Rat.not_lt.mp hov
            have hAdd : addIntent item (prev :: prevRest) = item :: prev :: prevRest := by
              simp [addIntent, hov]
            rw [hAdd]
            refine ih hRestV hxSorted.2 ?_ ?_ ?_
            · intro i hi
              simp only [List.mem_cons] at hi
              cases hi with
              | inl hii =>
                  subst i
                  exact hItemV
              | inr hipr => exact hrevValid i (by simp [hipr])
            · rw [List.pairwise_cons]
              refine ⟨?_, List.Pairwise.cons hrevPair.1 hrevPair.2⟩
              intro a ha
              simp only [List.mem_cons] at ha
              cases ha with
              | inl hap =>
                  subst a
                  exact hNoOv
              | inr harest =>
                  have haPrev : a.oldSpan.2 ≤ prev.oldSpan.1 := hrevPair.1 a harest
                  have hPrevLt : prev.oldSpan.1 < prev.oldSpan.2 := intent_valid_oldLt hPrevV
                  grind
            · intro a ha x hx
              simp only [List.mem_cons] at ha
              cases ha with
              | inl hai =>
                  subst a
                  exact hxSorted.1 x hx
              | inr hapr => exact hcross a (by simp [hapr]) x (by simp [hx])

private theorem mergeOverlaps_invariants {intents : List WarpIntent}
    (h : ∀ i ∈ intents, i.Valid) :
    (∀ i ∈ mergeOverlaps intents, i.Valid) ∧
      (mergeOverlaps intents).Pairwise (fun a b => a.oldSpan.2 ≤ b.oldSpan.1) := by
  have hs := sortIntents_invariants h
  have hadd := addIntent_invariants hs.1 hs.2 (revAcc := [])
    (fun _ hmem => by simp at hmem) .nil (fun _ hmem => by simp at hmem)
  simp only [mergeOverlaps]
  refine ⟨?_, ?_⟩
  · intro i hi
    rw [List.mem_reverse] at hi
    exact hadd.1 i hi
  · rw [List.pairwise_reverse]
    exact hadd.2

private theorem pairwise_append {α : Type} {R : α → α → Prop} :
    ∀ {xs ys : List α},
    xs.Pairwise R → ys.Pairwise R → (∀ x ∈ xs, ∀ y ∈ ys, R x y) →
    (xs ++ ys).Pairwise R
  | [], _, _, hy, _ => by simpa using hy
  | x :: xs, ys, hx, hy, hcross => by
      rw [List.pairwise_cons] at hx
      rw [List.cons_append, List.pairwise_cons]
      refine ⟨?_, pairwise_append hx.2 hy (fun a ha b hb => hcross a (by simp [ha]) b hb)⟩
      intro z hz
      simp only [List.mem_append] at hz
      cases hz with
      | inl hzx => exact hx.1 z hzx
      | inr hzy => exact hcross x (by simp) z hzy

private theorem gapPiece_invariants (cursor stop : Coord) :
    (∀ p ∈ gapPiece cursor stop, p.Valid) ∧
      (gapPiece cursor stop).Pairwise (fun p q => p.oldStop ≤ q.oldStart) ∧
      (∀ p ∈ gapPiece cursor stop, p.oldStop = stop) := by
  by_cases h : cursor < stop
  · simp [gapPiece, h, Piece.Valid]
  · simp [gapPiece, h]

private theorem tileLoop_invariants : ∀ (affected : List WarpIntent)
    (cursor upper : Coord) (acc : List Piece),
    (∀ p ∈ acc, p.Valid) →
    acc.Pairwise (fun p q => p.oldStop ≤ q.oldStart) →
    (∀ p ∈ acc, p.oldStop ≤ cursor) →
    (∀ p ∈ acc, ∀ a ∈ affected, p.oldStop ≤ a.oldSpan.1) →
    (∀ a ∈ affected, a.Valid) →
    affected.Pairwise (fun a b => a.oldSpan.2 ≤ b.oldSpan.1) →
    (∀ a ∈ affected, cursor ≤ a.oldSpan.1) →
    (∀ p ∈ tileLoop cursor acc affected upper, p.Valid) ∧
      (tileLoop cursor acc affected upper).Pairwise (fun p q => p.oldStop ≤ q.oldStart)
  | [], cursor, upper, acc, hAccV, hAccP, hCursor, _, _, _, _ => by
      have hg := gapPiece_invariants cursor upper
      simp only [tileLoop]
      refine ⟨?_, ?_⟩
      · intro p hp
        simp only [List.mem_append] at hp
        cases hp with
        | inl hpa => exact hAccV p hpa
        | inr hpg => exact hg.1 p hpg
      · refine pairwise_append hAccP hg.2.1 ?_
        intro p hp q hq
        by_cases hcu : cursor < upper
        · simp only [gapPiece, hcu, ↓reduceIte, List.mem_singleton] at hq
          subst q
          exact hCursor p hp
        · simp [gapPiece, hcu] at hq
  | item :: rest, cursor, upper, acc, hAccV, hAccP, hCursor, hAccAff, hAffV, hAffP, _ => by
      rw [List.pairwise_cons] at hAffP
      have hItemV : item.Valid := hAffV item (by simp)
      have hRestV : ∀ a ∈ rest, a.Valid := fun a ha => hAffV a (by simp [ha])
      cases item with
      | segment o n =>
          have hg := gapPiece_invariants cursor o.1
          let seg : Piece := { oldStart := o.1, oldStop := o.2, newStart := n.1, newStop := n.2 }
          have hSegV : seg.Valid := hItemV
          have hAccGapV : ∀ p ∈ acc ++ gapPiece cursor o.1, p.Valid := by
            intro p hp
            simp only [List.mem_append] at hp
            cases hp with
            | inl hpa => exact hAccV p hpa
            | inr hpg => exact hg.1 p hpg
          have hAccGapP : (acc ++ gapPiece cursor o.1).Pairwise (fun p q => p.oldStop ≤ q.oldStart) := by
            refine pairwise_append hAccP hg.2.1 ?_
            intro p hp q hq
            by_cases hco : cursor < o.1
            · simp only [gapPiece, hco, ↓reduceIte, List.mem_singleton] at hq
              subst q
              exact hCursor p hp
            · simp [gapPiece, hco] at hq
          have hAccGapLe : ∀ p ∈ acc ++ gapPiece cursor o.1, p.oldStop ≤ o.1 := by
            intro p hp
            simp only [List.mem_append] at hp
            cases hp with
            | inl hpa => exact hAccAff p hpa (.segment o n) (by simp)
            | inr hpg =>
                rw [hg.2.2 p hpg]
                exact Rat.le_refl
          let acc' := acc ++ gapPiece cursor o.1 ++ [seg]
          have hAcc'V : ∀ p ∈ acc', p.Valid := by
            intro p hp
            simp only [acc', List.mem_append, List.mem_singleton] at hp
            cases hp with
            | inl hpg => exact hAccGapV p (by simp [hpg])
            | inr hps =>
                subst p
                exact hSegV
          have hAcc'P : acc'.Pairwise (fun p q => p.oldStop ≤ q.oldStart) := by
            refine pairwise_append hAccGapP (List.pairwise_singleton _ _) ?_
            intro p hp q hq
            simp only [List.mem_singleton] at hq
            subst q
            exact hAccGapLe p hp
          have hAcc'Cursor : ∀ p ∈ acc', p.oldStop ≤ o.2 := by
            intro p hp
            simp only [acc', List.mem_append, List.mem_singleton] at hp
            cases hp with
            | inl hpg =>
                have h1 : p.oldStop ≤ o.1 := hAccGapLe p (by simp [hpg])
                have h2 : o.1 < o.2 := hItemV.1
                grind
            | inr hps =>
                subst p
                exact Rat.le_refl
          have hAcc'Rest : ∀ p ∈ acc', ∀ a ∈ rest, p.oldStop ≤ a.oldSpan.1 := by
            intro p hp a ha
            have h1 : p.oldStop ≤ o.2 := hAcc'Cursor p hp
            have h2 : o.2 ≤ a.oldSpan.1 := hAffP.1 a ha
            exact Rat.le_trans h1 h2
          simpa [tileLoop, acc', List.append_assoc] using
            tileLoop_invariants rest o.2 upper acc' hAcc'V hAcc'P
              hAcc'Cursor hAcc'Rest hRestV hAffP.2 (fun a ha => hAffP.1 a ha)
      | hole o =>
          have hg := gapPiece_invariants cursor o.1
          let acc' := acc ++ gapPiece cursor o.1
          have hAcc'V : ∀ p ∈ acc', p.Valid := by
            intro p hp
            simp only [acc', List.mem_append] at hp
            cases hp with
            | inl hpa => exact hAccV p hpa
            | inr hpg => exact hg.1 p hpg
          have hAcc'P : acc'.Pairwise (fun p q => p.oldStop ≤ q.oldStart) := by
            refine pairwise_append hAccP hg.2.1 ?_
            intro p hp q hq
            by_cases hco : cursor < o.1
            · simp only [gapPiece, hco, ↓reduceIte, List.mem_singleton] at hq
              subst q
              exact hCursor p hp
            · simp [gapPiece, hco] at hq
          have hAcc'Cursor : ∀ p ∈ acc', p.oldStop ≤ o.2 := by
            intro p hp
            simp only [acc', List.mem_append] at hp
            cases hp with
            | inl hpa =>
                have h1 : p.oldStop ≤ o.1 := hAccAff p hpa (.hole o) (by simp)
                have h2 : o.1 < o.2 := hItemV
                grind
            | inr hpg =>
                have h1 : p.oldStop = o.1 := hg.2.2 p hpg
                have h2 : o.1 < o.2 := hItemV
                grind
          have hAcc'Rest : ∀ p ∈ acc', ∀ a ∈ rest, p.oldStop ≤ a.oldSpan.1 := by
            intro p hp a ha
            have h1 : p.oldStop ≤ o.2 := hAcc'Cursor p hp
            have h2 : o.2 ≤ a.oldSpan.1 := hAffP.1 a ha
            exact Rat.le_trans h1 h2
          simpa [tileLoop, acc'] using
            tileLoop_invariants rest o.2 upper acc' hAcc'V hAcc'P
              hAcc'Cursor hAcc'Rest hRestV hAffP.2 (fun a ha => hAffP.1 a ha)

private theorem tile_invariants {affected : List WarpIntent} (lower upper : Coord)
    (hV : ∀ a ∈ affected, a.Valid)
    (hP : affected.Pairwise (fun a b => a.oldSpan.2 ≤ b.oldSpan.1)) :
    (∀ p ∈ tile affected lower upper, p.Valid) ∧
      (tile affected lower upper).Pairwise (fun p q => p.oldStop ≤ q.oldStart) := by
  -- `cursor ≤ a.oldSpan.1` 仅在 `rest` 非首元素时由前一段 `oldStop` 保证；首元素无需此前提，
  -- 因此直接对 `affected` 做一次分支即可。
  cases affected with
  | nil =>
      exact tileLoop_invariants [] lower upper []
        (fun _ h => by simp at h) .nil (fun _ h => by simp at h)
        (fun _ h => by simp at h) hV hP (fun _ h => by simp at h)
  | cons item rest =>
      rw [List.pairwise_cons] at hP
      have hItemV : item.Valid := hV item (by simp)
      have hRestV : ∀ a ∈ rest, a.Valid := fun a ha => hV a (by simp [ha])
      cases item with
      | segment o n =>
          have hg := gapPiece_invariants lower o.1
          let seg : Piece := { oldStart := o.1, oldStop := o.2, newStart := n.1, newStop := n.2 }
          let acc' := gapPiece lower o.1 ++ [seg]
          have hAcc'V : ∀ p ∈ acc', p.Valid := by
            intro p hp
            simp only [acc', List.mem_append, List.mem_singleton] at hp
            cases hp with
            | inl hpg => exact hg.1 p hpg
            | inr hps =>
                subst p
                exact hItemV
          have hAcc'P : acc'.Pairwise (fun p q => p.oldStop ≤ q.oldStart) := by
            refine pairwise_append hg.2.1 (List.pairwise_singleton _ _) ?_
            intro p hp q hq
            simp only [List.mem_singleton] at hq
            subst q
            rw [hg.2.2 p hp]
            exact Rat.le_refl
          have hAcc'Cursor : ∀ p ∈ acc', p.oldStop ≤ o.2 := by
            intro p hp
            simp only [acc', List.mem_append, List.mem_singleton] at hp
            cases hp with
            | inl hpg =>
                have h1 : p.oldStop = o.1 := hg.2.2 p hpg
                have h2 : o.1 < o.2 := hItemV.1
                grind
            | inr hps =>
                subst p
                exact Rat.le_refl
          have hAcc'Rest : ∀ p ∈ acc', ∀ a ∈ rest, p.oldStop ≤ a.oldSpan.1 := by
            intro p hp a ha
            exact Rat.le_trans (hAcc'Cursor p hp) (hP.1 a ha)
          simpa [tile, tileLoop] using tileLoop_invariants rest o.2 upper acc' hAcc'V hAcc'P
            hAcc'Cursor hAcc'Rest hRestV hP.2 (fun a ha => hP.1 a ha)
      | hole o =>
          have hg := gapPiece_invariants lower o.1
          let acc' := gapPiece lower o.1
          have hAcc'Cursor : ∀ p ∈ acc', p.oldStop ≤ o.2 := by
            intro p hp
            have h1 : p.oldStop = o.1 := hg.2.2 p hp
            have h2 : o.1 < o.2 := hItemV
            grind
          have hAcc'Rest : ∀ p ∈ acc', ∀ a ∈ rest, p.oldStop ≤ a.oldSpan.1 := by
            intro p hp a ha
            exact Rat.le_trans (hAcc'Cursor p hp) (hP.1 a ha)
          simpa [tile, tileLoop] using tileLoop_invariants rest o.2 upper acc' hg.1 hg.2.1
            hAcc'Cursor hAcc'Rest hRestV hP.2 (fun a ha => hP.1 a ha)

private theorem enforceLoop_validList : ∀ (ps acc : List Piece) (wm : Option Coord),
    Warp.ValidList acc →
    (∀ r ∈ acc, ∀ p ∈ ps, r.oldStop ≤ p.oldStart) →
    (match wm with | none => acc = [] | some w => ∀ r ∈ acc, r.newStop ≤ w) →
    (∀ p ∈ ps, p.Valid) →
    ps.Pairwise (fun p q => p.oldStop ≤ q.oldStart) →
    Warp.ValidList (enforceLoop wm acc ps)
  | [], acc, _, hAccV, _, _, _, _ => by simpa [enforceLoop] using hAccV
  | p :: rest, acc, wm, hAccV, hAccPs, hWm, hPsV, hPsP => by
      rw [List.pairwise_cons] at hPsP
      have hpV : p.Valid := hPsV p (by simp)
      have hRestV : ∀ q ∈ rest, q.Valid := fun q hq => hPsV q (by simp [hq])
      cases wm with
      | none =>
          have hAccNil : acc = [] := hWm
          subst acc
          have hAcc'V : Warp.ValidList [p] := ⟨fun r hr => by simp at hr; subst r; exact hpV,
            List.pairwise_singleton _ _⟩
          have hAcc'Rest : ∀ r ∈ [p], ∀ q ∈ rest, r.oldStop ≤ q.oldStart := by
            intro r hr q hq
            simp at hr
            subst r
            exact hPsP.1 q hq
          have hWm' : ∀ r ∈ [p], r.newStop ≤ p.newStop := by
            intro r hr
            simp at hr
            subst r
            exact Rat.le_refl
          simpa [enforceLoop] using enforceLoop_validList rest [p] (some p.newStop)
            hAcc'V hAcc'Rest hWm' hRestV hPsP.2
      | some w =>
          by_cases hw : w ≤ p.newStart
          · have hAcc'V : Warp.ValidList (acc ++ [p]) := by
              refine ⟨?_, ?_⟩
              · intro r hr
                simp only [List.mem_append, List.mem_singleton] at hr
                cases hr with
                | inl hra => exact hAccV.1 r hra
                | inr hrp => subst r; exact hpV
              · refine pairwise_append hAccV.2 (List.pairwise_singleton _ _) ?_
                intro r hr q hq
                simp only [List.mem_singleton] at hq
                subst q
                exact ⟨hAccPs r hr p (by simp), Rat.le_trans (hWm r hr) hw⟩
            have hAcc'Rest : ∀ r ∈ acc ++ [p], ∀ q ∈ rest, r.oldStop ≤ q.oldStart := by
              intro r hr q hq
              simp only [List.mem_append, List.mem_singleton] at hr
              cases hr with
              | inl hra => exact hAccPs r hra q (by simp [hq])
              | inr hrp => subst r; exact hPsP.1 q hq
            have hWm' : ∀ r ∈ acc ++ [p], r.newStop ≤ p.newStop := by
              intro r hr
              simp only [List.mem_append, List.mem_singleton] at hr
              cases hr with
              | inl hra =>
                  have h1 : r.newStop ≤ w := hWm r hra
                  have h2 : p.newStart < p.newStop := hpV.2
                  grind
              | inr hrp => subst r; exact Rat.le_refl
            simpa [enforceLoop, hw] using enforceLoop_validList rest (acc ++ [p]) (some p.newStop)
              hAcc'V hAcc'Rest hWm' hRestV hPsP.2
          · by_cases htrunc : p.oldStart = p.newStart ∧ p.oldStop = p.newStop ∧ w < p.oldStop
            · let tr : Piece :=
                { oldStart := w, oldStop := p.oldStop, newStart := w, newStop := p.oldStop }
              have hTrV : tr.Valid := ⟨htrunc.2.2, htrunc.2.2⟩
              have hAcc'V : Warp.ValidList (acc ++ [tr]) := by
                refine ⟨?_, ?_⟩
                · intro r hr
                  simp only [List.mem_append, List.mem_singleton] at hr
                  cases hr with
                  | inl hra => exact hAccV.1 r hra
                  | inr hrt => subst r; exact hTrV
                · refine pairwise_append hAccV.2 (List.pairwise_singleton _ _) ?_
                  intro r hr q hq
                  simp only [List.mem_singleton] at hq
                  subst q
                  have h1 : r.oldStop ≤ p.oldStart := hAccPs r hr p (by simp)
                  have h2 : p.newStart < w := Rat.not_le.mp hw
                  have h3 : p.oldStart < w := by rw [htrunc.1]; exact h2
                  exact ⟨by grind, hWm r hr⟩
              have hAcc'Rest : ∀ r ∈ acc ++ [tr], ∀ q ∈ rest, r.oldStop ≤ q.oldStart := by
                intro r hr q hq
                simp only [List.mem_append, List.mem_singleton] at hr
                cases hr with
                | inl hra => exact hAccPs r hra q (by simp [hq])
                | inr hrt => subst r; exact hPsP.1 q hq
              have hWm' : ∀ r ∈ acc ++ [tr], r.newStop ≤ p.oldStop := by
                intro r hr
                simp only [List.mem_append, List.mem_singleton] at hr
                cases hr with
                | inl hra =>
                    have h1 : r.newStop ≤ w := hWm r hra
                    have h2 : w < p.oldStop := htrunc.2.2
                    grind
                | inr hrt => subst r; exact Rat.le_refl
              rw [enforceLoop, ite_eq_right hw, ite_eq_left htrunc]
              exact enforceLoop_validList rest (acc ++ [tr]) (some p.oldStop)
                hAcc'V hAcc'Rest hWm' hRestV hPsP.2
            · rw [enforceLoop, ite_eq_right hw, ite_eq_right htrunc]
              exact enforceLoop_validList rest acc (some w) hAccV
                (fun r hr q hq => hAccPs r hr q (by simp [hq])) hWm hRestV hPsP.2

/--
只要每个局部意图满足 `WarpIntent.Valid`，经过 `mergeOverlaps |> tile |> enforceMonotone`
产出的分段列表必满足 `Warp.ValidList`，因此 `warpFromIntents` 必定成功并返回合法 `Warp`。
-/
theorem warpFromIntents_valid (intents : List WarpIntent) (lower upper : Coord)
    (h : ∀ i ∈ intents, i.Valid) :
    ∃ warp, warpFromIntents intents lower upper = .ok warp ∧ warp.Valid := by
  have hm := mergeOverlaps_invariants h
  have ht := tile_invariants lower upper hm.1 hm.2
  have he : Warp.ValidList (enforceMonotone (tile (mergeOverlaps intents) lower upper)) :=
    enforceLoop_validList (tile (mergeOverlaps intents) lower upper) [] none
      ⟨fun _ hmem => by simp at hmem, .nil⟩
      (fun _ hmem => by simp at hmem) rfl ht.1 ht.2
  have hFrom := Warp.fromSegments_of_validList he
  refine ⟨.pieces (enforceMonotone (tile (mergeOverlaps intents) lower upper)), ?_, ?_⟩
  · simp [warpFromIntents, hFrom]
  · exact (Warp.valid_pieces_iff _).mpr he

end WarpProvider

end NeumeCore

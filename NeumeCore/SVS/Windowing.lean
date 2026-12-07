import NeumeCore.SVS.Syllable

/-!
# NeumeCore.Windowing

`RestSplit3Beats` 分窗与 Pure-FP 风格可重放缓存的纯函数模型。

分窗镜像 `Neume.Windowing`：小于三拍的空隙粘连；切分时前一拍归左窗、
后两拍归右窗，更长空隙留死区。渲染层把完整窗口输入和显式噪声共同放进
`RenderKey`，因此 `render` 是普通全函数，不含隐藏随机状态。本模块不声明
分窗结果与整轨一次性渲染声学等价。
-/

set_option autoImplicit false

namespace NeumeCore

/-- 分窗只消费音符身份与半开 tick 区间；歌词、音高和 pin 均不在此层。 -/
structure NoteSpan where
  id : ElemId
  startTick : Nat
  endTick : Nat
  deriving Repr, DecidableEq

/-- 一个瞬态窗口及其按时间顺序排列的音符 ID。 -/
structure Window where
  startTick : Nat
  endTick : Nat
  noteIds : List ElemId
  deriving Repr, DecidableEq

namespace Windowing

/-- 音符具有严格正长度。 -/
def NoteSpan.Valid (note : NoteSpan) : Prop := note.startTick < note.endTick

/-- 单声部输入：所有音符正长度，且任意前项终点不晚于任意后项起点。 -/
def SortedNonOverlapping (notes : List NoteSpan) : Prop :=
  (∀ note ∈ notes, NoteSpan.Valid note) ∧
    notes.Pairwise (fun left right => left.endTick ≤ right.startTick)

/-- 稳定插入：起点相同时保留原先后顺序。 -/
def insertByStart (note : NoteSpan) : List NoteSpan → List NoteSpan
  | [] => [note]
  | current :: rest =>
      if note.startTick ≤ current.startTick then
        note :: current :: rest
      else
        current :: insertByStart note rest

/-- 本地稳定插入排序，与 Elixir `Enum.sort_by(& &1.start)` 的规范投影对应。 -/
def sortByStart : List NoteSpan → List NoteSpan
  | [] => []
  | note :: rest => insertByStart note (sortByStart rest)

/-- 内部 content block 保留原音符，最终才投影成只含 ID 的 `Window`。 -/
structure ContentBlock where
  startTick : Nat
  endTick : Nat
  notes : List NoteSpan
  deriving Repr, DecidableEq

/-- 单音符 content block。 -/
def blockOf (note : NoteSpan) : ContentBlock :=
  { startTick := note.startTick, endTick := note.endTick, notes := [note] }

/-- 把一个前驱音符并入其后的 content block；此时尚未应用空拍归属。 -/
def prependToBlock (note : NoteSpan) (block : ContentBlock) : ContentBlock :=
  { startTick := min note.startTick block.startTick
    endTick := max note.endTick block.endTick
    notes := note :: block.notes }

/--
从右侧归并 content blocks。良构输入上 `next.startTick` 就是直接后继音符起点，
所以与 Elixir 的前向 fold 使用同一个相邻空隙；非良构重叠输入不属于本层契约。
-/
def mergeSpans (threshold : Nat) : List NoteSpan → List ContentBlock
  | [] => []
  | note :: rest =>
      match mergeSpans threshold rest with
      | [] => [blockOf note]
      | next :: blocks =>
          if next.startTick - note.endTick < threshold then
            prependToBlock note next :: blocks
          else
            blockOf note :: next :: blocks

/-- 一对相邻 content block 的空拍归属；音符投影完全不变。 -/
def ownPair (threshold beat : Nat) (left right : ContentBlock) : ContentBlock × ContentBlock :=
  if threshold ≤ right.startTick - left.endTick then
    if left.endTick + beat > right.startTick - 2 * beat then
      let mid := (left.endTick + right.startTick) / 2
      ({ left with endTick := mid }, { right with startTick := mid })
    else
      ({ left with endTick := left.endTick + beat },
        { right with startTick := right.startTick - 2 * beat })
  else
    if left.endTick > right.startTick then
      let mid := (left.endTick + right.startTick) / 2
      ({ left with endTick := mid }, { right with startTick := mid })
    else
      (left, right)

/-- 左块已经携带此前切分的归属，继续处理右后缀。 -/
def ownershipLoop (threshold beat : Nat) (left : ContentBlock) :
    List ContentBlock → List ContentBlock
  | [] => [left]
  | right :: rest =>
      let owned := ownPair threshold beat left right
      owned.1 :: ownershipLoop threshold beat owned.2 rest

/-- 对所有实际切分应用前 1 后 2 拍的空拍归属。 -/
def applyCutOwnership (threshold beat : Nat) : List ContentBlock → List ContentBlock
  | [] => []
  | first :: rest => ownershipLoop threshold beat first rest

/-- 在输入 ID 无重的契约内，`Enum.uniq` 不改变这个 ID 投影。 -/
def toWindow (block : ContentBlock) : Window :=
  { startTick := block.startTick
    endTick := block.endTick
    noteIds := block.notes.map NoteSpan.id }

/-- 已排序输入的内部块投影，供覆盖与局部性定理使用。 -/
def splitBlocksSorted (beat : Nat) (notes : List NoteSpan) : List ContentBlock :=
  applyCutOwnership (3 * beat) beat (mergeSpans (3 * beat) notes)

/-- 完整内部块入口：先稳定排序，再合并并分配空拍。 -/
def splitBlocks (beat : Nat) (notes : List NoteSpan) : List ContentBlock :=
  splitBlocksSorted beat (sortByStart notes)

/-- 已按时间排序输入的分窗投影。 -/
def splitSorted (beat : Nat) (notes : List NoteSpan) : List Window :=
  (splitBlocksSorted beat notes).map toWindow

/-- 完整分窗入口：先稳定排序，再合并并分配空拍。 -/
def split (beat : Nat) (notes : List NoteSpan) : List Window :=
  (splitBlocks beat notes).map toWindow

/-- 通用内容源的分窗投影；内容编辑若不改 span 投影，就不可能改变窗口。 -/
def splitBy {Content : Type} (toSpan : Content → NoteSpan) (beat : Nat)
    (contents : List Content) : List Window :=
  split beat (contents.map toSpan)

end Windowing

/-- 默认导出与既有 D1/D3 风格一致，公开 `NeumeCore.split`。 -/
def splitWindows (beat : Nat) (notes : List NoteSpan) : List Window :=
  Windowing.split beat notes

namespace Replay

/-- Pure-FP 抽象：`inputs` 包含全部确定性输入，`noise` 显式包含全部随机性。 -/
structure RenderKey (Inputs Noise : Type) where
  inputs : Inputs
  noise : Noise
  deriving Repr, DecidableEq

/-- 纯渲染器不存在隐藏环境或隐藏随机状态。 -/
abbrev Renderer (Inputs Noise Artifact : Type) := RenderKey Inputs Noise → Artifact

/-- 只读内容寻址缓存；key 相同即要求输入与显式噪声相同。 -/
abbrev Cache (Inputs Noise Artifact : Type) := RenderKey Inputs Noise → Option Artifact

/-- 命中缓存或执行新鲜渲染；缓存不修改，也不引入第二个随机源。 -/
def cachedRender {Inputs Noise Artifact : Type}
    (render : Renderer Inputs Noise Artifact) (cache : Cache Inputs Noise Artifact)
    (key : RenderKey Inputs Noise) : Artifact :=
  match cache key with
  | some artifact => artifact
  | none => render key

/-- 缓存健全性：任何命中都必须等于同一完整 key 的新鲜渲染。 -/
def CacheSound {Inputs Noise Artifact : Type}
    (render : Renderer Inputs Noise Artifact) (cache : Cache Inputs Noise Artifact) : Prop :=
  ∀ key artifact, cache key = some artifact → render key = artifact

/-- 多窗口缓存渲染。 -/
def cachedRenderAll {Inputs Noise Artifact : Type}
    (render : Renderer Inputs Noise Artifact) (cache : Cache Inputs Noise Artifact)
    (keys : List (RenderKey Inputs Noise)) : List Artifact :=
  keys.map (cachedRender render cache)

end Replay

end NeumeCore

import NeumeCore.Checks.Support
import NeumeCore.Temporal.Transport

open NeumeCore

set_option autoImplicit false

namespace NeumeCore.TemporalChecks

open NeumeCore.CheckSupport
open scoped NeumeCore.CheckSupport

private abbrev TestId := String

private inductive CoordTag where
  | ticks
  | frames
  deriving Repr, DecidableEq

private def q (num den : Int) : Coord := Rat.divInt num den

private def piece (oldStart oldStop newStart newStop : Int) : Piece :=
  { oldStart := (oldStart : Rat)
    oldStop := (oldStop : Rat)
    newStart := (newStart : Rat)
    newStop := (newStop : Rat) }

private def warpA := Warp.pieces [piece 0 2 0 4]
private def warpB := Warp.pieces [piece 2 6 10 18]
private def warpJ := Warp.pieces [piece 0 1 0 2, piece 1 3 5 7]
private def warpG := Warp.pieces [piece 0 1 10 11, piece 2 3 20 21]

private def retimeA : Op TestId := .retime "a" (0, 1) (0, 2)
private def retimeB : Op TestId := .retime "b" (2, 3) (2, 5)

private def ordinalAnchor (refs : List TestId) (adjacent : Bool) (atVersion : Version) :
    Anchor TestId CoordTag :=
  .ordinal { refs := refs, adjacent := adjacent, atVersion := atVersion }

private def relativeAnchor (ref : TestId) (fromOffset toOffset : Coord) (atVersion : Version) :
    Anchor TestId CoordTag :=
  .relative { ref := ref, fromOffset := fromOffset, toOffset := toOffset, atVersion := atVersion }

private def metricValue (coord : CoordTag) (start stop : Coord) (atVersion : Version) :
    Anchor.Metric CoordTag :=
  { coord := coord, start := start, stop := stop, atVersion := atVersion }

private def metricAnchor (coord : CoordTag) (start stop : Coord) (atVersion : Version) :
    Anchor TestId CoordTag :=
  .metric (metricValue coord start stop atVersion)

private def hostSpan (id : TestId) : Option Interval :=
  if id = "host" then
    some ((10 : Coord), 20)
  else if id = "ignored-stop" then
    some ((10 : Coord), 5)
  else
    none

private def identityProvider : Transport.WarpProvider TestId CoordTag String :=
  fun coord _entry =>
    if coord == .ticks then .ok .identity else .error "unexpected coordinate tag"

private def singleProvider (warp : Warp) : Transport.WarpProvider TestId CoordTag String :=
  fun coord entry =>
    if coord != .ticks then
      .error "unexpected coordinate tag"
    else if entry.1 == 1 then
      .ok warp
    else
      .error s!"unexpected entry version {entry.1}"

private def pairProvider : Transport.WarpProvider TestId CoordTag String :=
  fun coord entry =>
    if coord != .ticks then
      .error "unexpected coordinate tag"
    else
      match entry.1 with
      | 1 => .ok warpA
      | 2 => .ok warpB
      | version => .error s!"unexpected entry version {version}"

private def rejectingProvider (reason : String) : Transport.WarpProvider TestId CoordTag String :=
  fun _coord _entry => .error reason

private def mustSpace (label : String) (result : Except (SpaceError TestId) (Space TestId)) :
    IO (Space TestId) :=
  match result with
  | .ok space => pure space
  | .error error =>
      throw (IO.Error.userError s!"fixture {label} failed\nspace error: {repr error}")

/-- 本套件用到的宿主回调（写入 conformance vector 的 `fixtures`）。 -/
def fixtures : List String :=
  [ "identityProvider"
  , "pairProvider"
  , "singleProvider:warpJ"
  , "singleProvider:warpG"
  , "rejectingProvider:ordinal provider called"
  , "rejectingProvider:relative provider called"
  , "rejectingProvider:unexpected provider call"
  , "rejectingProvider:provider must not be called"
  , "rejectingProvider:warp unavailable"
  , "hostSpan" ]

/-- 以名字查回宿主 provider；名字就是向量 `args` 的最后一个字段。 -/
private def providerOf (name : String) : Transport.WarpProvider TestId CoordTag String :=
  match name with
  | "identityProvider" => identityProvider
  | "pairProvider" => pairProvider
  | "singleProvider:warpJ" => singleProvider warpJ
  | "singleProvider:warpG" => singleProvider warpG
  | "rejectingProvider:ordinal provider called" => rejectingProvider "ordinal provider called"
  | "rejectingProvider:relative provider called" => rejectingProvider "relative provider called"
  | "rejectingProvider:unexpected provider call" => rejectingProvider "unexpected provider call"
  | "rejectingProvider:provider must not be called" => rejectingProvider "provider must not be called"
  | "rejectingProvider:warp unavailable" => rejectingProvider "warp unavailable"
  | _ => rejectingProvider s!"unknown provider fixture: {name}"

private def transportFn
    (t : Anchor TestId CoordTag × Space TestId × String) :
    Except (Transport.Error TestId String) (Transport.Result TestId CoordTag) :=
  Transport.transport t.1 t.2.1 (providerOf t.2.2)

private def noProviderFn
    (t : Anchor TestId CoordTag × Space TestId) :
    Except (Transport.Error TestId Unit) (Transport.Result TestId CoordTag) :=
  Transport.transportNoProvider t.1 t.2

private def foldWarpFn
    (t : CoordTag × Space TestId × Version × String) :
    Except (Transport.Error TestId String) Warp :=
  Transport.foldWarp t.1 t.2.1 t.2.2.1 (providerOf t.2.2.2)

private def applyOpStep (space : Space TestId) (op : Op TestId) :
    IO (Except (SpaceError TestId) (Space TestId)) :=
  step "NeumeCore.Space.applyOp" (space, op)
    (fun (space, op) => Space.applyOp space op)

private def applyBatchStep (space : Space TestId) (ops : List (Op TestId)) :
    IO (Except (SpaceError TestId) (Space TestId)) :=
  step "NeumeCore.Space.applyBatch" (space, ops)
    (fun (space, ops) => Space.applyBatch space ops)

private def truncateStep (space : Space TestId) (oldestLiveVersion : Version) :
    IO (Space TestId) :=
  step "NeumeCore.Space.truncate" (space, oldestLiveVersion)
    (fun (space, oldestLiveVersion) => Space.truncate space oldestLiveVersion)

private def memberStep (space : Space TestId) (id : TestId) : IO Bool :=
  step "NeumeCore.Space.member" (space, id) (fun (space, id) => Space.member space id)

/-- 新 Op/Space/Anchor/Transport 的可执行场景矩阵；任何 fixture 或检查失败都会立即终止。 -/
def run : IO Unit := do
  let ab ← mustSpace "ab" (Space.new ["a", "b"])
  let abc ← mustSpace "abc" (Space.new ["a", "b", "c"])
  let deletedA ← mustSpace "deleted-a" (Space.applyOp ab (.delete "a"))
  let deletedB ← mustSpace "deleted-b" (Space.applyOp ab (.delete "b"))
  let splitAB ← mustSpace "split-a" (Space.applyOp ab (.split "a" ["a", "a2"]))
  let mergedAB ← mustSpace "merge-ab" (Space.applyOp ab (.merge ["a", "b"] "a"))
  let insertedC ← mustSpace "insert-c" (Space.applyOp ab (.insert "c" (some "b")))
  let movedA ← mustSpace "move-a" (Space.applyOp ab (.move "a" (some "b")))
  let broken ← mustSpace "broken-adjacency" (Space.applyOp ab (.insert "x" (some "a")))
  let restored ← mustSpace "restored-adjacency"
    (Space.applyBatch ab [.insert "x" (some "a"), .move "x" (some "b")])
  let oneEntry ← mustSpace "one-entry" (Space.applyOp ab retimeA)
  let twoEntries ← mustSpace "two-entries" (Space.applyOp oneEntry retimeB)
  let truncated := Space.truncate twoEntries 1
  let batchOps : List (Op TestId) := [.insert "c" (some "b"), .move "a" (some "b")]
  let deletedThenInserted ← mustSpace "deleted-then-inserted"
    (Space.applyBatch ab [.delete "a", .insert "x" none])
  let malformedSplit : Space TestId := {
    ids := ["a"]
    version := 1
    log := [(1, [Op.split "a" []])]
    baseVersion := 0
    seen := ["a"]
  }

  -- Space：创世、六种 Op 的成功路径与封闭错误集。
  vec "SP01 genesis fields" "NeumeCore.Space.new" ["a", "b"]
    (fun (ids : List TestId) => Space.new ids)
    (.ok { ids := ["a", "b"], seen := ["a", "b"] })
  vec "SP02 duplicate genesis" "NeumeCore.Space.new" ["a", "a"]
    (fun (ids : List TestId) => Space.new ids) (.error .duplicateIds)
  let sSP03 ← applyOpStep ab (.insert "z" none)
  check "SP03 insert head" (sSP03.map (fun space => space.ids)) (.ok ["z", "a", "b"])
  let sSP04 ← applyOpStep ab (.insert "z" (some "a"))
  check "SP04 insert after" (sSP04.map (fun space => space.ids)) (.ok ["a", "z", "b"])
  vec "SP05 insert duplicate active" "NeumeCore.Space.applyOp"
    (ab, (.insert "a" none : Op TestId))
    (fun (space, op) => Space.applyOp space op) (.error (.duplicateId "a"))
  vec "SP06 insert unknown after" "NeumeCore.Space.applyOp"
    (ab, (.insert "z" (some "ghost") : Op TestId))
    (fun (space, op) => Space.applyOp space op) (.error (.unknownId "ghost"))
  let sSP07 ← applyOpStep ab (.delete "a")
  check "SP07 delete success" (sSP07.map (fun space => space.ids)) (.ok ["b"])
  vec "SP08 delete unknown" "NeumeCore.Space.applyOp" (ab, (.delete "ghost" : Op TestId))
    (fun (space, op) => Space.applyOp space op) (.error (.unknownId "ghost"))
  let spMember ← memberStep deletedA "a"
  check "SP09 deleted id remains seen but inactive" (deletedA.seen, spMember) (["a", "b"], false)
  vec "SP10 deleted id is never reused" "NeumeCore.Space.applyOp"
    (deletedA, (.insert "a" none : Op TestId))
    (fun (space, op) => Space.applyOp space op) (.error (.idReused "a"))
  let sSP11 ← applyOpStep ab (.split "a" ["a", "a2"])
  check "SP11 split success and tombstones"
    (sSP11.map (fun space => (space.ids, space.seen)))
    (.ok (["a", "a2", "b"], ["a", "b", "a2"]))
  vec "SP12 split unknown parent" "NeumeCore.Space.applyOp"
    (ab, (.split "ghost" ["ghost", "x"] : Op TestId))
    (fun (space, op) => Space.applyOp space op) (.error (.unknownId "ghost"))
  vec "SP13 split trivial" "NeumeCore.Space.applyOp" (ab, (.split "a" ["a"] : Op TestId))
    (fun (space, op) => Space.applyOp space op) (.error .splitTrivial)
  vec "SP14 split identity" "NeumeCore.Space.applyOp" (ab, (.split "a" ["x", "y"] : Op TestId))
    (fun (space, op) => Space.applyOp space op) (.error .splitIdentity)
  vec "SP15 split duplicate children" "NeumeCore.Space.applyOp"
    (ab, (.split "a" ["a", "x", "x"] : Op TestId))
    (fun (space, op) => Space.applyOp space op) (.error .splitDuplicateChildren)
  vec "SP16 split reused child" "NeumeCore.Space.applyOp"
    (ab, (.split "b" ["b", "a"] : Op TestId))
    (fun (space, op) => Space.applyOp space op) (.error (.idReused "a"))
  let sSP17 ← applyOpStep ab (.merge ["a", "b"] "a")
  check "SP17 merge success preserves seen"
    (sSP17.map (fun space => (space.ids, space.seen))) (.ok (["a"], ["a", "b"]))
  vec "SP18 merge trivial" "NeumeCore.Space.applyOp" (ab, (.merge ["a"] "a" : Op TestId))
    (fun (space, op) => Space.applyOp space op) (.error .mergeTrivial)
  vec "SP19 merge into must be head" "NeumeCore.Space.applyOp"
    (ab, (.merge ["a", "b"] "b" : Op TestId))
    (fun (space, op) => Space.applyOp space op) (.error .mergeInto)
  vec "SP20 merge duplicate ids" "NeumeCore.Space.applyOp"
    (ab, (.merge ["a", "a"] "a" : Op TestId))
    (fun (space, op) => Space.applyOp space op) (.error .mergeDuplicateIds)
  vec "SP21 merge unknown id" "NeumeCore.Space.applyOp"
    (ab, (.merge ["a", "ghost"] "a" : Op TestId))
    (fun (space, op) => Space.applyOp space op) (.error (.unknownId "ghost"))
  vec "SP22 merge non-adjacent" "NeumeCore.Space.applyOp"
    (abc, (.merge ["a", "c"] "a" : Op TestId))
    (fun (space, op) => Space.applyOp space op) (.error .mergeNotAdjacent)
  let sSP23 ← applyOpStep ab (.move "b" none)
  check "SP23 move head" (sSP23.map (fun space => space.ids)) (.ok ["b", "a"])
  let sSP24 ← applyOpStep ab (.move "a" (some "b"))
  check "SP24 move after" (sSP24.map (fun space => space.ids)) (.ok ["b", "a"])
  vec "SP25 move unknown id" "NeumeCore.Space.applyOp" (ab, (.move "ghost" none : Op TestId))
    (fun (space, op) => Space.applyOp space op) (.error (.unknownId "ghost"))
  vec "SP26 move self" "NeumeCore.Space.applyOp" (ab, (.move "a" (some "a") : Op TestId))
    (fun (space, op) => Space.applyOp space op) (.error .moveSelf)
  vec "SP27 move unknown after" "NeumeCore.Space.applyOp"
    (ab, (.move "a" (some "ghost") : Op TestId))
    (fun (space, op) => Space.applyOp space op) (.error (.unknownId "ghost"))
  let sSP28 ← applyOpStep ab retimeA
  check "SP28 retime preserves identity and bumps version"
    (sSP28.map (fun space => (space.ids, space.version, space.seen)))
    (.ok (["a", "b"], 1, ["a", "b"]))
  vec "SP29 retime unknown id" "NeumeCore.Space.applyOp"
    (ab, (.retime "ghost" (0, 1) (0, 2) : Op TestId))
    (fun (space, op) => Space.applyOp space op) (.error (.unknownId "ghost"))
  vec "SP30 retime invalid old span" "NeumeCore.Space.applyOp"
    (ab, (.retime "a" (0, 0) (0, 2) : Op TestId))
    (fun (space, op) => Space.applyOp space op) (.error .invalidSpan)
  vec "SP31 retime invalid new span" "NeumeCore.Space.applyOp"
    (ab, (.retime "a" (0, 1) (2, 0) : Op TestId))
    (fun (space, op) => Space.applyOp space op) (.error .invalidSpan)
  vec "SP32 empty batch is exact identity" "NeumeCore.Space.applyBatch"
    (ab, ([] : List (Op TestId)))
    (fun (space, ops) => Space.applyBatch space ops) (.ok ab)
  vec "SP33 atomic batch exposes failing op" "NeumeCore.Space.applyBatch"
    (ab, ([.insert "c" (some "b"), .delete "ghost"] : List (Op TestId)))
    (fun (space, ops) => Space.applyBatch space ops) (.error (.unknownId "ghost"))
  let sSP34 ← applyOpStep ab (.insert "c" (some "a"))
  check "SP34 failed batch leaves original usable and uncommitted"
    (sSP34.map (fun space => (space.ids, space.version, space.log.length)))
    (.ok (["a", "c", "b"], 1, 1))
  let sSP35 ← applyBatchStep ab batchOps
  match sSP35 with
  | .error e => throw (IO.Error.userError s!"SP35 unexpected error: {repr e}")
  | .ok space =>
      check "SP35 nonempty batch has one version and one raw log entry"
        (space.ids, space.version, space.log) (["b", "a", "c"], 1, [(1, batchOps)])
  vec "SP36 logFrom returns oldest first" "NeumeCore.Space.logFrom" (twoEntries, 0)
    (fun (space, fromVersion) => Space.logFrom space fromVersion)
    (.ok [(1, [retimeA]), (2, [retimeB])])
  vec "SP37 logFrom future version" "NeumeCore.Space.logFrom" (twoEntries, 3)
    (fun (space, fromVersion) => Space.logFrom space fromVersion) (.error (.futureVersion 3))
  vec "SP38 truncate keeps only entries above horizon" "NeumeCore.Space.logFrom" (truncated, 1)
    (fun (space, fromVersion) => Space.logFrom space fromVersion) (.ok [(2, [retimeB])])
  vec "SP39 logFrom truncated" "NeumeCore.Space.logFrom" (truncated, 0)
    (fun (space, fromVersion) => Space.logFrom space fromVersion) (.error .logTruncated)
  vec "SP40 future error precedes truncated" "NeumeCore.Space.logFrom" (truncated, 3)
    (fun (space, fromVersion) => Space.logFrom space fromVersion) (.error (.futureVersion 3))
  let aboveHead ← truncateStep twoEntries 99
  let belowBase ← truncateStep truncated 0
  check "SP41 truncate clamps to head and existing base"
    ((aboveHead.baseVersion, aboveHead.log.length), (belowBase.baseVersion, belowBase.log.length))
    ((2, 0), (1, 1))

  -- Anchor.project：偏移是绝对量，宿主 stop 不参与，只有投影区间倒置才失败。
  vec "PR01 project normal" "NeumeCore.Anchor.project"
    (({ ref := "host", fromOffset := 1, toOffset := 3, atVersion := 4 } : Anchor.Relative TestId),
      CoordTag.ticks)
    (fun (anchor, coord) => Anchor.project anchor coord hostSpan)
    (.ok (metricValue .ticks 11 13 4))
  vec "PR02 project negative offsets" "NeumeCore.Anchor.project"
    (({ ref := "host", fromOffset := -3, toOffset := -1 } : Anchor.Relative TestId),
      CoordTag.ticks)
    (fun (anchor, coord) => Anchor.project anchor coord hostSpan)
    (.ok (metricValue .ticks 7 9 0))
  vec "PR03 project beyond host stop" "NeumeCore.Anchor.project"
    (({ ref := "host", fromOffset := 15, toOffset := 20 } : Anchor.Relative TestId),
      CoordTag.frames)
    (fun (anchor, coord) => Anchor.project anchor coord hostSpan)
    (.ok (metricValue .frames 25 30 0))
  vec "PR04 project point interval" "NeumeCore.Anchor.project"
    (({ ref := "host", fromOffset := 2, toOffset := 2 } : Anchor.Relative TestId),
      CoordTag.ticks)
    (fun (anchor, coord) => Anchor.project anchor coord hostSpan)
    (.ok (metricValue .ticks 12 12 0))
  vec "PR05 project inverted offsets" "NeumeCore.Anchor.project"
    (({ ref := "host", fromOffset := 3, toOffset := 2 } : Anchor.Relative TestId),
      CoordTag.ticks)
    (fun (anchor, coord) => Anchor.project anchor coord hostSpan) (.error .invalidInterval)
  vec "PR06 project unknown host" "NeumeCore.Anchor.project"
    (({ ref := "ghost", fromOffset := 0, toOffset := 1 } : Anchor.Relative TestId),
      CoordTag.ticks)
    (fun (anchor, coord) => Anchor.project anchor coord hostSpan) (.error (.unknownId "ghost"))
  vec "PR07 project ignores host stop and preserves version" "NeumeCore.Anchor.project"
    (({ ref := "ignored-stop", fromOffset := 0, toOffset := 1, atVersion := 9 } :
        Anchor.Relative TestId), CoordTag.ticks)
    (fun (anchor, coord) => Anchor.project anchor coord hostSpan)
    (.ok (metricValue .ticks 10 11 9))

  -- Ordinal：refs 合取存活，身份只沿日志重写，adjacent 在 head 判定。
  vec "OR01 current version needs no entries" "NeumeCore.Transport.transport"
    (ordinalAnchor ["a", "b"] false 2, twoEntries, "rejectingProvider:ordinal provider called")
    transportFn (.ok (.ok (ordinalAnchor ["a", "b"] false 2)))
  vec "OR02 delete host is terminal" "NeumeCore.Transport.transport"
    (ordinalAnchor ["a"] false 0, deletedA, "rejectingProvider:ordinal provider called")
    transportFn (.ok (.undefined (.deleted "a")))
  vec "OR03 refs are conjunctive" "NeumeCore.Transport.transport"
    (ordinalAnchor ["a", "b"] false 0, deletedB, "rejectingProvider:ordinal provider called")
    transportFn (.ok (.undefined (.deleted "b")))
  vec "OR04 late-born insert ref is caller error" "NeumeCore.Transport.transport"
    (ordinalAnchor ["c"] false 0, insertedC, "rejectingProvider:ordinal provider called")
    transportFn (.error (.unknownRef "c"))
  vec "OR05 late-born split child is caller error" "NeumeCore.Transport.transport"
    (ordinalAnchor ["a2"] false 0, splitAB, "rejectingProvider:ordinal provider called")
    transportFn (.error (.unknownRef "a2"))
  vec "OR06 split first child continues identity" "NeumeCore.Transport.transport"
    (ordinalAnchor ["a"] false 0, splitAB, "rejectingProvider:ordinal provider called")
    transportFn (.ok (.ok (ordinalAnchor ["a"] false 1)))
  vec "OR07 plain merge deduplicates refs" "NeumeCore.Transport.transport"
    (ordinalAnchor ["a", "b"] false 0, mergedAB, "rejectingProvider:ordinal provider called")
    transportFn (.ok (.ok (ordinalAnchor ["a"] false 1)))
  vec "OR08 adjacent merge destroys boundary" "NeumeCore.Transport.transport"
    (ordinalAnchor ["a", "b"] true 0, mergedAB, "rejectingProvider:ordinal provider called")
    transportFn (.ok (.undefined .boundaryMerged))
  vec "OR09 head adjacency broken" "NeumeCore.Transport.transport"
    (ordinalAnchor ["a", "b"] true 0, broken, "rejectingProvider:ordinal provider called")
    transportFn (.ok (.undefined .adjacencyBroken))
  vec "OR10 mid-log adjacency break restored by head" "NeumeCore.Transport.transport"
    (ordinalAnchor ["a", "b"] true 0, restored, "rejectingProvider:ordinal provider called")
    transportFn (.ok (.ok (ordinalAnchor ["a", "b"] true 1)))
  vec "OR11 unknown head ref" "NeumeCore.Transport.transport"
    (ordinalAnchor ["ghost"] false 0, ab, "rejectingProvider:ordinal provider called")
    transportFn (.error (.unknownRef "ghost"))
  vec "OR12 atVersion advances over identity-preserving entries" "NeumeCore.Transport.transport"
    (ordinalAnchor ["a", "b"] false 0, twoEntries, "rejectingProvider:ordinal provider called")
    transportFn (.ok (.ok (ordinalAnchor ["a", "b"] false 2)))
  vec "OR13 future version" "NeumeCore.Transport.transport"
    (ordinalAnchor ["a"] false 3, twoEntries, "rejectingProvider:ordinal provider called")
    transportFn (.error (.futureVersion 3))
  vec "OR14 truncated log" "NeumeCore.Transport.transport"
    (ordinalAnchor ["a"] false 0, truncated, "rejectingProvider:ordinal provider called")
    transportFn (.error .logTruncated)
  vec "OR15 adjacency ignores written ref order" "NeumeCore.Transport.transport"
    (ordinalAnchor ["b", "a"] true 0, ab, "rejectingProvider:ordinal provider called")
    transportFn (.ok (.ok (ordinalAnchor ["b", "a"] true 0)))
  vec "OR16 unrelated delete leaves refs intact" "NeumeCore.Transport.transport"
    (ordinalAnchor ["b"] false 0, deletedA, "rejectingProvider:ordinal provider called")
    transportFn (.ok (.ok (ordinalAnchor ["b"] false 1)))
  vec "OR17 noProvider transports ordinal" "NeumeCore.Transport.transportNoProvider"
    (ordinalAnchor ["a", "b"] false 0, twoEntries)
    noProviderFn (.ok (.ok (ordinalAnchor ["a", "b"] false 2)))
  vec "OR18 empty refs survive at a valid head" "NeumeCore.Transport.transportNoProvider"
    (ordinalAnchor [] false 0, ab)
    noProviderFn (.ok (.ok (ordinalAnchor [] false 0)))
  vec "OR19 plain duplicate refs are preserved" "NeumeCore.Transport.transportNoProvider"
    (ordinalAnchor ["a", "a"] false 0, ab)
    noProviderFn (.ok (.ok (ordinalAnchor ["a", "a"] false 0)))
  vec "OR20 adjacent duplicate refs are not consecutive" "NeumeCore.Transport.transportNoProvider"
    (ordinalAnchor ["a", "a"] true 0, ab)
    noProviderFn (.ok (.undefined .adjacencyBroken))
  vec "OR21 malformed empty split is invalidLog" "NeumeCore.Transport.transportNoProvider"
    (ordinalAnchor ["a"] false 0, malformedSplit)
    noProviderFn (.error .invalidLog)
  vec "OR22 terminal delete short-circuits later late birth" "NeumeCore.Transport.transportNoProvider"
    (ordinalAnchor ["a", "x"] false 0, deletedThenInserted)
    noProviderFn (.ok (.undefined (.deleted "a")))

  -- Relative：只运输宿主身份，不重投影、不缩放、不校验偏移区间。
  vec "RL01 relative host delete" "NeumeCore.Transport.transport"
    (relativeAnchor "a" (-1) 2 0, deletedA, "rejectingProvider:relative provider called")
    transportFn (.ok (.undefined (.deleted "a")))
  vec "RL02 relative host split" "NeumeCore.Transport.transport"
    (relativeAnchor "a" (-1) 2 0, splitAB, "rejectingProvider:relative provider called")
    transportFn (.ok (.ok (relativeAnchor "a" (-1) 2 1)))
  vec "RL03 relative host merge remaps ref" "NeumeCore.Transport.transport"
    (relativeAnchor "b" (-1) 2 0, mergedAB, "rejectingProvider:relative provider called")
    transportFn (.ok (.ok (relativeAnchor "a" (-1) 2 1)))
  vec "RL04 relative host move preserves offsets" "NeumeCore.Transport.transport"
    (relativeAnchor "a" (q 1 2) (q 3 2) 0, movedA,
      "rejectingProvider:relative provider called")
    transportFn (.ok (.ok (relativeAnchor "a" (q 1 2) (q 3 2) 1)))
  vec "RL05 relative host retime preserves offsets" "NeumeCore.Transport.transport"
    (relativeAnchor "a" (-2) 7 0, oneEntry, "rejectingProvider:relative provider called")
    transportFn (.ok (.ok (relativeAnchor "a" (-2) 7 1)))
  vec "RL06 inverted offsets still transport" "NeumeCore.Transport.transport"
    (relativeAnchor "a" 2 1 0, ab, "rejectingProvider:relative provider called")
    transportFn (.ok (.ok (relativeAnchor "a" 2 1 0)))
  vec "RL07 relative never invokes provider" "NeumeCore.Transport.transport"
    (relativeAnchor "a" 0 1 0, oneEntry,
      "rejectingProvider:provider must not be called")
    transportFn (.ok (.ok (relativeAnchor "a" 0 1 1)))
  vec "RL08 noProvider transports relative" "NeumeCore.Transport.transportNoProvider"
    (relativeAnchor "a" (-1) 2 0, oneEntry)
    noProviderFn (.ok (.ok (relativeAnchor "a" (-1) 2 1)))

  -- Metric：Warp fold 与区间覆盖矩阵；provider 错误和调用方错误均显式暴露。
  vec "TM01 identity with no entries" "NeumeCore.Transport.transport"
    (metricAnchor .ticks 1 2 0, ab, "rejectingProvider:unexpected provider call")
    transportFn (.ok (.ok (metricAnchor .ticks 1 2 0)))
  vec "TM02 identity provider over entries" "NeumeCore.Transport.transport"
    (metricAnchor .ticks 1 2 0, twoEntries, "identityProvider")
    transportFn (.ok (.ok (metricAnchor .ticks 1 2 2)))
  vec "TM03 single warp full coverage" "NeumeCore.Transport.transport"
    (metricAnchor .ticks 0 3 0, oneEntry, "singleProvider:warpJ")
    transportFn (.ok (.ok (metricAnchor .ticks 0 7 1)))
  vec "TM04 two warps fold oldest first" "NeumeCore.Transport.foldWarp"
    (CoordTag.ticks, twoEntries, 0, "pairProvider")
    foldWarpFn (.ok (Warp.compose warpB warpA))
  vec "TM05 metric agrees with composed foldWarp" "NeumeCore.Transport.transport"
    (metricAnchor .ticks (q 3 2) (q 3 2) 0, twoEntries, "pairProvider")
    transportFn (.ok (.ok (metricAnchor .ticks 12 12 2)))
  -- A→B 的有效定义域交集是 [1,2]；起点落在外层段起点，因此像为 10 而非点 3/2 的像 12。
  vec "TM05B nonpoint interval follows both warps" "NeumeCore.Transport.transport"
    (metricAnchor .ticks 1 2 0, twoEntries, "pairProvider")
    transportFn (.ok (.ok (metricAnchor .ticks 10 14 2)))
  vec "TM06 partial coverage clips with lost interval" "NeumeCore.Transport.transport"
    (metricAnchor .ticks 0 3 0, oneEntry, "singleProvider:warpG")
    transportFn (.ok (.clip [metricValue .ticks 10 11 1, metricValue .ticks 20 21 1]
      [((1 : Coord), 2)]))
  vec "TM07 no coverage is outsideWarp" "NeumeCore.Transport.transport"
    (metricAnchor .ticks 1 2 0, oneEntry, "singleProvider:warpG")
    transportFn (.ok (.undefined .outsideWarp))
  vec "TM08 nonpoint shared endpoint uses arriving piece" "NeumeCore.Transport.transport"
    (metricAnchor .ticks 1 3 0, oneEntry, "singleProvider:warpJ")
    transportFn (.ok (.ok (metricAnchor .ticks 5 7 1)))
  vec "TM09 point shared endpoint uses first piece" "NeumeCore.Transport.transport"
    (metricAnchor .ticks 1 1 0, oneEntry, "singleProvider:warpJ")
    transportFn (.ok (.ok (metricAnchor .ticks 2 2 1)))
  vec "TM10 provider error is surfaced" "NeumeCore.Transport.transport"
    (metricAnchor .ticks 0 1 0, oneEntry, "rejectingProvider:warp unavailable")
    transportFn (.error (.provider "warp unavailable"))
  vec "TM11 invalid interval precedes provider" "NeumeCore.Transport.transport"
    (metricAnchor .ticks 2 1 0, oneEntry, "rejectingProvider:provider must not be called")
    transportFn (.error .invalidInterval)
  vec "TM12 metric future version" "NeumeCore.Transport.transport"
    (metricAnchor .ticks 0 1 3, twoEntries, "pairProvider")
    transportFn (.error (.futureVersion 3))
  vec "TM13 metric truncated log" "NeumeCore.Transport.transport"
    (metricAnchor .ticks 0 1 0, truncated, "identityProvider")
    transportFn (.error .logTruncated)
  vec "TM14 noProvider precedes future version" "NeumeCore.Transport.transportNoProvider"
    (metricAnchor .ticks 0 1 3, twoEntries)
    noProviderFn (.error .warpProviderRequired)
  vec "TM15 noProvider precedes invalid interval and truncation"
    "NeumeCore.Transport.transportNoProvider" (metricAnchor .ticks 2 1 0, truncated)
    noProviderFn (.error .warpProviderRequired)
  vec "TM16 fold fromVersion skips older entries" "NeumeCore.Transport.foldWarp"
    (CoordTag.ticks, twoEntries, 1, "pairProvider")
    foldWarpFn (.ok warpB)

  IO.println s!"All {← suiteCount} NeumeCore temporal checks passed."

end NeumeCore.TemporalChecks

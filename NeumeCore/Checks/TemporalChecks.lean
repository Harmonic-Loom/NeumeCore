import NeumeCore.Temporal.Transport

open NeumeCore

set_option autoImplicit false

namespace NeumeCore.TemporalChecks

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

private def check {α : Type} [Repr α] [DecidableEq α]
    (name : String) (actual expected : α) : IO Unit := do
  if actual = expected then
    IO.println s!"✓ {name}"
  else
    throw (IO.Error.userError s!"{name}\nexpected: {repr expected}\nactual:   {repr actual}")

private def checkExcept {ε α : Type} [Repr ε] [Repr α] [DecidableEq ε] [DecidableEq α]
    (name : String) (actual expected : Except ε α) : IO Unit := do
  let equal := match actual, expected with
    | .ok a, .ok b => decide (a = b)
    | .error e, .error f => decide (e = f)
    | _, _ => false
  if equal then
    IO.println s!"✓ {name}"
  else
    throw (IO.Error.userError s!"{name}\nexpected: {repr expected}\nactual:   {repr actual}")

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
  let batch ← mustSpace "batch" (Space.applyBatch ab batchOps)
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
  checkExcept "SP01 genesis fields" (Space.new ["a", "b"])
    (.ok { ids := ["a", "b"], seen := ["a", "b"] })
  checkExcept "SP02 duplicate genesis" (Space.new ["a", "a"]) (.error .duplicateIds)
  checkExcept "SP03 insert head"
    ((Space.applyOp ab (.insert "z" none)).map (fun space => space.ids))
    (.ok ["z", "a", "b"])
  checkExcept "SP04 insert after"
    ((Space.applyOp ab (.insert "z" (some "a"))).map (fun space => space.ids))
    (.ok ["a", "z", "b"])
  checkExcept "SP05 insert duplicate active"
    (Space.applyOp ab (.insert "a" none)) (.error (.duplicateId "a"))
  checkExcept "SP06 insert unknown after"
    (Space.applyOp ab (.insert "z" (some "ghost"))) (.error (.unknownId "ghost"))
  checkExcept "SP07 delete success"
    ((Space.applyOp ab (.delete "a")).map (fun space => space.ids)) (.ok ["b"])
  checkExcept "SP08 delete unknown"
    (Space.applyOp ab (.delete "ghost")) (.error (.unknownId "ghost"))
  check "SP09 deleted id remains seen but inactive"
    (deletedA.seen, Space.member deletedA "a") (["a", "b"], false)
  checkExcept "SP10 deleted id is never reused"
    (Space.applyOp deletedA (.insert "a" none)) (.error (.idReused "a"))
  checkExcept "SP11 split success and tombstones"
    ((Space.applyOp ab (.split "a" ["a", "a2"])).map (fun space => (space.ids, space.seen)))
    (.ok (["a", "a2", "b"], ["a", "b", "a2"]))
  checkExcept "SP12 split unknown parent"
    (Space.applyOp ab (.split "ghost" ["ghost", "x"])) (.error (.unknownId "ghost"))
  checkExcept "SP13 split trivial"
    (Space.applyOp ab (.split "a" ["a"])) (.error .splitTrivial)
  checkExcept "SP14 split identity"
    (Space.applyOp ab (.split "a" ["x", "y"])) (.error .splitIdentity)
  checkExcept "SP15 split duplicate children"
    (Space.applyOp ab (.split "a" ["a", "x", "x"])) (.error .splitDuplicateChildren)
  checkExcept "SP16 split reused child"
    (Space.applyOp ab (.split "b" ["b", "a"])) (.error (.idReused "a"))
  checkExcept "SP17 merge success preserves seen"
    ((Space.applyOp ab (.merge ["a", "b"] "a")).map (fun space => (space.ids, space.seen)))
    (.ok (["a"], ["a", "b"]))
  checkExcept "SP18 merge trivial"
    (Space.applyOp ab (.merge ["a"] "a")) (.error .mergeTrivial)
  checkExcept "SP19 merge into must be head"
    (Space.applyOp ab (.merge ["a", "b"] "b")) (.error .mergeInto)
  checkExcept "SP20 merge duplicate ids"
    (Space.applyOp ab (.merge ["a", "a"] "a")) (.error .mergeDuplicateIds)
  checkExcept "SP21 merge unknown id"
    (Space.applyOp ab (.merge ["a", "ghost"] "a")) (.error (.unknownId "ghost"))
  checkExcept "SP22 merge non-adjacent"
    (Space.applyOp abc (.merge ["a", "c"] "a")) (.error .mergeNotAdjacent)
  checkExcept "SP23 move head"
    ((Space.applyOp ab (.move "b" none)).map (fun space => space.ids)) (.ok ["b", "a"])
  checkExcept "SP24 move after"
    ((Space.applyOp ab (.move "a" (some "b"))).map (fun space => space.ids)) (.ok ["b", "a"])
  checkExcept "SP25 move unknown id"
    (Space.applyOp ab (.move "ghost" none)) (.error (.unknownId "ghost"))
  checkExcept "SP26 move self"
    (Space.applyOp ab (.move "a" (some "a"))) (.error .moveSelf)
  checkExcept "SP27 move unknown after"
    (Space.applyOp ab (.move "a" (some "ghost"))) (.error (.unknownId "ghost"))
  checkExcept "SP28 retime preserves identity and bumps version"
    ((Space.applyOp ab retimeA).map (fun space => (space.ids, space.version, space.seen)))
    (.ok (["a", "b"], 1, ["a", "b"]))
  checkExcept "SP29 retime unknown id"
    (Space.applyOp ab (.retime "ghost" (0, 1) (0, 2))) (.error (.unknownId "ghost"))
  checkExcept "SP30 retime invalid old span"
    (Space.applyOp ab (.retime "a" (0, 0) (0, 2))) (.error .invalidSpan)
  checkExcept "SP31 retime invalid new span"
    (Space.applyOp ab (.retime "a" (0, 1) (2, 0))) (.error .invalidSpan)
  checkExcept "SP32 empty batch is exact identity" (Space.applyBatch ab []) (.ok ab)
  checkExcept "SP33 atomic batch exposes failing op"
    (Space.applyBatch ab [.insert "c" (some "b"), .delete "ghost"])
    (.error (.unknownId "ghost"))
  checkExcept "SP34 failed batch leaves original usable and uncommitted"
    ((Space.applyOp ab (.insert "c" (some "a"))).map
      (fun space => (space.ids, space.version, space.log.length)))
    (.ok (["a", "c", "b"], 1, 1))
  check "SP35 nonempty batch has one version and one raw log entry"
    (batch.ids, batch.version, batch.log) (["b", "a", "c"], 1, [(1, batchOps)])
  checkExcept "SP36 logFrom returns oldest first" (Space.logFrom twoEntries 0)
    (.ok [(1, [retimeA]), (2, [retimeB])])
  checkExcept "SP37 logFrom future version" (Space.logFrom twoEntries 3)
    (.error (.futureVersion 3))
  checkExcept "SP38 truncate keeps only entries above horizon"
    (Space.logFrom truncated 1) (.ok [(2, [retimeB])])
  checkExcept "SP39 logFrom truncated" (Space.logFrom truncated 0) (.error .logTruncated)
  checkExcept "SP40 future error precedes truncated" (Space.logFrom truncated 3)
    (.error (.futureVersion 3))
  let aboveHead := Space.truncate twoEntries 99
  let belowBase := Space.truncate truncated 0
  check "SP41 truncate clamps to head and existing base"
    ((aboveHead.baseVersion, aboveHead.log.length), (belowBase.baseVersion, belowBase.log.length))
    ((2, 0), (1, 1))

  -- Anchor.project：偏移是绝对量，宿主 stop 不参与，只有投影区间倒置才失败。
  checkExcept "PR01 project normal"
    (Anchor.project { ref := "host", fromOffset := 1, toOffset := 3, atVersion := 4 }
      .ticks hostSpan)
    (.ok (metricValue .ticks 11 13 4))
  checkExcept "PR02 project negative offsets"
    (Anchor.project { ref := "host", fromOffset := -3, toOffset := -1 } .ticks hostSpan)
    (.ok (metricValue .ticks 7 9 0))
  checkExcept "PR03 project beyond host stop"
    (Anchor.project { ref := "host", fromOffset := 15, toOffset := 20 } .frames hostSpan)
    (.ok (metricValue .frames 25 30 0))
  checkExcept "PR04 project point interval"
    (Anchor.project { ref := "host", fromOffset := 2, toOffset := 2 } .ticks hostSpan)
    (.ok (metricValue .ticks 12 12 0))
  checkExcept "PR05 project inverted offsets"
    (Anchor.project { ref := "host", fromOffset := 3, toOffset := 2 } CoordTag.ticks hostSpan)
    (.error .invalidInterval)
  checkExcept "PR06 project unknown host"
    (Anchor.project { ref := "ghost", fromOffset := 0, toOffset := 1 } CoordTag.ticks hostSpan)
    (.error (.unknownId "ghost"))
  checkExcept "PR07 project ignores host stop and preserves version"
    (Anchor.project { ref := "ignored-stop", fromOffset := 0, toOffset := 1, atVersion := 9 }
      .ticks hostSpan)
    (.ok (metricValue .ticks 10 11 9))

  -- Ordinal：refs 合取存活，身份只沿日志重写，adjacent 在 head 判定。
  checkExcept "OR01 current version needs no entries"
    (Transport.transport (ordinalAnchor ["a", "b"] false 2) twoEntries
      (rejectingProvider "ordinal provider called"))
    (.ok (.ok (ordinalAnchor ["a", "b"] false 2)))
  checkExcept "OR02 delete host is terminal"
    (Transport.transport (ordinalAnchor ["a"] false 0) deletedA
      (rejectingProvider "ordinal provider called"))
    (.ok (.undefined (.deleted "a")))
  checkExcept "OR03 refs are conjunctive"
    (Transport.transport (ordinalAnchor ["a", "b"] false 0) deletedB
      (rejectingProvider "ordinal provider called"))
    (.ok (.undefined (.deleted "b")))
  checkExcept "OR04 late-born insert ref is caller error"
    (Transport.transport (ordinalAnchor ["c"] false 0) insertedC
      (rejectingProvider "ordinal provider called"))
    (.error (.unknownRef "c"))
  checkExcept "OR05 late-born split child is caller error"
    (Transport.transport (ordinalAnchor ["a2"] false 0) splitAB
      (rejectingProvider "ordinal provider called"))
    (.error (.unknownRef "a2"))
  checkExcept "OR06 split first child continues identity"
    (Transport.transport (ordinalAnchor ["a"] false 0) splitAB
      (rejectingProvider "ordinal provider called"))
    (.ok (.ok (ordinalAnchor ["a"] false 1)))
  checkExcept "OR07 plain merge deduplicates refs"
    (Transport.transport (ordinalAnchor ["a", "b"] false 0) mergedAB
      (rejectingProvider "ordinal provider called"))
    (.ok (.ok (ordinalAnchor ["a"] false 1)))
  checkExcept "OR08 adjacent merge destroys boundary"
    (Transport.transport (ordinalAnchor ["a", "b"] true 0) mergedAB
      (rejectingProvider "ordinal provider called"))
    (.ok (.undefined .boundaryMerged))
  checkExcept "OR09 head adjacency broken"
    (Transport.transport (ordinalAnchor ["a", "b"] true 0) broken
      (rejectingProvider "ordinal provider called"))
    (.ok (.undefined .adjacencyBroken))
  checkExcept "OR10 mid-log adjacency break restored by head"
    (Transport.transport (ordinalAnchor ["a", "b"] true 0) restored
      (rejectingProvider "ordinal provider called"))
    (.ok (.ok (ordinalAnchor ["a", "b"] true 1)))
  checkExcept "OR11 unknown head ref"
    (Transport.transport (ordinalAnchor ["ghost"] false 0) ab
      (rejectingProvider "ordinal provider called"))
    (.error (.unknownRef "ghost"))
  checkExcept "OR12 atVersion advances over identity-preserving entries"
    (Transport.transport (ordinalAnchor ["a", "b"] false 0) twoEntries
      (rejectingProvider "ordinal provider called"))
    (.ok (.ok (ordinalAnchor ["a", "b"] false 2)))
  checkExcept "OR13 future version"
    (Transport.transport (ordinalAnchor ["a"] false 3) twoEntries
      (rejectingProvider "ordinal provider called"))
    (.error (.futureVersion 3))
  checkExcept "OR14 truncated log"
    (Transport.transport (ordinalAnchor ["a"] false 0) truncated
      (rejectingProvider "ordinal provider called"))
    (.error .logTruncated)
  checkExcept "OR15 adjacency ignores written ref order"
    (Transport.transport (ordinalAnchor ["b", "a"] true 0) ab
      (rejectingProvider "ordinal provider called"))
    (.ok (.ok (ordinalAnchor ["b", "a"] true 0)))
  checkExcept "OR16 unrelated delete leaves refs intact"
    (Transport.transport (ordinalAnchor ["b"] false 0) deletedA
      (rejectingProvider "ordinal provider called"))
    (.ok (.ok (ordinalAnchor ["b"] false 1)))
  checkExcept "OR17 noProvider transports ordinal"
    (Transport.transportNoProvider (ordinalAnchor ["a", "b"] false 0) twoEntries)
    (.ok (.ok (ordinalAnchor ["a", "b"] false 2)))
  checkExcept "OR18 empty refs survive at a valid head"
    (Transport.transportNoProvider (ordinalAnchor [] false 0) ab)
    (.ok (.ok (ordinalAnchor [] false 0)))
  checkExcept "OR19 plain duplicate refs are preserved"
    (Transport.transportNoProvider (ordinalAnchor ["a", "a"] false 0) ab)
    (.ok (.ok (ordinalAnchor ["a", "a"] false 0)))
  checkExcept "OR20 adjacent duplicate refs are not consecutive"
    (Transport.transportNoProvider (ordinalAnchor ["a", "a"] true 0) ab)
    (.ok (.undefined .adjacencyBroken))
  checkExcept "OR21 malformed empty split is invalidLog"
    (Transport.transportNoProvider (ordinalAnchor ["a"] false 0) malformedSplit)
    (.error .invalidLog)
  checkExcept "OR22 terminal delete short-circuits later late birth"
    (Transport.transportNoProvider (ordinalAnchor ["a", "x"] false 0) deletedThenInserted)
    (.ok (.undefined (.deleted "a")))

  -- Relative：只运输宿主身份，不重投影、不缩放、不校验偏移区间。
  checkExcept "RL01 relative host delete"
    (Transport.transport (relativeAnchor "a" (-1) 2 0) deletedA
      (rejectingProvider "relative provider called"))
    (.ok (.undefined (.deleted "a")))
  checkExcept "RL02 relative host split"
    (Transport.transport (relativeAnchor "a" (-1) 2 0) splitAB
      (rejectingProvider "relative provider called"))
    (.ok (.ok (relativeAnchor "a" (-1) 2 1)))
  checkExcept "RL03 relative host merge remaps ref"
    (Transport.transport (relativeAnchor "b" (-1) 2 0) mergedAB
      (rejectingProvider "relative provider called"))
    (.ok (.ok (relativeAnchor "a" (-1) 2 1)))
  checkExcept "RL04 relative host move preserves offsets"
    (Transport.transport (relativeAnchor "a" (q 1 2) (q 3 2) 0) movedA
      (rejectingProvider "relative provider called"))
    (.ok (.ok (relativeAnchor "a" (q 1 2) (q 3 2) 1)))
  checkExcept "RL05 relative host retime preserves offsets"
    (Transport.transport (relativeAnchor "a" (-2) 7 0) oneEntry
      (rejectingProvider "relative provider called"))
    (.ok (.ok (relativeAnchor "a" (-2) 7 1)))
  checkExcept "RL06 inverted offsets still transport"
    (Transport.transport (relativeAnchor "a" 2 1 0) ab
      (rejectingProvider "relative provider called"))
    (.ok (.ok (relativeAnchor "a" 2 1 0)))
  checkExcept "RL07 relative never invokes provider"
    (Transport.transport (relativeAnchor "a" 0 1 0) oneEntry
      (rejectingProvider "provider must not be called"))
    (.ok (.ok (relativeAnchor "a" 0 1 1)))
  checkExcept "RL08 noProvider transports relative"
    (Transport.transportNoProvider (relativeAnchor "a" (-1) 2 0) oneEntry)
    (.ok (.ok (relativeAnchor "a" (-1) 2 1)))

  -- Metric：Warp fold 与区间覆盖矩阵；provider 错误和调用方错误均显式暴露。
  checkExcept "TM01 identity with no entries"
    (Transport.transport (metricAnchor .ticks 1 2 0) ab
      (rejectingProvider "unexpected provider call"))
    (.ok (.ok (metricAnchor .ticks 1 2 0)))
  checkExcept "TM02 identity provider over entries"
    (Transport.transport (metricAnchor .ticks 1 2 0) twoEntries identityProvider)
    (.ok (.ok (metricAnchor .ticks 1 2 2)))
  checkExcept "TM03 single warp full coverage"
    (Transport.transport (metricAnchor .ticks 0 3 0) oneEntry (singleProvider warpJ))
    (.ok (.ok (metricAnchor .ticks 0 7 1)))
  checkExcept "TM04 two warps fold oldest first"
    (Transport.foldWarp .ticks twoEntries 0 pairProvider)
    (.ok (Warp.compose warpB warpA))
  checkExcept "TM05 metric agrees with composed foldWarp"
    (Transport.transport (metricAnchor .ticks (q 3 2) (q 3 2) 0) twoEntries pairProvider)
    (.ok (.ok (metricAnchor .ticks 12 12 2)))
  -- A→B 的有效定义域交集是 [1,2]；起点落在外层段起点，因此像为 10 而非点 3/2 的像 12。
  checkExcept "TM05B nonpoint interval follows both warps"
    (Transport.transport (metricAnchor .ticks 1 2 0) twoEntries pairProvider)
    (.ok (.ok (metricAnchor .ticks 10 14 2)))
  checkExcept "TM06 partial coverage clips with lost interval"
    (Transport.transport (metricAnchor .ticks 0 3 0) oneEntry (singleProvider warpG))
    (.ok (.clip [metricValue .ticks 10 11 1, metricValue .ticks 20 21 1]
      [((1 : Coord), 2)]))
  checkExcept "TM07 no coverage is outsideWarp"
    (Transport.transport (metricAnchor .ticks 1 2 0) oneEntry (singleProvider warpG))
    (.ok (.undefined .outsideWarp))
  checkExcept "TM08 nonpoint shared endpoint uses arriving piece"
    (Transport.transport (metricAnchor .ticks 1 3 0) oneEntry (singleProvider warpJ))
    (.ok (.ok (metricAnchor .ticks 5 7 1)))
  checkExcept "TM09 point shared endpoint uses first piece"
    (Transport.transport (metricAnchor .ticks 1 1 0) oneEntry (singleProvider warpJ))
    (.ok (.ok (metricAnchor .ticks 2 2 1)))
  checkExcept "TM10 provider error is surfaced"
    (Transport.transport (metricAnchor .ticks 0 1 0) oneEntry
      (rejectingProvider "warp unavailable"))
    (.error (.provider "warp unavailable"))
  checkExcept "TM11 invalid interval precedes provider"
    (Transport.transport (metricAnchor .ticks 2 1 0) oneEntry
      (rejectingProvider "provider must not be called"))
    (.error .invalidInterval)
  checkExcept "TM12 metric future version"
    (Transport.transport (metricAnchor .ticks 0 1 3) twoEntries pairProvider)
    (.error (.futureVersion 3))
  checkExcept "TM13 metric truncated log"
    (Transport.transport (metricAnchor .ticks 0 1 0) truncated identityProvider)
    (.error .logTruncated)
  checkExcept "TM14 noProvider precedes future version"
    (Transport.transportNoProvider (metricAnchor .ticks 0 1 3) twoEntries)
    (.error .warpProviderRequired)
  checkExcept "TM15 noProvider precedes invalid interval and truncation"
    (Transport.transportNoProvider (metricAnchor .ticks 2 1 0) truncated)
    (.error .warpProviderRequired)
  checkExcept "TM16 fold fromVersion skips older entries"
    (Transport.foldWarp .ticks twoEntries 1 pairProvider) (.ok warpB)

  IO.println "All 95 NeumeCore temporal checks passed."

end NeumeCore.TemporalChecks

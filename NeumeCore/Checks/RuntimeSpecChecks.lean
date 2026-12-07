import NeumeCore.SVS.RuntimeSpecLaws

/-!
# NeumeCore.RuntimeSpecChecks

轻量纯状态机三件套的可执行检查（22 项）：
- `RenderJob` 五态机转移、终态吸收与构造门禁；
- `MixRouting` 混音校验、`solo`/`mute` 路由矩阵与载荷无关性；
- `GlobalsGate` 无短路聚合一票否决与 `TrackGlobals` 合并/删键/无壳清理/无变化不落边。
-/

set_option autoImplicit false

namespace NeumeCore.RuntimeSpecChecks

open NeumeCore

local instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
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

private def check {α : Type} [Repr α] [DecidableEq α]
    (name : String) (actual expected : α) : IO Unit := do
  if actual = expected then
    IO.println s!"✓ {name}"
  else
    throw (IO.Error.userError s!"{name}\nexpected: {repr expected}\nactual:   {repr actual}")

private def q (num den : Int) : Coord := Rat.divInt num den

private abbrev Job := RenderJob String String

private def mkTrack (id : TrackId) (mute solo : Bool) (payload : String) : RoutableTrack String :=
  { trackId := id
    mix := { gain := 1, pan := 0, mute := mute, solo := solo }
    payload := payload }

private def neumeGlobalsDecl : List (String × GlobalSpec) :=
  [ ("energy", .range 0 2)
  , ("breathiness", .range 0 2)
  , ("voicing", .range 0 2)
  , ("mode", .enum ["stock", "fp"]) ]

def run : IO Unit := do
  -- 1. RenderJob 五态机
  let job0 : Job := { id := "j1", projectId := "p1", sourcePin := 7 }
  check "RS01a new rejects empty job id"
    (RenderJob.new (Artifact := String) (Err := String) "" "p1" 7) (.error .emptyJobId)
  check "RS01b new rejects empty project id"
    (RenderJob.new (Artifact := String) (Err := String) "j1" "" 7) (.error .emptyProjectId)
  check "RS01c new creates queued job pinned to sourcePin"
    (RenderJob.new (Artifact := String) (Err := String) "j1" "p1" 7) (.ok job0)
  check "RS01d queued rejects direct complete"
    (RenderJob.complete job0 (some "wav1")) (.error (.invalidTransition .queued .completed))
  check "RS01e queued can cancel directly"
    (RenderJob.cancel job0) (.ok { job0 with status := .cancelled })

  let jobRun : Job := { job0 with status := .running }
  let jobDone : Job := { job0 with status := .completed, artifact := some "wav1", error := none }
  let jobFail : Job := { job0 with status := .failed, artifact := none, error := some "boom" }
  check "RS01f queued -> running -> completed preserves sourcePin"
    (do let r ← RenderJob.start job0; RenderJob.complete r (some "wav1")) (.ok jobDone)
  check "RS01g running rejects missing artifact"
    (RenderJob.complete jobRun none) (.error .missingArtifact)
  check "RS01h running -> failed rejects missing reason and accepts some"
    (RenderJob.fail jobRun none, RenderJob.fail jobRun (some "boom"))
    (.error .missingFailureReason, .ok jobFail)
  check "RS01i terminal completed absorbs cancel and fail"
    (RenderJob.cancel jobDone, RenderJob.fail jobDone (some "late"))
    (.error (.invalidTransition .completed .cancelled),
      .error (.invalidTransition .completed .failed))

  -- 2. TrackMix 与 MixRouting
  check "RS02a TrackMix validate accepts boundaries and rejects out-of-range"
    (TrackMix.validate { gain := 0, pan := -1, mute := false, solo := true },
      TrackMix.validate { gain := q (-1) 10, pan := 0 },
      TrackMix.validate { gain := 1, pan := q 3 2 })
    (true, false, false)

  let tC := mkTrack "track_c" false false "notes_c"
  let tA := mkTrack "track_a" true false "notes_a"
  let tB := mkTrack "track_b" false false "notes_b"
  check "RS02b no solo routes all unmuted tracks sorted by trackId"
    ((MixRouting.audibleTracks [tC, tA, tB]).map RoutableTrack.trackId)
    ["track_b", "track_c"]

  let sA := mkTrack "track_a" true true "notes_a"
  let sB := mkTrack "track_b" false true "notes_b"
  let sC := mkTrack "track_c" false false "notes_c"
  check "RS02c solo excludes non-solo and mute overrides solo"
    ((MixRouting.audibleTracks [sC, sA, sB]).map RoutableTrack.trackId)
    ["track_b"]

  check "RS02d all solo tracks muted yields empty audible list"
    (MixRouting.audibleTracks [sA, sC]) []

  check "RS02e routing is invariant under payload edits"
    (MixRouting.audibleTracks ([sC, sA, sB].map (MixRouting.mapPayload (· ++ "_edited"))))
    ((MixRouting.audibleTracks [sC, sA, sB]).map (MixRouting.mapPayload (· ++ "_edited")))

  -- 3. GlobalsGate 与 TrackGlobals
  check "RS03a valid globals pass gate"
    (GlobalsGate.runGate neumeGlobalsDecl
      [("energy", .num (q 3 2)), ("voicing", .num 1), ("mode", .sym "fp")])
    .passed

  check "RS03b gate aggregates unknown, out-of-range, type mismatch, and bad enum without short-circuit"
    (GlobalsGate.runGate neumeGlobalsDecl
      [ ("ghost", .num 1)
      , ("energy", .num (q 5 2))
      , ("voicing", .sym "loud")
      , ("mode", .sym "gpu") ])
    (.vetoed
      [ { key := "ghost", reason := .unknownGlobal }
      , { key := "energy", reason := .outOfRange 0 2 }
      , { key := "voicing", reason := .notANumber }
      , { key := "mode", reason := .notInEnum ["stock", "fp"] } ])

  check "RS03c empty declared globals vetoes any knob"
    (GlobalsGate.runGate [] [("energy", .num 1)])
    (.vetoed [{ key := "energy", reason := .unknownGlobal }])

  check "RS03d mergeKnobs sets, overwrites, and deletes with none"
    (TrackGlobals.mergeKnobs [("energy", .num 1), ("voicing", .num 1)]
      [("energy", .some (.num (q 3 2))), ("voicing", .none), ("breathiness", .some (.num (q 1 2)))])
    [("energy", .num (q 3 2)), ("breathiness", .num (q 1 2))]

  check "RS03e putNsGlobals drops empty namespace shell when no voicebank or mix"
    (TrackGlobals.putNsGlobals (some { globals := some [("energy", .num 1)] }) [])
    none

  check "RS03f putNsGlobals preserves shell when voicebank is mounted"
    (TrackGlobals.putNsGlobals
      (some { globals := some [("energy", .num 1)], voicebank := some "vb/asaritsu" }) [])
    (some { globals := none, voicebank := some "vb/asaritsu" })

  check "RS03g no-op globals update emits no history edge"
    (TrackGlobals.updateGlobalsEdge
      (some { globals := some [("energy", .num 1)] })
      [("energy", .some (.num 1))])
    none

  check "RS03h effective globals update emits new extras for history edge"
    (TrackGlobals.updateGlobalsEdge none [("energy", .some (.num (q 3 2)))])
    (some (some { globals := some [("energy", .num (q 3 2))] }))

  IO.println "All 22 NeumeCore RuntimeSpec checks passed."

end NeumeCore.RuntimeSpecChecks

import NeumeCore.Checks.Support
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

open NeumeCore.CheckSupport

open NeumeCore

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

/-- 本套件用到的宿主回调（写入 conformance vector 的 `fixtures`）。 -/
def fixtures : List String := []

def run : IO Unit := do
  -- 1. RenderJob 五态机
  let job0 : Job := { id := "j1", projectId := "p1", sourcePin := 7 }
  vec "RS01a new rejects empty job id" "NeumeCore.RenderJob.new"
    (("", "p1", 7) : String × String × Nat)
    (fun (id, projectId, pin) => RenderJob.new (Artifact := String) (Err := String) id projectId pin)
    (.error .emptyJobId)
  vec "RS01b new rejects empty project id" "NeumeCore.RenderJob.new"
    (("j1", "", 7) : String × String × Nat)
    (fun (id, projectId, pin) => RenderJob.new (Artifact := String) (Err := String) id projectId pin)
    (.error .emptyProjectId)
  vec "RS01c new creates queued job pinned to sourcePin" "NeumeCore.RenderJob.new"
    (("j1", "p1", 7) : String × String × Nat)
    (fun (id, projectId, pin) => RenderJob.new (Artifact := String) (Err := String) id projectId pin)
    (.ok job0)
  vec "RS01d queued rejects direct complete" "NeumeCore.RenderJob.complete"
    ((job0, some "wav1") : Job × Option String)
    (fun (job, artifact) => RenderJob.complete job artifact)
    (.error (.invalidTransition .queued .completed))
  vec "RS01e queued can cancel directly" "NeumeCore.RenderJob.cancel" job0 RenderJob.cancel
    (.ok { job0 with status := .cancelled })

  let jobRun : Job := { job0 with status := .running }
  let jobDone : Job := { job0 with status := .completed, artifact := some "wav1", error := none }
  let jobFail : Job := { job0 with status := .failed, artifact := none, error := some "boom" }
  let started ← step "NeumeCore.RenderJob.start" job0 RenderJob.start
  let finished ← match started with
    | .ok running =>
        step "NeumeCore.RenderJob.complete" ((running, some "wav1") : Job × Option String)
          (fun (job, artifact) => RenderJob.complete job artifact)
    | .error e => pure (.error e)
  check "RS01f queued -> running -> completed preserves sourcePin" finished (.ok jobDone)
  vec "RS01g running rejects missing artifact" "NeumeCore.RenderJob.complete"
    ((jobRun, none) : Job × Option String)
    (fun (job, artifact) => RenderJob.complete job artifact) (.error .missingArtifact)
  let failNoReason ← step "NeumeCore.RenderJob.fail" ((jobRun, none) : Job × Option String)
    (fun (job, reason) => RenderJob.fail job reason)
  let failBoom ← step "NeumeCore.RenderJob.fail" ((jobRun, some "boom") : Job × Option String)
    (fun (job, reason) => RenderJob.fail job reason)
  check "RS01h running -> failed rejects missing reason and accepts some"
    (failNoReason, failBoom) (.error .missingFailureReason, .ok jobFail)
  let cancelDone ← step "NeumeCore.RenderJob.cancel" jobDone RenderJob.cancel
  let failDone ← step "NeumeCore.RenderJob.fail" ((jobDone, some "late") : Job × Option String)
    (fun (job, reason) => RenderJob.fail job reason)
  check "RS01i terminal completed absorbs cancel and fail" (cancelDone, failDone)
    (.error (.invalidTransition .completed .cancelled),
      .error (.invalidTransition .completed .failed))

  -- 2. TrackMix 与 MixRouting
  let mixBoundary ← step "NeumeCore.TrackMix.validate"
    ({ gain := 0, pan := -1, mute := false, solo := true } : TrackMix) TrackMix.validate
  let mixBadGain ← step "NeumeCore.TrackMix.validate"
    ({ gain := q (-1) 10, pan := 0 } : TrackMix) TrackMix.validate
  let mixBadPan ← step "NeumeCore.TrackMix.validate"
    ({ gain := 1, pan := q 3 2 } : TrackMix) TrackMix.validate
  check "RS02a TrackMix validate accepts boundaries and rejects out-of-range"
    (mixBoundary, mixBadGain, mixBadPan) (true, false, false)

  let tC := mkTrack "track_c" false false "notes_c"
  let tA := mkTrack "track_a" true false "notes_a"
  let tB := mkTrack "track_b" false false "notes_b"
  let audibleNoSolo ← step "NeumeCore.MixRouting.audibleTracks" [tC, tA, tB] MixRouting.audibleTracks
  check "RS02b no solo routes all unmuted tracks sorted by trackId"
    (audibleNoSolo.map RoutableTrack.trackId) ["track_b", "track_c"]

  let sA := mkTrack "track_a" true true "notes_a"
  let sB := mkTrack "track_b" false true "notes_b"
  let sC := mkTrack "track_c" false false "notes_c"
  let audibleSolo ← step "NeumeCore.MixRouting.audibleTracks" [sC, sA, sB] MixRouting.audibleTracks
  check "RS02c solo excludes non-solo and mute overrides solo"
    (audibleSolo.map RoutableTrack.trackId) ["track_b"]

  vec "RS02d all solo tracks muted yields empty audible list" "NeumeCore.MixRouting.audibleTracks"
    [sA, sC] MixRouting.audibleTracks []

  let editedC ← step "NeumeCore.MixRouting.mapPayload" (sC, "_edited")
    (fun (t, suffix) => MixRouting.mapPayload (· ++ suffix) t)
  let editedA ← step "NeumeCore.MixRouting.mapPayload" (sA, "_edited")
    (fun (t, suffix) => MixRouting.mapPayload (· ++ suffix) t)
  let editedB ← step "NeumeCore.MixRouting.mapPayload" (sB, "_edited")
    (fun (t, suffix) => MixRouting.mapPayload (· ++ suffix) t)
  let audibleEdited ← step "NeumeCore.MixRouting.audibleTracks" [editedC, editedA, editedB]
    MixRouting.audibleTracks
  check "RS02e routing is invariant under payload edits" audibleEdited
    ((MixRouting.audibleTracks [sC, sA, sB]).map (MixRouting.mapPayload (· ++ "_edited")))

  -- 3. GlobalsGate 与 TrackGlobals
  vec "RS03a valid globals pass gate" "NeumeCore.GlobalsGate.runGate"
    (neumeGlobalsDecl, [("energy", .num (q 3 2)), ("voicing", .num 1), ("mode", .sym "fp")])
    (fun (declared, globals) => GlobalsGate.runGate declared globals) .passed

  vec "RS03b gate aggregates unknown, out-of-range, type mismatch, and bad enum without short-circuit"
    "NeumeCore.GlobalsGate.runGate"
    (neumeGlobalsDecl,
      [ ("ghost", .num 1)
      , ("energy", .num (q 5 2))
      , ("voicing", .sym "loud")
      , ("mode", .sym "gpu") ])
    (fun (declared, globals) => GlobalsGate.runGate declared globals)
    (.vetoed
      [ { key := "ghost", reason := .unknownGlobal }
      , { key := "energy", reason := .outOfRange 0 2 }
      , { key := "voicing", reason := .notANumber }
      , { key := "mode", reason := .notInEnum ["stock", "fp"] } ])

  vec "RS03c empty declared globals vetoes any knob" "NeumeCore.GlobalsGate.runGate"
    (([] : List (String × GlobalSpec)), [("energy", .num 1)])
    (fun (declared, globals) => GlobalsGate.runGate declared globals)
    (.vetoed [{ key := "energy", reason := .unknownGlobal }])

  vec "RS03d mergeKnobs sets, overwrites, and deletes with none" "NeumeCore.TrackGlobals.mergeKnobs"
    ([("energy", .num 1), ("voicing", .num 1)],
      [("energy", .some (.num (q 3 2))), ("voicing", .none), ("breathiness", .some (.num (q 1 2)))])
    (fun (current, updates) => TrackGlobals.mergeKnobs current updates)
    [("energy", .num (q 3 2)), ("breathiness", .num (q 1 2))]

  vec "RS03e putNsGlobals drops empty namespace shell when no voicebank or mix"
    "NeumeCore.TrackGlobals.putNsGlobals"
    ((some { globals := some [("energy", .num 1)] } : Option NeumeExtras),
      ([] : List (String × GlobalValue)))
    (fun (ns, globals) => TrackGlobals.putNsGlobals ns globals) none

  vec "RS03f putNsGlobals preserves shell when voicebank is mounted"
    "NeumeCore.TrackGlobals.putNsGlobals"
    ((some { globals := some [("energy", .num 1)], voicebank := some "vb/asaritsu" } : Option NeumeExtras),
      ([] : List (String × GlobalValue)))
    (fun (ns, globals) => TrackGlobals.putNsGlobals ns globals)
    (some { globals := none, voicebank := some "vb/asaritsu" })

  vec "RS03g no-op globals update emits no history edge" "NeumeCore.TrackGlobals.updateGlobalsEdge"
    ((some { globals := some [("energy", .num 1)] } : Option NeumeExtras),
      [("energy", .some (.num 1))])
    (fun (ns, updates) => TrackGlobals.updateGlobalsEdge ns updates) none

  vec "RS03h effective globals update emits new extras for history edge"
    "NeumeCore.TrackGlobals.updateGlobalsEdge"
    ((none : Option NeumeExtras), [("energy", .some (.num (q 3 2)))])
    (fun (ns, updates) => TrackGlobals.updateGlobalsEdge ns updates)
    (some (some { globals := some [("energy", .num (q 3 2))] }))

  IO.println s!"All {← suiteCount} NeumeCore RuntimeSpec checks passed."

end NeumeCore.RuntimeSpecChecks

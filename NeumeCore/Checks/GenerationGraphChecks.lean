import NeumeCore.Checks.Support
import NeumeCore.SVS.GenerationGraph

set_option autoImplicit false

namespace NeumeCore.GenerationGraphChecks

open NeumeCore.CheckSupport

private def bindGraph (history : SvsHistory) (expected : NodeId) (track : TrackId)
    (target : Option GenerationGraphRef) : IO (Except GenerationGraph.Error SvsHistory) :=
  step "NeumeCore.GenerationGraph.set" (history, expected, track, target)
    (fun (current, cursor, trackId, graph) => GenerationGraph.set current cursor trackId graph)

def run : IO Unit := do
  let extras : SvsExtras := { unimplemented := ["kept"] }
  let base : SvsWorkspace := Workspace.empty "project" () {}
  let workspace ← unwrapOk "track" (Workspace.addTrack base
    { id := "lead", kind := .vocal, metadata := (), extras := extras })
  let root : SvsHistory := History.new workspace
  let first : GenerationGraphRef := ⟨7, 1⟩
  let other : GenerationGraphRef := ⟨7, 2⟩
  let left ← unwrapOk "bind" (← bindGraph root 0 "lead" (some first))
  check "GG01 one edge preserves unrelated extras"
    (left.seq, left.cursor, GenerationGraph.read left.present "lead")
    (1, 1, .ok { extras with generationGraph := some first })
  check "GG02 unchanged reference preserves history"
    (← bindGraph left 1 "lead" (some first)) (.ok left)
  check "GG03 stale request rejected even on a no-op"
    (← bindGraph left 0 "lead" (some first)) (.error (.history (.stalePin 0 1)))
  check "GG04 missing track rejected"
    (← bindGraph left 1 "absent" none) (.error (.history (.execFailed (.unknownTrack "absent"))))
  let back ← unwrapOk "undo" (← step "NeumeCore.History.undo" left (History.undo GenerationGraph.replay))
  let right ← unwrapOk "branch" (← bindGraph back 0 "lead" (some other))
  let restored ← unwrapOk "restore" (← step "NeumeCore.History.restore" (History.toSnapshot right)
    (History.restore GenerationGraph.replay))
  let previous ← unwrapOk "revisit" (← step "NeumeCore.History.stateAt" (restored, (1 : NodeId))
    (fun (history, node) => History.stateAt GenerationGraph.replay history node))
  let before ← unwrapOk "root extras" (GenerationGraph.read back.present "lead")
  let sibling ← unwrapOk "left extras" (GenerationGraph.read previous "lead")
  let current ← unwrapOk "right extras" (GenerationGraph.read restored.present "lead")
  check "GG05 snapshot preserves both children of root"
    (restored.cursor, (History.lookupNode restored.nodes 2).bind (·.parent), [before, sibling, current])
    (2, some 0, [extras, { extras with generationGraph := some first },
      { extras with generationGraph := some other }])
  let cleared ← unwrapOk "clear" (← bindGraph right 2 "lead" none)
  check "GG06 clearing the reference preserves unrelated extras"
    (cleared.seq, GenerationGraph.read cleared.present "lead") (3, .ok extras)

end NeumeCore.GenerationGraphChecks

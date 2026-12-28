import NeumeCore.SVS.Workspace

set_option autoImplicit false

namespace NeumeCore.GenerationGraph

inductive Error where
  | history (reason : HistoryError WorkspaceError)
  | notVocal (trackId : TrackId)
  deriving Repr, DecidableEq

def replay : SvsWorkspace → SvsCommand → Except WorkspaceError (SvsWorkspace × SvsCommand) :=
  Command.executeReplay defaultPatchIdMinter

def read (workspace : SvsWorkspace) (trackId : TrackId) : Except Error SvsExtras := do
  let track ← (Workspace.fetchTrack workspace trackId).mapError (fun reason => .history (.execFailed reason))
  if track.kind != .vocal then throw (.notVocal trackId)
  return track.extras

def set (history : SvsHistory) (expected : NodeId) (trackId : TrackId)
    (target : Option GenerationGraphRef) : Except Error SvsHistory := do
  (History.checkPin history (some expected)).mapError Error.history
  let extras ← read history.present trackId
  if extras.generationGraph = target then return history
  let command : SvsCommand := .putTrackExtras trackId { extras with generationGraph := target }
    "SetGenerationGraph"
  (History.run replay history command (some expected) (some "SetGenerationGraph")).mapError Error.history

end NeumeCore.GenerationGraph

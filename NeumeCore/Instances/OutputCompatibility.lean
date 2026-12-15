import NeumeCore.SVS.Output
import NeumeCore.Generic.CascadeGraphLaws

/-! 冻结迁移前输出级联，用于全输入行为保持证明。 -/
set_option autoImplicit false
namespace NeumeCore.Output

def runPipelineReference (digest : OutputBase → String) (producer : OutputProducer)
    (durationPins pitchPins : List (ElemId × OutputPin)) : Except String OutputPacket :=
  match producer.runDuration with
  | .error reason => .error reason
  | .ok durPacket =>
      let afterDur := merge digest durPacket durationPins
      let pitchPacket :=
        match producer.runPitch afterDur with
        | .ok p =>
            -- 保留上游已记录的 duration 投影与条目，同时推进到 pitch 阶段。
            { p with
              channel := .pitch
              projections := afterDur.projections }
        | .error reason =>
            let entry : OutputEntry :=
              { kind := .model
                channel := .pitch
                patchId := none
                noteId := none
                reason := .modelFailed reason }
            { afterDur with
              channel := .pitch
              values := .pitch []
              entries := afterDur.entries ++ [entry]
              available := false }
      .ok (merge digest pitchPacket pitchPins)

theorem runPipeline_eq_reference (digest : OutputBase → String) (producer : OutputProducer)
    (durationPins pitchPins : List (ElemId × OutputPin)) :
    runPipeline digest producer durationPins pitchPins =
      runPipelineReference digest producer durationPins pitchPins := by
  unfold runPipeline
  rw [Generic.runCascadeGraph_eq_cascade]
  unfold Generic.runCascade Generic.Cascade.complete outputCascade runPipelineReference
  dsimp only
  cases producer.runDuration with
  | error err => rfl
  | ok packet =>
      dsimp only [Except.map]
      cases producer.runPitch (merge digest packet durationPins) <;> rfl

end NeumeCore.Output

import NeumeCore.SVS.Output
import NeumeCore.Instances.OutputCompatibility
import NeumeCore.Generic.CascadeChainLaws

/-!
# 泛化模型阶段链与默认两阶段级联的等价定理

`runModelStages` 在任意 `ModelStage` 列表上走 `Generic.runChain`；当列表恰为
`defaultModelStages producer`、pin 表为 `defaultPinsByChannel` 时，与默认 `runPipeline` 逐输入等价。
-/

set_option autoImplicit false

namespace NeumeCore.Instances

open NeumeCore.Output

theorem runModelStages_default_eq_runPipeline
    (digest : OutputBase → String) (producer : OutputProducer)
    (durationPins pitchPins : List (ElemId × OutputPin)) :
    runModelStages digest (defaultModelStages producer)
        (defaultPinsByChannel durationPins pitchPins) =
      runPipeline digest producer durationPins pitchPins := by
  rw [runPipeline_eq_reference]
  unfold runModelStages defaultModelStages defaultPinsByChannel runPipelineReference
  simp only [List.map_cons, List.map_nil, Generic.runChain, Generic.runChainFrom, modelChainStep]
  cases hdur : producer.runDuration with
  | error err => rfl
  | ok durPacket =>
      cases hpitch : producer.runPitch (merge digest durPacket durationPins) with
      | error reason =>
          simp [hpitch, lookupAssoc, OutputChannel.duration, OutputChannel.pitch]
      | ok pitchPacket =>
          simp [hpitch, lookupAssoc, OutputChannel.duration, OutputChannel.pitch]

end NeumeCore.Instances

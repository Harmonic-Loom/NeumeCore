import NeumeCore.SVS.OutputCore
import NeumeCore.Generic.CascadeGraph

/-! 当前 SVS 的 Duration → Pitch 策略。通道、投影合并和失败恢复均属于此实例。 -/
set_option autoImplicit false

namespace NeumeCore
namespace Output

-- ============================================================
-- 6. `Neume.OutputPipeline.run`：Duration → Pitch → Result 级联
-- ============================================================

/-- 抽象的阶段模型生产者（不涉及 worker / ONNX / Oi 进程）。 -/
structure OutputProducer where
  runDuration : Except String OutputPacket
  runPitch : OutputPacket → Except String OutputPacket

/-- 严格对照 `Neume.OutputPipeline`：
1. 先执行 `runDuration` 并立刻合并 `durationPins`；
2. 将合并后的 duration packet 传入 `runPitch`；
3. 若 `runPitch` 失败，不抹掉已取得的 `duration` 投影，置 `channel := .pitch`、`values := .pitch []`、
   `available := false` 并追加 `kind := .model` 条目，再执行 pitch 阶段 `merge`（投影表为空）。 -/
def outputCascade (digest : OutputBase → String) (producer : OutputProducer)
    (durationPins pitchPins : List (ElemId × OutputPin)) (context : RenderContext := {}) : Generic.Cascade OutputPacket String where
  first _ := producer.runDuration
  prepare packet := merge digest packet durationPins context
  second := producer.runPitch
  accept afterDur packet := { packet with channel := .pitch, projections := afterDur.projections }
  recover afterDur reason :=
    { afterDur with
      channel := .pitch
      values := .pitch []
      entries := afterDur.entries ++
        [{ kind := .model, channel := .pitch, patchId := none, noteId := none,
           reason := .modelFailed reason }]
      available := false }
  finish packet := merge digest packet pitchPins context

def runPipeline (digest : OutputBase → String) (producer : OutputProducer)
    (durationPins pitchPins : List (ElemId × OutputPin)) (context : RenderContext := {}) : Except String OutputPacket :=
  Generic.runCascadeGraph (outputCascade digest producer durationPins pitchPins context)

end Output
end NeumeCore

import NeumeCore.SVS.OutputCore
import NeumeCore.Generic.CascadeGraph
import NeumeCore.Generic.CascadeChain

/-! 模型输出阶段链。执行骨架与失败停止规则由 `Generic.CascadeChain` 提供；阶段顺序、生产者与每阶段 pin 均由参数给出。 -/
set_option autoImplicit false

namespace NeumeCore
namespace Output

/-- 两阶段默认生产者的兼容封装；泛化入口使用 `ModelStage` 列表。 -/
structure OutputProducer where
  runDuration : Except String OutputPacket
  runPitch : OutputPacket → Except String OutputPacket

structure ModelStage where
  channel : OutputChannel
  run : OutputPacket → Except String OutputPacket
  emptyValues : PacketValues := .pitch []

def seedPacket (channel : OutputChannel) (values : PacketValues) : OutputPacket :=
  { channel := channel
    values := values
    segments := []
    entries := []
    projections := []
    frameRate := 100
    frameOffset := 0 }

def modelChainStep (digest : OutputBase → String) (s : ModelStage)
    (pinsByChannel : List (OutputChannel × List (ElemId × OutputPin)))
    (context : RenderContext) (stageSpecs : List (OutputStageSpec PacketValues OutputPayload)) :
    Generic.ChainStage OutputPacket String where
  run := fun prev => s.run (prev.getD (seedPacket s.channel s.emptyValues))
  onSuccess := fun prev raw =>
    match prev with
    | none => raw
    | some upstream => { raw with channel := s.channel, projections := upstream.projections }
  mergeStage := fun pkt =>
    merge digest pkt ((lookupAssoc pinsByChannel s.channel).getD []) context stageSpecs
  onFailure := fun prev reason =>
    match prev with
    | none => seedPacket s.channel s.emptyValues
    | some upstream =>
        { upstream with
          channel := s.channel
          values := s.emptyValues
          entries := upstream.entries ++
            [{ kind := .model
               channel := s.channel
               patchId := none
               noteId := none
               reason := .modelFailed reason }]
          available := false }

/-- 任意有序模型阶段链：上游成功合并结果传入下一阶段；非首阶段失败保留上游投影并停止后续阶段。 -/
def runModelStages (digest : OutputBase → String) (stages : List ModelStage)
    (pinsByChannel : List (OutputChannel × List (ElemId × OutputPin))) (context : RenderContext := {})
    (stageSpecs : List (OutputStageSpec PacketValues OutputPayload) := defaultOutputStages) :
    Except String OutputPacket :=
  let steps := stages.map fun s =>
    modelChainStep digest s pinsByChannel context stageSpecs
  let initial := match stages with
    | s :: _ => seedPacket s.channel s.emptyValues
    | [] => seedPacket .pitch (.pitch [])
  Generic.runChain initial steps

def outputCascade (digest : OutputBase → String) (producer : OutputProducer)
    (durationPins pitchPins : List (ElemId × OutputPin)) (context : RenderContext := {}) :
    Generic.Cascade OutputPacket String where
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

/-- 默认 duration → pitch 入口（等价于两元素 `ModelStage` 列表走 `runModelStages`）。 -/
def runPipeline (digest : OutputBase → String) (producer : OutputProducer)
    (durationPins pitchPins : List (ElemId × OutputPin)) (context : RenderContext := {}) :
    Except String OutputPacket :=
  Generic.runCascadeGraph (outputCascade digest producer durationPins pitchPins context)

/-- 默认 duration → pitch 的 `ModelStage` 实例列表。 -/
def defaultModelStages (producer : OutputProducer) : List ModelStage :=
  [ { channel := .duration, run := fun _ => producer.runDuration, emptyValues := .duration [] }
  , { channel := .pitch, run := fun prev => producer.runPitch prev, emptyValues := .pitch [] } ]

def defaultPinsByChannel (durationPins pitchPins : List (ElemId × OutputPin)) :
    List (OutputChannel × List (ElemId × OutputPin)) :=
  [(.duration, durationPins), (.pitch, pitchPins)]

end Output
end NeumeCore

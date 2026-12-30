import NeumeCore.Generic.Cascade

/-!
# NeumeCore.Generic.CascadeChain

通用多级级联链：每级自带执行、成功准备、合并与失败恢复回调。公共层不认识 Pitch、
MIDI 或音素，也不绑定具体通道；通道注册与通道规格见 `CurveChannel`，均以 `String` id 查找。
与 `Generic.Cascade` 的桥接由调用方给出回调对应假设。
-/

set_option autoImplicit false

namespace NeumeCore.Generic

structure ChainStage (Packet Error : Type) where
  run : Option Packet → Except Error Packet
  onSuccess : Option Packet → Packet → Packet
  mergeStage : Packet → Packet
  onFailure : Option Packet → Error → Packet

variable {Packet Error : Type}

def runChainFrom (initial : Packet) (prev : Option Packet) (steps : List (ChainStage Packet Error)) :
    Except Error Packet :=
  match steps with
  | [] => .ok (prev.getD initial)
  | step :: rest =>
      match step.run prev with
      | .error err =>
          match prev with
          | none => .error err
          | some _ => .ok (step.mergeStage (step.onFailure prev err))
      | .ok raw =>
          let next := step.mergeStage (step.onSuccess prev raw)
          runChainFrom initial (some next) rest

def runChain (initial : Packet) (steps : List (ChainStage Packet Error)) : Except Error Packet :=
  runChainFrom initial none steps

end NeumeCore.Generic

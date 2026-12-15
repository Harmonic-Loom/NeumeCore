/-! 可复用的两阶段级联策略；恢复规则由实例提供，不规定音高、时长或任何生理阶段。 -/
set_option autoImplicit false

namespace NeumeCore.Generic

structure Cascade (Packet Error : Type) where
  first : Unit → Except Error Packet
  prepare : Packet → Packet
  second : Packet → Except Error Packet
  accept : Packet → Packet → Packet
  recover : Packet → Error → Packet
  finish : Packet → Packet

def Cascade.complete {Packet Error : Type} (policy : Cascade Packet Error)
    (upstream : Except Error Packet) : Except Error Packet :=
  match upstream with
  | .error err => .error err
  | .ok prepared =>
      let next := match policy.second prepared with
        | .ok result => policy.accept prepared result
        | .error err => policy.recover prepared err
      .ok (policy.finish next)

def runCascade {P E : Type} (c : Cascade P E) : Except E P :=
  c.complete ((c.first ()).map c.prepare)

end NeumeCore.Generic

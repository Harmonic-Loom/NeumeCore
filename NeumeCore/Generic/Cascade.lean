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

def runCascade {P E : Type} (c : Cascade P E) : Except E P :=
  match c.first () with
  | .error err => .error err
  | .ok packet =>
      let prepared := c.prepare packet
      let next := match c.second prepared with
        | .ok result => c.accept prepared result
        | .error err => c.recover prepared err
      .ok (c.finish next)

end NeumeCore.Generic

import NeumeCore.Instances.ScalarCurve
import NeumeCore.Generic.CurveChannelLaws

set_option autoImplicit false

namespace NeumeCore.Instances.ScalarCurve

open NeumeCore.Generic

def demoCtx : Ctx := { trackId := "t", spans := [("n1", (10, 110))] }

def mkPayload (channel : String) (pts : List (Int × Coord)) : Payload :=
  { channel := channel, curve := { points := pts } }

theorem energy_rejects_value_two :
    CurveChannel.expressible onRegistryError defaultSpecs demoCtx "n1"
      (mkPayload "energy" [(0, (2 : Coord))]) =
      .error (.valueOutOfRange (2 : Coord) 0 1) := by
  rfl

theorem vibrato_accepts_boundary_two :
    CurveChannel.expressible onRegistryError defaultSpecs demoCtx "n1"
      (mkPayload "vibrato" [(0, (2 : Coord))]) = .ok () := by
  rfl

theorem expressible_routes_by_channel_tag :
    CurveChannel.expressible onRegistryError defaultSpecs demoCtx "n1"
      (mkPayload "vibrato" [(0, (2 : Coord))]) = .ok () ∧
    CurveChannel.expressible onRegistryError defaultSpecs demoCtx "n1"
      (mkPayload "energy" [(0, (2 : Coord))]) ≠ .ok () := by
  refine ⟨vibrato_accepts_boundary_two, ?_⟩
  intro h
  rw [energy_rejects_value_two] at h
  cases h

theorem describe_cross_channel_envelope_rejected :
    CurveChannel.describePayload onRegistryError defaultSpecs "energy"
      (mkPayload "vibrato" []) = .error (.wrongChannel "energy" "vibrato") := by
  rfl

theorem unknown_channel_fails_without_guessing :
    CurveChannel.describePayload onRegistryError defaultSpecs "tension"
      (mkPayload "energy" []) = .error (.unknownChannel "tension") := by
  rfl

theorem energy_write_preserves_other_buckets
    (buckets next : CurveChannel.BucketMap String OutCurve)
    (target : String) (value : OutCurve)
    (hok : CurveChannel.putChannelPin onRegistryError defaultSpecs buckets
      "energy" target value = .ok next) :
    CurveChannel.lookupBucket next "breath" =
        CurveChannel.lookupBucket buckets "breath" ∧
    CurveChannel.lookupBucket next "vibrato" =
        CurveChannel.lookupBucket buckets "vibrato" := by
  constructor
  · exact CurveChannel.lookupBucket_putChannelPin_other onRegistryError defaultSpecs buckets next
      "energy" "breath" target value (by decide) hok
  · exact CurveChannel.lookupBucket_putChannelPin_other onRegistryError defaultSpecs buckets next
      "energy" "vibrato" target value (by decide) hok

theorem lower_shifts_keys_keeps_values :
    energySpec.lower demoCtx "n1" (mkPayload "energy" [(0, (1 : Coord)), (5, (0 : Coord))]) =
      .ok { points := [(10, (1 : Coord)), (15, (0 : Coord))] } := by
  rfl

end NeumeCore.Instances.ScalarCurve

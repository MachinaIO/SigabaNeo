import PE.Impl.ExpLUT.Asymptotic.RedMidComposition
import PE.Impl.ExpLUT.Asymptotic.RedMidPacket

/-! Polynomial resource bounds for the complete key-query reduction machine. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.MidCost
open Cslib SigabaNeo

theorem middle : KeyReduction.MidBound KeyReduction.packetMid :=
  middle_of_packet (fun n => Packet.budget (dims n)) Packet.clock Packet.polynomial_budget
    Packet.polynomial_clock Packet.packetCert

theorem key_resources : KeyResources :=
  KeyReduction.resources middle (KeyReduction.middle_size polynomial_view_states Packet.polynomial_weight
    (polynomial_evaluator_weights.mono_of_le fun _ => (Nat.le_add_right _ _).trans (Nat.le_add_right _ _))
    (polynomial_evaluator_weights.mono_of_le fun _ => (Nat.le_add_left _ _).trans (Nat.le_add_right _ _)))

end AdvancedEncryption.ExpLUT.Asymptotic.MidCost

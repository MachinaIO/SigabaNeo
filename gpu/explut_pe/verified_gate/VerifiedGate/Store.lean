import VerifiedGate.Source
import PE.ExpLUT.Practical.Reliability.CalendarStore

/-! Packed PTX tapes and random-access calendar reservations. -/
namespace VerifiedGate
open Lachesis Lachesis.Front
open AdvancedEncryption.ExpLUT.Practical AdvancedEncryption.ExpLUT.Practical.CoinLoader Cslib
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000

namespace Indexed
open Reliability.CalendarTape

/-- The byte array in the serialized driver and the three independently
addressable byte sources in the tiled interface share exactly one tape. -/
def image {s k e : ℕ} (a : Store s) (b : Store k) (c : Store e) :=
  (Reliability.CalendarTape.bytes (flatten a b c)).toByteArray

theorem image_bits {s k e : ℕ} (a : Store s) (b : Store k) (c : Store e) :
    Entropy.bits (image a b c) = tape (flatten a b c) := by
  rw [Entropy.bits,image,List.toList_data_toByteArray]
  rfl

noncomputable section
variable {p : Params} {C : Core p} {s k e : ℕ} (widths : Entropy.Words C s k e)
  (G : Correctness.Gates C) (w : Core.Wiring)
  (a : Store s) (b : Store k) (c : Store e)

include widths
theorem image_reservations :
    let raw := image a b c
    raw.size * 8 = C.tapeLength ∧
      C.coins (Entropy.bits raw) =
      ⟨tape (List.ofFn a),tape (List.ofFn b),tape (List.ofFn c)⟩ := by
  have h := Reliability.CalendarTape.stages widths.1 widths.2.1 widths.2.2.1 a b c
  dsimp only
  rw [← Entropy.length,image_bits]
  exact h

/-- Obtain the same PE transcript from the source-level PTX stream as
from the fixed tape obtained by concatenating the three byte stores. -/
theorem same_execution (hw : w.Valid C) (loc : Address)
    (z : Option _root_.ExpLUT.Transcript) :
    Entropy.process (fromText source loc) (Entropy.budget C) (bundle G) w.inputs (image a b c) z ↔
    z = some (Core.record (C.transcript w (tape (flatten a b c)))) := by
  have h := image_reservations widths a b c
  rw [from_source, Entropy.path G w hw, Entropy.result]
  simp only [h.1,bne_self_eq_false,Bool.false_eq_true,↓reduceIte,image_bits]
  exact congrArg (fun y => z = y)
    (exact_dispatch G w hw _ (Reliability.CalendarTape.stages
      widths.1 widths.2.1 widths.2.2.1 a b c).1) |>.to_iff

/-- The PTX inputs agree word for word with any legal request into the
immutable KeyGen store. No materialization of unused candidates is assumed. -/
theorem key_read (d : Read) (hd : d.guard k) (x : d.Index) :
    (unsigned (b ⟨d.word x,Read.inside hd x⟩)).val =
      SigabaNeo.Tape.Reject.ofMSB
        (FinitePE.slot (C.coins (Entropy.bits (image a b c))).keyGen (d.word x*64) 64) := by
  rw [(image_reservations widths a b c).2]
  exact indexed d hd b x

#print axioms same_execution
#print axioms key_read
end
end Indexed

end VerifiedGate

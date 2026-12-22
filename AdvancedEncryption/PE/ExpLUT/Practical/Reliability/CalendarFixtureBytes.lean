import PE.ExpLUT.Practical.Reliability.CalendarChannelResult

/-! Host output uses most-significant octet first. The in-place input decoder recovers exactly the generated word. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
set_option autoImplicit false
namespace Fixture
open Bus
set_option maxRecDepth 3200

/-- Exact wraparound word arithmetic used only by the regression store. -/
def mix (x : UInt64) : UInt64 :=
  let a := x + 0x9e3779b97f4a7c15
  let b := (a ^^^ (a >>> 30)) * 0xbf58476d1ce4e5b9
  let c := (b ^^^ (b >>> 27)) * 0x94d049bb133111eb
  c ^^^ (c >>> 31)

def piece (w : UInt64) (i : ℕ) := (w >>> UInt64.ofNat (8*i)).toUInt8
def emit (w : UInt64) : Packet := fun j => piece w (7-j.val)

theorem value (w : UInt64) {i : ℕ} (hi : i < 8) :
    (piece w i).toNat = w.toNat / 2^(8*i) % 256 := by
  have hx : 8*i < 64 := by omega
  rw [piece,UInt64.toNat_toUInt8,UInt64.toNat_shiftRight,UInt64.toNat_ofNat_of_lt'
    (show 8*i < UInt64.size by change _ < 2^64; omega),Nat.mod_eq_of_lt hx,Nat.shiftRight_eq_div_pow]

theorem bytes (w : UInt64) :
    List.ofFn (emit w) = [piece w 7,piece w 6,piece w 5,piece w 4,
      piece w 3,piece w 2,piece w 1,piece w 0] := by
  rfl

theorem decode_emit (w : UInt64) : Bus.decode (emit w) = w := by
  apply UInt64.toNat_inj.mp
  rw [Bus.decode,assemble_eq _ (by simp),bytes]
  simp only [bytesMSB,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    append_bits,List.length_append,length_msbBits,ofMSB_msbBits,
    Nat.mod_eq_of_lt (UInt8.toNat_lt _)]
  rw [value _ (by decide : 7<8),value _ (by decide : 6<8),value _ (by decide : 5<8),
      value _ (by decide : 4<8),value _ (by decide : 3<8),value _ (by decide : 2<8),
      value _ (by decide : 1<8),value _ (by decide : 0<8)]
  have := w.toNat_lt
  omega

#print axioms decode_emit

end Fixture

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

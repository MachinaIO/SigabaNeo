import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionArguments

/-! # Thread-number arithmetic and shared addresses at loop entry -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec


set_option maxRecDepth 32768
set_option maxHeartbeats 6000000


variable {s : Shape} {i : ℕ}

theorem count_eq (s : Shape) :
    ((s.components <<< 1)%2^32+4294967295)%2^32 = Mode.first.number s := by
  change _ = 2*s.components-1
  rw [Nat.shiftLeft_eq]
  have := s.components_range
  omega

theorem tid_eq (hi : i < 256) : extend i = i := extend_eq (by omega)

theorem bitMask (hi : i < 256) :
    (i &&& 31)%2^32 = (low32 (u i &&& 31)).toNat := by
  rw [low32,UInt64.toNat_ofNat',UInt64.toNat_and,toNat_ofNat_lt (by omega)]
  change _ = ((i &&& 31)%2^32)%2^64
  omega

theorem writeSlot (hi : i < 256) :
    (1024+((((i%2^32) >>> 1) &&& 2147483632)%2^32))%2^32 =
      (low32 (1024+low32 (shrw 32 (u i) 1 &&& 2147483632))).toNat := by
  rw [low32,UInt64.toNat_ofNat',UInt64.toNat_add,low32,UInt64.toNat_ofNat',
    UInt64.toNat_and,shrw,UInt64.toNat_ofNat',toNat_ofNat_lt (by omega)]
  change _ = ((1024+(((((i%2^32) >>> 1)%2^64 &&& 2147483632)%2^32)%2^64))%2^64%2^32)%2^64
  rw [Nat.mod_eq_of_lt (show ((i%2^32) >>> 1) < 2^64 by rw [Nat.shiftRight_eq_div_pow];omega)]
  omega

theorem readSlot (hi : i < 256) :
    (1024+(i <<< 4)%2^32)%2^32 = (low32 (1024 + shl32 (u i) 4)).toNat := by
  rw [low32,UInt64.toNat_ofNat',UInt64.toNat_add,shl32,UInt64.toNat_ofNat',
    toNat_ofNat_lt (by omega)]
  change _ = ((1024+((i <<< 4)%2^32)%2^64)%2^64%2^32)%2^64
  omega


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

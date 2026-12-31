import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionRequest

/-!
# Reading an aligned word from the magnitude of the initial sum
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


def initialWord (v : ℤ) := v.toNat * 2^144

theorem pick {v : ℤ} (h : 0 ≤ v) (i : ℕ) :
    limb v (i+2) = u (Fixed.word (initialWord v) i) := by
  have pow : (2:ℤ)^(32*(i+2)) = 2^64 * 2^(32*i) := by
    rw [Nat.mul_add,pow_add,mul_comm]
  have eq : v * 2^208 / 2^(32*(i+2)) = v * 2^144 / 2^(32*i) := by
    rw [pow,← Int.ediv_ediv_of_nonneg (by decide),
      show (2:ℤ)^208 = 2^144 * 2^64 by decide,← mul_assoc,Int.mul_ediv_cancel _ (by decide)]
  unfold limb Fixed.word initialWord
  rw [eq]
  apply congrArg u
  apply Int.ofNat_inj.mp
  rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (by decide)),Int.natCast_mod,
      Int.natCast_div,Int.natCast_mul,Int.toNat_of_nonneg h,Int.natCast_pow,
      Int.natCast_pow,Int.natCast_pow]
  rfl

def tailRegs (v : ℤ) :=
  mulKeep (initialWord v) (limb v 0) (limb v 1) (limb v 10) 1572864 1572896

def opened (key draw : Buffer) (v : ℤ) : SymRegs :=
  (9,u key.addr + 43159624)::(14,u draw.addr + 1880064)::tailRegs v

theorem unpack {key draw : Buffer} {f : Data} (hd : 0 ≤ f.total) :
    Live (frameRegs key draw f) (opened key draw f.total) :=
  ⟨rfl,rfl,congrArg some (pick hd 0),congrArg some (pick hd 1),congrArg some (pick hd 2),
    congrArg some (pick hd 3),congrArg some (pick hd 4),congrArg some (pick hd 5),
    congrArg some (pick hd 6),congrArg some (pick hd 7),rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem wordFits {v : ℤ} (h : v < 2^112) : initialWord v < 2^256 := by
  unfold initialWord
  omega

theorem aligned (v : ℤ) : initialWord v % 2^144 = 0 := Nat.mul_mod_left _ _

def tooLarge (x : ℕ) : UInt64 := if x < 2^230 then 0 else 1

theorem largeTest {x : ℕ} (hx : x < 2^256) :
    (if (UInt64.ofNat 63).toNat % 2^32 < (u (Fixed.word x 7)).toNat % 2^32
       then (1:UInt64) else 0) = tooLarge x := by
  rw [word_nat,Nat.mod_eq_of_lt (Fixed.word_lt _ _)]
  change (if 63 < x / 2^224 % 2^32 then (1:UInt64) else 0) = _
  unfold tooLarge
  split_ifs <;> first | rfl | omega

namespace Stack

def left := written [field 0,field 1,field 2,field 3,field 4,field 5,field 6,field 7]
def right := written [field 8,field 9,field 10,field 11,field 12,field 13,field 14,field 15]

theorem storeLeft (key draw work coins : Buffer) (heap : List Alloc) (x : ℕ) (m : Mem)
    (i : ℕ) (hi : i < 8) :
    Store ((machine key draw work coins heap).env threadZero) (image x 256 m) (.sp .local)
      4 (1572864+4*i) (u (Fixed.word x i)).toNat (field i) := by
  apply store _ _ _ _ _ (by omega)
  rw [word_nat,Nat.mod_eq_of_lt (Fixed.word_lt _ _),words,ite_eq_left hi]

end Stack

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst

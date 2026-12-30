import PE.ExpLUT.GPU.Circuit.RingSpec
import SigabaNeoStd.Circuit.Unsigned.Share

namespace AdvancedCryptography.ExpLUT.GPU
open SigabaNeo SigabaNeo.Lattices
open Fixed Cslib
open Fixed.Unsigned (Word Context Flag)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

/-! NAND arithmetic for arbitrary Mersenne moduli. A k-bit all-ones
input also represents zero. Each reduction or product binds its intermediate
value once to avoid duplicating the circuit that computes it. -/

namespace RingSpec
variable (d : RingSpec) {C : Context} {n : ℕ}

abbrev Wire (C : Context) := Word C d.k

def scalar (z : ℕ) : d.Scalar := z

def lit (z : ℕ) : d.Wire C := .constant d.k z

theorem lit_eval (z : ℕ) (hz : z < d.q) (r : C.Input) :
    ((d.lit z).bits r).toNat = (d.scalar z).val := by
  rw [lit,Word.bits_constant,BitVec.toNat_ofNat,Nat.mod_eq_of_lt (hz.trans d.upper),
    scalar,ZMod.val_natCast_of_lt hz]

private def subtractIf (a q : Word C n) : d.Wire C :=
  (Word.choose (a.lt q) a (a.sub q)).slice 0 d.k

private theorem subtractIf_eval (a q : Word C n) (r : C.Input)
    (hq : (q.bits r).toNat = d.q) (ha : (a.bits r).toNat < 2*d.q) :
    ((d.subtractIf a q).bits r).toNat = (a.bits r).toNat % d.q := by
  have h := d.upper
  simp only [subtractIf,Word.bits_slice,Word.bits_choose,Word.test_lt,hq,decide_eq_true_eq,
    BitVec.extractLsb'_toNat,Nat.shiftRight_zero]
  split
  · rename_i lt
    rw [Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt (lt.trans h)]
  · rename_i le
    have ge : (q.bits r).toNat ≤ (a.bits r).toNat := by omega
    have hl : (a.bits r).toNat - d.q < d.q := by omega
    rw [Word.bits_sub,BitVec.toNat_sub_of_le (BitVec.le_def.mpr ge),hq,
      Nat.mod_eq_of_lt (hl.trans h),Nat.mod_eq_sub_mod (by omega : (a.bits r).toNat ≥ d.q),
      Nat.mod_eq_of_lt hl]

def reduce (a : Word C n) : d.Wire C :=
  a.share (Word.constant n d.q) (fun w q => d.subtractIf w q)

theorem reduce_eval (a : Word C n) (r : C.Input)
    (hn : d.k ≤ n) (ha : (a.bits r).toNat < 2*d.q) :
    ((d.reduce a).bits r).toNat = (d.scalar (a.bits r).toNat).val := by
  have hu := d.upper.trans_le (Nat.pow_le_pow_right (by decide) hn)
  rw [reduce,Word.bits_share,scalar,ZMod.val_natCast]
  exact d.subtractIf_eval _ _ _ (by
    change ((Word.constant n d.q : Word C n).bits r).toNat = d.q
    rw [Word.bits_constant,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hu]) ha

theorem normalize_eval (a : d.Wire C) (r : C.Input) :
    ((d.reduce a).bits r).toNat = (d.scalar (a.bits r).toNat).val := by
  have := d.lower
  have := d.radix
  have := (a.bits r).isLt
  exact d.reduce_eval a r le_rfl (by omega)

def plus (a b : d.Wire C) : d.Wire C :=
  d.reduce ((a.slice 0 (d.k+1)).add (b.slice 0 (d.k+1)))

theorem plus_eval (a b : d.Wire C) (r : C.Input) {x y : d.Scalar}
    (ha : (a.bits r).toNat = x.val) (hb : (b.bits r).toNat = y.val) :
    ((d.plus a b).bits r).toNat = (x+y).val := by
  have hu := x.val_lt
  have hv := y.val_lt
  have := d.upper
  have hh : (((a.slice 0 (d.k+1)).add (b.slice 0 (d.k+1))).bits r).toNat = x.val+y.val := by
    rw [Word.bits_add,BitVec.toNat_add,Word.bits_slice,Word.bits_slice,
      BitVec.extractLsb'_toNat,BitVec.extractLsb'_toNat,Nat.shiftRight_zero,Nat.shiftRight_zero,
      ha,hb,pow_succ,Nat.mod_eq_of_lt (by omega : x.val < 2^d.k*2),
      Nat.mod_eq_of_lt (by omega : y.val < 2^d.k*2),Nat.mod_eq_of_lt (by omega)]
  rw [plus,d.reduce_eval _ _ (by omega) (by rw [hh];omega),hh,scalar,ZMod.val_natCast,ZMod.val_add]

def minus (a : d.Wire C) : d.Wire C := d.reduce ((d.lit d.q).sub a)

theorem minus_eval (a : d.Wire C) (r : C.Input) {x : d.Scalar}
    (ha : (a.bits r).toNat = x.val) :
    ((d.minus a).bits r).toNat = (-x).val := by
  have hq : ((d.lit d.q).bits r).toNat = d.q := by
    rw [lit,Word.bits_constant,BitVec.toNat_ofNat,Nat.mod_eq_of_lt d.upper]
  have ge : a.bits r ≤ (d.lit d.q).bits r := by
    rw [BitVec.le_def,ha,hq]
    exact x.val_lt.le
  rw [minus,normalize_eval,Word.bits_sub,BitVec.toNat_sub_of_le ge,hq,ha,scalar,
    Nat.cast_sub x.val_lt.le,ZMod.natCast_self,ZMod.natCast_zmod_val,zero_sub]

def difference (a b : d.Wire C) : d.Wire C := d.plus a (d.minus b)

theorem difference_eval (a b : d.Wire C) (r : C.Input) {x y : d.Scalar}
    (ha : (a.bits r).toNat = x.val) (hb : (b.bits r).toNat = y.val) :
    ((d.difference a b).bits r).toNat = (x-y).val := by
  rw [difference,plus_eval _ _ _ _ ha (d.minus_eval b r hb),sub_eq_add_neg]

/-- Fold the high half into the low half using 2^k = 1 in the coefficient ring. -/
def fold (a : Word C (d.k+d.k)) : d.Wire C :=
  d.plus (d.reduce (a.slice 0 d.k)) (d.reduce (a.slice d.k d.k))

theorem fold_eval (a : Word C (d.k+d.k)) (r : C.Input) :
    ((d.fold a).bits r).toNat = (d.scalar (a.bits r).toNat).val := by
  have high : ((a.bits r).toNat / 2^d.k) < 2^d.k :=
    Nat.div_lt_of_lt_mul (by rw [← pow_add]; exact (a.bits r).isLt)
  rw [fold,d.plus_eval _ _ _ (d.normalize_eval _ r) (d.normalize_eval _ r),
    Word.bits_slice,Word.bits_slice,BitVec.extractLsb'_toNat,BitVec.extractLsb'_toNat,
    Nat.shiftRight_zero,Nat.shiftRight_eq_div_pow,Nat.mod_eq_of_lt high]
  have e := congrArg (fun n : ℕ => (n : d.Scalar)) (Nat.mod_add_div (a.bits r).toNat (2^d.k))
  have one : ((2^d.k : ℕ) : d.Scalar) = 1 := by
    rw [d.radix,Nat.cast_add,ZMod.natCast_self,zero_add,Nat.cast_one]
  rw [Nat.cast_add,Nat.cast_mul,one,one_mul] at e
  exact congrArg ZMod.val e

def times (a b : d.Wire C) : d.Wire C :=
  (a.fullMul b d.positive).share (.constant 1 0) (fun z _ => d.fold z)

theorem times_eval (a b : d.Wire C) (r : C.Input) {x y : d.Scalar}
    (ha : (a.bits r).toNat = x.val) (hb : (b.bits r).toNat = y.val) :
    ((d.times a b).bits r).toNat = (x*y).val := by
  rw [times,Word.bits_share]
  refine (d.fold_eval (Word.first C (d.k+d.k) 1) _).trans ?_
  change (d.scalar ((a.fullMul b d.positive).bits r).toNat).val = _
  rw [Word.bits_fullMul,ha,hb,scalar,Nat.cast_mul,ZMod.natCast_zmod_val,ZMod.natCast_zmod_val]

end RingSpec

end AdvancedCryptography.ExpLUT.GPU

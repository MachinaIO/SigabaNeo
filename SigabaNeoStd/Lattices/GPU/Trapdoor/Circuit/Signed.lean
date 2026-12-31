import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Inverse
import SigabaNeoStd.Lattices.GPU.Trapdoor.Recovery

/-!
# Signed lifts for the proposal and the output correction

Reduction subtracts the residue of the sign weight from the unsigned
residue. Recovery uses one limb for the narrower profiles. For two
limbs the canonical lift is bound once, before centering.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open PtxSym Transform Recovery
open SigabaNeo.Fixed.Unsigned (Word U64 Context)

variable {C : Context} {p : ℕ} {r : C.Input}

theorem Holds.bits {a : U64 C} {x : ZMod p} (h : Holds r a x) :
    a.bits r = BitVec.ofNat 64 x.val :=
  congrArg UInt64.toBitVec h

def signedResidue (p : ℕ) (a : U64 C) : U64 C :=
  a.share (.constant 0 0) fun x _ ↦
    let s := Word.choose (x.lt (.constant 64 (2^63))) (.constant 64 0)
      (.constant 64 (2^64 % p))
    Rns.subMod (UInt64.ofNat p) (Rns.rem (modNormParams p) x) s

theorem signedResidue_eq [Fact p.Prime] (t : Table p) (a : U64 C) (r : C.Input) :
    Holds r (signedResidue p a) ((a.bits r).toInt : ZMod p) := by
  rw [Holds, signedResidue]
  apply UInt64.toBitVec_inj.mp
  change (Word.share ..).bits r = _
  apply Word.share_eq
  intro D s x _ hx _
  rw [UInt64.toBitVec_ofNat']
  apply Holds.bits
  have h : Holds s (Rns.rem (modNormParams p) x) ((a.bits r).toNat : ZMod p) := by
    rw [Holds, Rns.rem_value, remWord64_eq_mod t.valid (by have := t.small; omega),
      ZMod.val_natCast, ← hx]
    rfl
  have hu : (x.lt (.constant 64 (2^63))).test s = decide (2 * (a.bits r).toNat < 2^64) := by
    rw [Word.test_lt, hx, Word.bits_constant, BitVec.toNat_ofNat]
    apply decide_eq_decide.mpr
    omega
  rw [BitVec.toInt_eq_toNat_cond]
  split
  next e =>
    rw [Int.cast_natCast]
    have hs : Holds s (Word.choose (x.lt (.constant 64 (2^63))) (.constant 64 0)
        (.constant 64 (2^64 % p))) (0 : ZMod p) := by
      simp only [Holds, Word.value_choose, hu, decide_eq_true e, ↓reduceIte, ZMod.val_zero]
      exact UInt64.toBitVec_inj.mp (Word.bits_constant _ _ _)
    simpa only [sub_zero] using minus t h hs
  next e =>
    rw [Int.cast_sub, Int.cast_natCast, Int.cast_natCast]
    refine minus t h ?_
    simp only [Holds, Word.value_choose, hu, decide_eq_false e, Bool.false_eq_true, ↓reduceIte,
      ZMod.val_natCast]
    exact UInt64.toBitVec_inj.mp (Word.bits_constant _ _ _)

theorem signed64 {x : ℤ} (h : |x| < 2^63) : (BitVec.ofInt 64 x).toInt = x := by
  rw [abs_lt] at h
  rw [BitVec.toInt_ofInt, Int.bmod_eq_of_le (by omega) (by omega)]

theorem ofInt_sub (n : ℕ) (x y : ℤ) :
    BitVec.ofInt n (x-y) = BitVec.ofInt n x - BitVec.ofInt n y := by
  rw [sub_eq_add_neg, BitVec.ofInt_add, BitVec.ofInt_neg, BitVec.sub_eq_add_neg]

def center (p : ℕ) (a : U64 C) : U64 C :=
  a.share (.constant 0 0) fun x _ ↦
    Word.choose ((Word.constant 64 (p/2)).lt x) (x.sub (.constant 64 p)) x

theorem center_eq {a : U64 C} {x p : ℕ} (hp : p < 2^64) (hx : x < p)
    (ha : a.bits r = BitVec.ofNat 64 x) :
    (center p a).bits r = BitVec.ofInt 64 (if (p:ℤ)/2 < x then (x:ℤ)-p else x) := by
  unfold center
  apply Word.share_eq
  intro D s u _ hu _
  rw [Word.bits_choose, Word.test_lt, Word.bits_sub, hu, ha, Word.bits_constant, Word.bits_constant,
    BitVec.toNat_ofNat, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : p/2 < 2^64),
    Nat.mod_eq_of_lt (hx.trans hp)]
  simp only [decide_eq_true_eq]
  split
  next h => rw [ite_eq_left (by omega), ofInt_sub, BitVec.ofInt_natCast, BitVec.ofInt_natCast]
  next h => rw [ite_eq_right (by omega), BitVec.ofInt_natCast]

def liftPair (x y : U64 C) : U64 C :=
  x.share y fun a b ↦
    let d := ((a.add (.constant 64 aux)).sub b).mul (.constant 64 9)
    a.add ((Word.constant 64 q).mul (Rns.rem (modNormParams aux) d))

theorem liftPair_eq {a b : U64 C} {x y : ℕ} (hx : x < q) (hy : y < aux)
    (ha : a.bits r = BitVec.ofNat 64 x) (hb : b.bits r = BitVec.ofNat 64 y) :
    (liftPair a b).bits r = BitVec.ofNat 64 (x + q * digit x y) := by
  unfold liftPair
  apply Word.share_eq
  intro D s u v hu hv
  have hd : ((((u.add (.constant 64 aux)).sub v).mul (.constant 64 9)).value s).toNat =
      (x+aux-y)*9 := by
    rw [Word.value_mul, UInt64.toNat_mul]
    change ((((u.add (.constant 64 aux)).sub v).bits s).toNat *
      ((Word.constant (C := D) 64 9).bits s).toNat) % 2^64 = _
    rw [Word.bits_sub, Word.bits_add, hu, hv, ha, hb, Word.bits_constant, Word.bits_constant,
      BitVec.toNat_sub, BitVec.toNat_add, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
      BitVec.toNat_ofNat, BitVec.toNat_ofNat]
    unfold aux q at *
    omega
  apply BitVec.eq_of_toNat_eq
  rw [Word.bits_add, hu, ha, BitVec.toNat_add]
  change (_ + ((Word.mul ..).value s).toNat) % 2^64 = _
  rw [Word.value_mul, UInt64.toNat_mul, Rns.rem_value, remWord64_eq_mod (by decide : 3 ≤ aux)
    (by decide), hd, ← digit_eq hx hy, UInt64.toNat_ofNat', Nat.mod_eq_of_lt
    ((digit_lt x y).trans (by decide : aux < 2^64))]
  change (_ + (((Word.constant (C := D) 64 q).bits s).toNat * _) % 2^64) % 2^64 = _
  rw [Word.bits_constant, BitVec.toNat_ofNat, BitVec.toNat_ofNat, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by decide : q < 2^64), Nat.add_mod_mod, Nat.mod_add_mod]

def reconstruct (a b : U64 C) : U64 C := center (q*aux) (liftPair a b)

theorem reconstruct_eq {a b : U64 C} {x y : ℕ} (hx : x < q) (hy : y < aux)
    (ha : a.bits r = BitVec.ofNat 64 x) (hb : b.bits r = BitVec.ofNat 64 y) :
    (reconstruct a b).bits r = BitVec.ofInt 64 (recover x y) := by
  have hh : x + q * digit x y < q * aux := by
    have h := (lift_range hx y).2
    unfold lift at h
    exact_mod_cast h
  rw [reconstruct, center_eq (by decide : q * aux < 2^64) hh (liftPair_eq hx hy ha hb)]
  simp only [Nat.cast_mul, Nat.cast_add, recover, lift]
  rfl

def finish (b w : ℕ) (x y : U64 C) : U64 C :=
  if corrections b w = 1 then center q x else reconstruct x y

theorem finish_eq (b w : ℕ) {a d : U64 C} {x y : ℕ} (hx : x < q) (hy : y < aux)
    (ha : a.bits r = BitVec.ofNat 64 x) (hd : d.bits r = BitVec.ofNat 64 y) :
    (finish b w a d).bits r = BitVec.ofInt 64 (Recovery.finish b w x y) := by
  rw [finish, Recovery.finish]
  split
  · rw [center_eq (by decide : q < 2^64) hx ha, centered, i32_eq (hx.trans (by decide)),
      i32_eq (by decide : q < 2^31)]
    congr 1
    unfold q
    split <;> split <;> omega
  · exact reconstruct_eq hx hy ha hd

end SigabaNeo.Lattices.GPU.Trapdoor.Gates

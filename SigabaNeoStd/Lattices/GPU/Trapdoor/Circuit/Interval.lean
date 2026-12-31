import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Scalar
import SigabaNeoStd.Lattices.GPU.Trapdoor.Decision

/-!
# Refining the acceptance interval

Both endpoints are integer words. Contraction rounds up after the
36-bit shift. A 26-bit prefix can settle a round immediately. An
undecided test uses the very same 192-bit coin for both endpoints.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)
open Double

set_option exponentiation.threshold 1024

variable {C : Context} {r : C.Input} {k s t x y : ℕ} {c : ComparisonCoin}

def shrink (a : Word C 256) (b : U64 C) : Word C 256 :=
  let p := a.fullMul (b.slice 0 256) (by decide)
  (p.add (.constant 512 (2^36-1))).slice 36 256

theorem shrink_eq {a : Word C 256} {b : U64 C}
    (ha : (a.bits r).toNat = x) (hb : (b.bits r).toNat = y) (hy : y ≤ 2^36) :
    ((shrink a b).bits r).toNat = contract x y := by
  have hx : x < 2^256 := ha ▸ (a.bits r).isLt
  have hp : x*y < 2^292 :=
    (Nat.mul_le_mul_left _ hy).trans_lt (Nat.mul_lt_mul_of_pos_right hx (by positivity))
  rw [shrink, slice_nat, Word.bits_add, BitVec.toNat_add, Word.bits_fullMul, ha, slice_nat, hb,
    pow_zero, Nat.div_one, Nat.mod_eq_of_lt (by omega : y < 2^256), Word.bits_constant,
    BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide : 2^36-1 < 2^512),
    Nat.mod_eq_of_lt (by omega : x*y+(2^36-1) < 2^512), contract]
  have ht := Nat.mul_le_mul_left x hy
  split <;> omega

def lower (v : Word C 256) : Word C 256 :=
  Word.choose (v.lt (.constant 256 256)) (.constant 256 0) (v.sub (.constant 256 256))

def upperBound (v u : Word C 256) : Word C 256 :=
  (v.add u).add (.constant 256 256)

theorem lower_eq {v : Word C 256} (hv : (v.bits r).toNat = x) :
    ((lower v).bits r).toNat = x-256 := by
  have hx : x < 2^256 := hv ▸ (v.bits r).isLt
  simp only [lower, Word.bits_choose, Word.test_lt, Word.bits_constant, Word.bits_sub, hv,
    BitVec.toNat_ofNat, decide_eq_true_eq]
  split <;> simp only [BitVec.toNat_ofNat, BitVec.toNat_sub, hv] <;> omega

theorem upperBound_eq {v u : Word C 256} (hv : (v.bits r).toNat = x)
    (hu : (u.bits r).toNat = y) (hl : x+y+256 < 2^256) :
    ((upperBound v u).bits r).toNat = x+y+256 := by
  rw [upperBound, Word.bits_add, Word.bits_add, Word.bits_constant, BitVec.toNat_add,
    BitVec.toNat_add, hv, hu, BitVec.toNat_ofNat]
  omega

def audit (k : ℕ) (last : Bool) (lo hi : Word C 256) (a : Word C 192) : Word C 2 :=
  let take := a.lt (cutoff hi (.lit 0))
  if last then (flagWord take).slice 0 2 else
  if k = 0 then .constant 2 2 else
    Word.choose take (.constant 2 1)
      (Word.choose (a.lt (cutoff lo (.lit 0))) (.constant 2 2) (.constant 2 0))

def compareInterval (k : ℕ) (last : Bool) (lo hi : Word C 256) (a : Word C 192) : Word C 2 :=
  let fast := Binary.compare (Binary.endpoints lo hi) (.lit 0) (a.slice 166 26)
  fast.share (audit k last lo hi a) fun x y ↦ Word.choose (isSet x 1) y x

def audited (k : ℕ) (last : Bool) (d : Decision.Bounds) (c : ComparisonCoin) : Option Bool :=
  if last then some (decide (c.val < Fixed.cutoff d.hi 0)) else
  if k = 0 then none else
    if c.val < Fixed.cutoff d.hi 0 then some true else
    if Fixed.cutoff d.lo 0 ≤ c.val then some false else none

noncomputable def decisionAt (k : ℕ) (last : Bool) (d : Decision.Bounds) (c : ComparisonCoin) :=
  match PTX.quick d (highBits c) with
  | some a => some a
  | none => audited k last d c

variable {d : Decision.Bounds} {lo hi : Word C 256} {a : Word C 192}

theorem audit_eq (k : ℕ) (last : Bool)
    (hl : (lo.bits r).toNat = d.lo) (hh : (hi.bits r).toNat = d.hi)
    (ha : (a.bits r).toNat = c.val) :
    (audit k last lo hi a).bits r = Binary.code (audited k last d c) := by
  have hz : ((Word.lit (C := C) 0).bits r).toNat = 0 :=
    congrArg UInt64.toNat (Word.value_lit _ _)
  have he : ((a.lt (cutoff hi (.lit 0))).test r) = decide (c.val < Fixed.cutoff d.hi 0) := by
    rw [Word.test_lt, ha, cutoff_eq hh hz (by decide)]
  cases last
  · simp only [audit, audited, Bool.false_eq_true, ↓reduceIte]
    split
    · rw [Word.bits_constant]; rfl
    · simp only [Word.bits_choose, he, Word.test_lt, ha, cutoff_eq hl hz (by decide),
        decide_eq_true_eq, Word.bits_constant]
      split
      · rfl
      · split
        · next h => rw [ite_eq_right (not_le.mpr h)]; rfl
        · next h => rw [ite_eq_left (not_lt.mp h)]; rfl
  · simp only [audit, audited, ↓reduceIte, Word.bits_slice, flagWord_eq, he]
    cases decide (c.val < Fixed.cutoff d.hi 0) <;> rfl

theorem compareInterval_eq (k : ℕ) (last : Bool)
    (hl : (lo.bits r).toNat = d.lo) (hh : (hi.bits r).toNat = d.hi)
    (ha : (a.bits r).toNat = c.val)
    (hu : d.hi / 2^192 + 1 < 2^64) (he : Decision.value d.lo ≤ Decision.value d.hi) :
    (compareInterval k last lo hi a).bits r = Binary.code (decisionAt k last d c) := by
  have hp : ((a.slice 166 26).bits r).toNat = (highBits c).val := by
    rw [slice_nat, ha]
    exact Nat.mod_eq_of_lt (highBits c).isLt
  unfold compareInterval
  apply Word.share_eq
  intro D s x y hx hy
  rw [Word.bits_choose, isSet_eq, hx, hy, Binary.quick_eq hl hh hu he hp, audit_eq k last hl hh ha,
    decisionAt]
  cases PTX.quick d (highBits c) with
  | none => rfl
  | some v => cases v <;> rfl

def decideRound (k fuel : ℕ) (lo hi : Word C 256) (a : Word C 192)
    (later : Word C 1) : Word C 1 :=
  (compareInterval k (decide (fuel = 0)) lo hi a).share later fun v t ↦
    Word.choose (isSet v 1) t (v.slice 0 1)

private theorem force_yes (b : Bool) (t : BitVec 1) :
    (if (Binary.code (some b)).toNat.testBit 1 then t
      else (Binary.code (some b)).extractLsb' 0 1) = BitVec.ofBool b := by
  cases b <;> rw [ite_eq_right (by decide)] <;> decide

theorem decideRound_eq {bd : ℕ → Decision.Bounds} {k fuel : ℕ}
    (hl : (lo.bits r).toNat = (bd k).lo) (hh : (hi.bits r).toNat = (bd k).hi)
    (ha : (a.bits r).toNat = c.val) (hu : (bd k).hi / 2^192 + 1 < 2^64)
    (he : Decision.value (bd k).lo ≤ Decision.value (bd k).hi)
    {later : Word C 1}
    (hnext : ∀ n, fuel = n+1 →
      later.bits r = BitVec.ofBool (Decision.rounds bd c (k+1) n)) :
    (decideRound k fuel lo hi a later).bits r =
      BitVec.ofBool (Decision.rounds bd c k fuel) := by
  unfold decideRound
  apply Word.share_eq
  intro D s v t hv ht
  rw [Word.bits_choose, isSet_eq, Word.bits_slice, hv, ht, compareInterval_eq _ _ hl hh ha hu he]
  cases fuel with
  | zero =>
    simp only [Decision.rounds, decisionAt, audited, decide_true, ↓reduceIte]
    cases PTX.quick (bd k) (highBits c) with
    | some r => exact force_yes r _
    | none => exact force_yes _ _
  | succ n =>
    rw [hnext n rfl, Decision.rounds, decisionAt]
    cases PTX.quick (bd k) (highBits c) with
    | some r => exact force_yes r _
    | none =>
      simp only [audited, Nat.succ_ne_zero, decide_false, Bool.false_eq_true, ↓reduceIte,
        Option.getD_none]
      by_cases h0 : k = 0
      · rw [ite_eq_left h0, ite_eq_left h0]
        rfl
      rw [ite_eq_right h0, ite_eq_right h0]
      by_cases ht : c.val < Fixed.cutoff (bd k).hi 0
      · rw [ite_eq_left ht, ite_eq_left ht]
        exact force_yes _ _
      rw [ite_eq_right ht, ite_eq_right ht]
      by_cases hn : Fixed.cutoff (bd k).lo 0 ≤ c.val
      · rw [ite_eq_left hn, ite_eq_left hn]
        exact force_yes _ _
      rw [ite_eq_right hn, ite_eq_right hn]
      rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Gates

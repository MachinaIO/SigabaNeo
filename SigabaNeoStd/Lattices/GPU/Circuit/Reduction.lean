import SigabaNeoStd.Lattices.GPU.Run.Table
import SigabaNeoStd.Circuit.Unsigned.Share
import SigabaNeoStd.Lattices.GPU.Circuit.Instructions
import SigabaNeoStd.Lattices.GPU.Run.RnsWords

/-! # The reciprocal-based two-limb reduction in upstream

Both correction subtractions and the carry out of the low limb matter. These
equalities apply before imposing any range condition on the input words.
-/
namespace SigabaNeo.Lattices.GPU.Rns
open Fixed.Unsigned (Word Flag U64 Context)
open PtxSym

variable {C : Context}

def le (a b : U64 C) : Flag C := (b.lt a).inv

theorem test_le (a b : U64 C) (x : C.Input) :
    (le a b).test x = decide ((a.value x).toNat ≤ (b.value x).toNat) := by
  rw [le, Flag.test_inv, Word.value_lt]
  apply Bool.eq_iff_iff.mpr
  simp

def bit (cond : Flag C) : U64 C := Word.choose cond (.lit 1) (.lit 0)

theorem value_bit (cond : Flag C) (x : C.Input) :
    (bit cond).value x = if cond.test x then 1 else 0 := by
  rw [bit, Word.value_choose, Word.value_lit, Word.value_lit]

private def correction (d : UInt64) (hi lo : U64 C) : U64 C :=
  Word.choose (((hi.eq (.lit 0)).inv).or (le (.lit d) lo)) (.lit d) (.lit 0)

private theorem correction_value (d : UInt64) (hi lo : U64 C) (x : C.Input) :
    (correction d hi lo).value x =
    if (hi.value x != 0 || decide (d.toNat ≤ (lo.value x).toNat)) then d else 0 := by
  have hz (w : UInt64) : (!decide (w = 0)) = (w != 0) := by
    apply Bool.eq_iff_iff.mpr
    simp
  simp only [correction, Word.value_choose, Word.value_lit, Flag.test_or, test_le,
    Flag.test_inv, Word.value_eq, hz]

def shift (a : U64 C) (s : UInt64) : U64 C := a.shr (s.toNat % 64)

theorem shift_value (a : U64 C) (s : UInt64) (x : C.Input) :
    (shift a s).value x = a.value x >>> s := by
  apply UInt64.toNat_inj.mp
  rw [shift, Word.value_shr, UInt64.toNat_ofNat', UInt64.toNat_shiftRight]
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.shiftRight_le ..) (a.value x).toNat_lt)

private def finish (s d : UInt64) (hi lo : U64 C) : U64 C :=
  let sub := correction d hi lo
  let hi' := hi.sub (bit (lo.lt sub))
  let lo' := lo.sub sub
  shift (lo'.sub (correction d hi' lo')) (s &&& 63)

private def estimate (s d v : UInt64) (u₁ u₀ : U64 C) : U64 C :=
  let qLo := u₁.mul (.lit v)
  let carry := bit ((qLo.add u₀).lt qLo)
  let est := ((u₁.high (.lit v)).add u₁).add carry
  let pLo := est.mul (.lit d)
  let hi := (u₁.sub (est.high (.lit d))).sub (bit (u₀.lt pLo))
  hi.share (u₀.sub pLo) (finish s d)

def reduce (p : ModNormParams) (hi lo : U64 C) : U64 C :=
  hi.share lo (estimate p.s p.d p.v)

set_option maxHeartbeats 1400000 in
theorem reduce_value (p : ModNormParams) (hi lo : U64 C) (x : C.Input) :
    (reduce p hi lo).value x = remU128NormLimb (hi.value x) (lo.value x) p.s p.d p.v := by
  simp only [reduce, estimate, finish, Word.value_share, Word.value_first, Word.value_second,
    shift_value, correction_value, value_bit, Word.value_lt, decide_eq_true_eq, Word.value_lit,
    Word.value_sub, Word.value_add, Word.value_mul, Word.value_high, remU128NormLimb,
    ofNat_mul_toNat]

def rem (p : ModNormParams) (a : U64 C) : U64 C :=
  reduce p (a.high (.lit p.pow2s)) (a.mul (.lit p.pow2s))

theorem rem_value (p : ModNormParams) (a : U64 C) (x : C.Input) :
    (rem p a).value x = remWord64 p.pow2s p.s p.d p.v (a.value x) := by
  simp only [rem, reduce_value, Word.value_mul, Word.value_lit, Word.value_high, remWord64]

def normalize (p : ModNormParams) (hi lo : U64 C) : U64 C :=
  reduce p ((hi.mul (.lit p.pow2s)).add (lo.high (.lit p.pow2s))) (lo.mul (.lit p.pow2s))

theorem normalize_value (p : ModNormParams) (hi lo : U64 C) (x : C.Input) :
    (normalize p hi lo).value x = remU128NormLimb
      (hi.value x * p.pow2s + hi64 (lo.value x) p.pow2s)
      (lo.value x * p.pow2s) p.s p.d p.v := by
  simp only [normalize, reduce_value, Word.value_add, Word.value_mul, Word.value_lit, value_hi]

def mulMod (p : ModNormParams) (a b : U64 C) : U64 C :=
  a.share b fun u v => normalize p (u.high v) (u.mul v)

theorem mulMod_value (p : ModNormParams) (a b : U64 C) (x : C.Input) :
    (mulMod p a b).value x = mulRemWord64 p.pow2s p.s p.d p.v (a.value x) (b.value x) := by
  simp only [mulMod, Word.value_share, Word.value_first, Word.value_second, normalize_value,
    Word.value_high, Word.value_mul, hi64, mulRemWord64]

/-- Conditional subtraction with either a wire or a constant modulus. -/
def correctNet (q z : U64 C) : U64 C :=
  q.share z fun m v => v.sub (Word.choose (v.lt m) (.lit 0) m)

theorem value_correctNet (q z : U64 C) (x : C.Input) :
    (correctNet q z).value x = correct (q.value x) (z.value x) := by
  simp only [correctNet, correct, Word.value_share, Word.value_sub, Word.value_choose,
    Word.value_lt, Word.value_lit, Word.value_first, Word.value_second]
  exact congrArg (fun t => z.value x - t) (if_congr decide_eq_true_iff rfl rfl)

def addMod (q : UInt64) (a b : U64 C) : U64 C := correctNet (.lit q) (a.add b)

def subMod (q : UInt64) (a b : U64 C) : U64 C :=
  a.share b fun u v => (u.sub v).add (Word.choose (u.lt v) (.lit q) (.lit 0))

theorem addMod_value (q : UInt64) (a b : U64 C) (x : C.Input) :
    (addMod q a b).value x =
      let z := a.value x + b.value x
      z - (if z.toNat < q.toNat then 0 else q) := by
  simp only [addMod, value_correctNet, Word.value_lit, Word.value_add, correct]

theorem subMod_value (q : UInt64) (a b : U64 C) (x : C.Input) :
    (subMod q a b).value x = a.value x - b.value x +
      (if (a.value x).toNat < (b.value x).toNat then q else 0) := by
  simp only [subMod, Word.value_share, Word.value_add, Word.value_sub, Word.value_choose,
    Word.value_lt, Word.value_lit, Word.value_first, Word.value_second]
  exact congrArg (fun z => a.value x - b.value x + z) (if_congr (decide_eq_true_iff) rfl rfl)

end SigabaNeo.Lattices.GPU.Rns

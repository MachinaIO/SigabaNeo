import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Binary
import SigabaNeoStd.Lattices.GPU.Trapdoor.Inputs

/-!
# Products, fused differences and public constants

The exact product keeps all low bits until the single rounding point.
The two directed reciprocals used by the gadget sampler depend only
on the public radix and the digit index.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates.Binary

open Double
open SigabaNeo.Fixed.Unsigned (Word Context)

set_option exponentiation.threshold 2400

variable {C : Context} {r : C.Input} {x y : ℝ} {a b : Value C}

theorem Has.copy {D : Context} {s : D.Input} {v : Value D} (h : Has r a x)
    (hv : v.bits s = a.bits r) : Has s v x := by rw [Has, hv]; exact h

theorem Has.nonneg (h : Has r a x) : 0 ≤ x :=
  nonneg_of_mul_nonneg_left (h ▸ Nat.cast_nonneg (α := ℝ) (a.bits r).toNat : 0 ≤ x*2^576)
    (by positivity)

theorem Has.lt (ha : Has r a x) (hb : Has r b y) :
    (a.lt b).test r = true ↔ x < y := by
  rw [Word.test_lt, decide_eq_true_eq, ← Nat.cast_lt (α := ℝ), ha, hb,
    mul_lt_mul_iff_left₀ (by positivity : (0:ℝ) < 2^576)]

def times (u : Bool) (a b : Value C) := round u (a.fullMul b (by decide))

def fused (u : Bool) (a b : Value C) :=
  round u ((Word.constant 2304 (2^1152)).sub (a.fullMul b (by decide)))

theorem product (ha : Has r a x) (hb : Has r b y) :
    Exact r (a.fullMul b (by decide)) (x*y) := by
  rw [Exact, Word.bits_fullMul, Nat.cast_mul, ha, hb,
    mul_mul_mul_comm, ← pow_add]

theorem times_eq (u : Bool) (ha : Has r a x) (hb : Has r b y)
    (hx : InRange (x*y)) :
    Has r (times u a b) (if u then up (x*y) else down (x*y)) :=
  round_eq u (product ha hb) hx

theorem fused_eq (u : Bool) (ha : Has r a x) (hb : Has r b y)
    (hx : 1/2^512 ≤ 1-x*y ∧ 1-x*y ≤ 2^512) :
    Has r (fused u a b) (if u then up (1-x*y) else down (1-x*y)) := by
  apply round_eq _ _ (Or.inr hx)
  have hu : x*y ≤ 1 := sub_nonneg.mp ((by positivity : (0:ℝ) ≤ 1/2^512).trans hx.1)
  have he : ((Word.constant (C := C) 2304 (2^1152)).bits r).toNat = 2^1152 := by
    rw [Word.bits_constant, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by decide)]
  have hv : ((a.fullMul b (by decide)).bits r).toNat ≤ 2^1152 := by
    have hl := mul_le_mul_of_nonneg_right hu (show (0:ℝ) ≤ 2^1152 by positivity)
    rw [← show _ = x*y * 2^1152 from product ha hb, one_mul] at hl
    exact_mod_cast hl
  have hp : ((a.fullMul b (by decide)).bits r).toNat ≤
      ((Word.constant (C := C) 2304 (2^1152)).bits r).toNat := he.symm ▸ hv
  rw [Exact, sub_nat hp, Nat.cast_sub hp, he, Nat.cast_pow, Nat.cast_ofNat,
    show _ = x*y * 2^1152 from product ha hb, sub_mul, one_mul]

/-- Exact change of binary point for a decoded significand. -/
private theorem scaled {n : ℕ} {e : ℤ} (hn : n < 2^53)
    (hv : x = (n:ℝ) * 2^e) {k j : ℕ} (hk : j + 53 ≤ k) (hx : x = 0 ∨ 1/2^j ≤ x) :
    (↑(n * 2^(e+k).toNat:ℕ) : ℝ) = x*2^k := by
  rcases hx with hx | hx
  · have hz : (n:ℝ) = 0 := (mul_eq_zero.mp (hv.symm.trans hx)).resolve_right (by positivity)
    rw [show n = 0 by exact_mod_cast hz, zero_mul, Nat.cast_zero, hx, zero_mul]
  have hu : (2:ℝ)^(-(j:ℤ)) < 2^((53:ℤ)+e) := by
    rw [zpow_add₀ (by norm_num)]
    have he : (2:ℝ)^(-(j:ℤ)) = 1/2^j := by rw [zpow_neg, zpow_natCast, ← one_div]
    rw [he]
    refine hx.trans_lt (hv.trans_lt ?_)
    exact mul_lt_mul_of_pos_right (by exact_mod_cast hn : (n:ℝ) < 2^53) (by positivity)
  have := (zpow_lt_zpow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp hu
  rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ← zpow_natCast,
    Int.toNat_of_nonneg (by omega), zpow_add₀ (by norm_num), zpow_natCast, hv, mul_assoc]

theorem shrink {w k : ℕ} (ha : Has r a x) (h : Represents false w x)
    (hx : x = 0 ∨ 1/2^1 ≤ x) (hk : k ≤ 64) :
    Has r (a.slice k 1152) (x / 2^k) := by
  obtain ⟨n,e,he,hv⟩ := h
  have hs := scaled (significand_lt he) hv (k := 576-k) (by omega) hx
  have hm : (a.bits r).toNat = n * 2^(e+↑(576-k:ℕ)).toNat * 2^k := by
    apply (Nat.cast_inj (R := ℝ)).mp
    rw [ha, Nat.cast_mul, hs, Nat.cast_pow, Nat.cast_ofNat, mul_assoc, ← pow_add,
      Nat.sub_add_cancel (by omega)]
  unfold Has
  rw [slice_nat, Nat.mod_eq_of_lt ((Nat.div_le_self _ _).trans_lt (a.bits r).isLt),
    hm, Nat.mul_div_cancel _ (by positivity), hs, pow_sub₀ _ (by norm_num : (2:ℝ) ≠ 0) (by omega)]
  ring

def publicScaled (w : ℕ) : ℕ :=
  match Lachesis.Float.f64.ex false w with
  | .num _ n _ e => n*2^(e+576).toNat
  | _ => 0

def publicValue (w : ℕ) : Value C := .constant _ (publicScaled w)

theorem publicScaled_eq {w : ℕ} (h : Represents false w x) (hx : InRange x) :
    (publicScaled w:ℝ) = x*2^576 ∧ publicScaled w < 2^1152 := by
  obtain ⟨n,e,he,hv⟩ := h
  have hs := scaled (significand_lt he) hv (k := 576) (j := 512) (by decide) (hx.imp_right And.left)
  have hu : x ≤ 2^512 := hx.elim (fun e ↦ by rw [e]; positivity) And.right
  have hlt : n * 2^(e+576).toNat < 2^1152 := by
    have hh := mul_le_mul_of_nonneg_right hu (show (0:ℝ) ≤ 2^576 by positivity)
    have h' := hs.trans_le hh
    have hn : n * 2^(e+576).toNat ≤ 2^512 * 2^576 := by exact_mod_cast h'
    exact hn.trans_lt (by decide)
  rw [publicScaled,he]
  exact ⟨hs,hlt⟩

theorem publicValue_eq {w : ℕ} (h : Represents false w x) (hx : InRange x) (r : C.Input) :
    Has r (publicValue w) x := by
  obtain ⟨hs,hlt⟩ := publicScaled_eq h hx
  rw [Has,publicValue,Word.bits_constant,BitVec.toNat_ofNat,Nat.mod_eq_of_lt hlt,hs]

theorem coefficient_eq {w : ℕ} (hl : 2^52 ≤ w) (hu : w / 2^52 ≤ 1075)
    (hw : 1/2^16 ≤ bits w ∧ bits w ≤ 1/5000) (r : C.Input) :
    Has r (publicValue w) (bits w) :=
  publicValue_eq (coefficient hl hu) (.inr ⟨le_trans (by norm_num) hw.1,hw.2.trans (by norm_num)⟩) r

end SigabaNeo.Lattices.GPU.Trapdoor.Gates.Binary

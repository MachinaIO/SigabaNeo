import PE.ExpLUT.Component
import SigabaNeoStd.Circuit.Ops.Mux
import PE.ExpLUT.Impl.Box.Basic

/-!
# The box test on words

The arithmetic behind the `InBox` machine. For `K ≥ 1` and a coefficient `x < 2^K` read modulo
`q = 2^K − 1`, the centered absolute value is `x` when the first bit of `x` is `0` and the
complement `2^K − 1 − x` otherwise (`zabs_eq`): a word `absW` below `2^{K−1}`. The bound
`T = 2^{B−1} − 1 − 2^C` of the small box is compared through the `K`-bit word `tw B C K` whose
bit `p` (from the least significant) is `C < B − 1 ∧ p < B − 1 ∧ p ≠ C` (`bitsVal_tw`): for
`a < 2^{K−1}`, `a ≤ T` iff the word is not below `a` (`le_T_iff`). Together:
`inBoxCoef K B C x = ¬ (tw B C K < absW x)` (`inBoxCoef_eq`).
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Lattices

namespace InBoxTM

/-! ### The threshold word -/

/-- Bit `p` of the threshold word. -/
def tbit (B C p : ℕ) : Bool := decide (C < B - 1) && decide (p < B - 1) && decide (p ≠ C)

/-- The threshold word of `p` bits, most significant first. -/
def tw (B C : ℕ) : ℕ → List Bool
  | 0 => []
  | p + 1 => tbit B C p :: tw B C p

@[simp] theorem length_tw (B C p : ℕ) : (tw B C p).length = p := by
  induction p with
  | zero => rfl
  | succ p ih => simp [tw, ih]

theorem two_pow_add_one_le {C p : ℕ} (h : C < p) : 2 ^ C + 1 ≤ 2 ^ p := by
  have h1 : 2 ^ (C + 1) ≤ 2 ^ p := Nat.pow_le_pow_right (by norm_num) h
  have h2 : 1 ≤ 2 ^ C := Nat.one_le_two_pow
  rw [pow_succ] at h1; omega

theorem bitsVal_tw (B C : ℕ) : ∀ p : ℕ, bitsVal (tw B C p) =
    if C < B - 1 then 2 ^ (min p (B - 1)) - 1 - (if C < p then 2 ^ C else 0) else 0
  | 0 => by simp [tw, bitsVal]
  | p + 1 => by
    rw [tw, bitsVal, length_tw, bitsVal_tw B C p]
    have hp1 : 1 ≤ 2 ^ p := Nat.one_le_two_pow
    have hps : 2 ^ (p + 1) = 2 * 2 ^ p := by rw [pow_succ]; ring
    by_cases hg : C < B - 1
    · simp only [if_pos hg]
      by_cases hpB : p < B - 1
      · rw [show min (p + 1) (B - 1) = p + 1 by omega, show min p (B - 1) = p by omega, hps]
        by_cases hpC : p = C
        · subst hpC
          simp [tbit, hg, hpB]
          omega
        · rcases Nat.lt_or_ge C p with hCp | hCp
          · have := two_pow_add_one_le hCp
            simp [tbit, hg, hpB, hpC, hCp, show C < p + 1 by omega]
            omega
          · simp [tbit, hg, hpB, hpC, show ¬ C < p by omega, show ¬ C < p + 1 by omega]
            omega
      · rw [show min (p + 1) (B - 1) = B - 1 by omega, show min p (B - 1) = B - 1 by omega]
        simp [tbit, hg, hpB, show C < p by omega, show C < p + 1 by omega]
    · simp [tbit, hg]

/-- **The threshold comparison**: for `a < 2^{K−1}`, `a ≤ 2^{B−1} − 1 − 2^C` iff the threshold
word of `K` bits is not below `a`. -/
theorem le_T_iff (B C K a : ℕ) (ha : a < 2 ^ (K - 1)) (hK : 1 ≤ K) :
    decide (a ≤ 2 ^ (B - 1) - 1 - 2 ^ C) = !decide (bitsVal (tw B C K) < a) := by
  rw [bitsVal_tw]
  by_cases hg : C < B - 1
  · rw [if_pos hg]
    by_cases hBK : B - 1 ≤ K
    · rw [show min K (B - 1) = B - 1 by omega, if_pos (by omega)]
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      omega
    · rw [show min K (B - 1) = K by omega]
      have hK1 : 2 ^ K = 2 * 2 ^ (K - 1) := by
        rw [← pow_succ']; congr 1; omega
      have hB1 : 2 ^ (B - 1) = 2 * 2 ^ (B - 2) := by
        rw [← pow_succ']; congr 1; omega
      have hCB : 2 ^ C ≤ 2 ^ (B - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hKB : 2 ^ (K - 1) ≤ 2 ^ (B - 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hT : a ≤ 2 ^ (B - 1) - 1 - 2 ^ C := by omega
      have hw : a ≤ 2 ^ K - 1 - (if C < K then 2 ^ C else 0) := by
        split_ifs with hCK
        · have : 2 ^ C ≤ 2 ^ (K - 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
          omega
        · omega
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
      exact ⟨fun _ => Nat.not_lt.mpr hw, fun _ => hT⟩
  · rw [if_neg hg]
    have hle : 2 ^ (B - 1) ≤ 2 ^ C := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [show 2 ^ (B - 1) - 1 - 2 ^ C = 0 by omega]
    by_cases h : a = 0 <;> simp [h] <;> omega

/-! ### The centered absolute value -/

/-- The word of the centered absolute value: the complement when the first bit is set. -/
def absW (l : List Bool) : List Bool := if hd l = true then l.map not else l

theorem bitsVal_map_not : ∀ l : List Bool, bitsVal (l.map not) + bitsVal l = 2 ^ l.length - 1
  | [] => rfl
  | b :: l => by
    have ih := bitsVal_map_not l
    have h1 : 1 ≤ 2 ^ l.length := Nat.one_le_two_pow
    simp only [List.map_cons, bitsVal, List.length_map, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

@[simp] theorem length_absW (l : List Bool) : (absW l).length = l.length := by
  unfold absW; split_ifs <;> simp

theorem bitsBE_cons (K x : ℕ) (hx : x < 2 ^ (K + 1)) :
    Component.bitsBE (K + 1) x = decide (2 ^ K ≤ x) :: Component.bitsBE K x := by
  rw [bitsBE_succ]
  congr 1
  have h := bitsVal_bitsBE (K + 1) x
  rw [bitsBE_succ, bitsVal, Component.length_bitsBE, bitsVal_bitsBE, Nat.mod_eq_of_lt hx] at h
  have hlt := Nat.mod_lt x (Nat.two_pow_pos K)
  cases hb : x.testBit K <;> simp [hb] at h ⊢ <;> omega

/-- **The centered absolute value** of a coefficient read modulo `2^K − 1`, and its bound. -/
theorem zabs_eq (K x : ℕ) (hK : 1 ≤ K) (hx : x < 2 ^ K) :
    zabs ((x : ℕ) : ZMod (modQ K)) = bitsVal (absW (Component.bitsBE K x)) ∧
      bitsVal (absW (Component.bitsBE K x)) < 2 ^ (K - 1) := by
  obtain ⟨K, rfl⟩ : ∃ K', K = K' + 1 := ⟨K - 1, by omega⟩
  simp only [Nat.add_sub_cancel]
  have hq : modQ (K + 1) = 2 * 2 ^ K - 1 := by simp only [modQ, pow_succ]; ring_nf
  have hp1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  have : NeZero (modQ (K + 1)) := ⟨by rw [hq]; omega⟩
  rw [bitsBE_cons K x hx]
  have hv := bitsVal_bitsBE K x
  have hl := bitsVal_map_not (Component.bitsBE K x)
  rw [Component.length_bitsBE] at hl
  have hlt := Nat.mod_lt x (Nat.two_pow_pos K)
  by_cases hb : 2 ^ K ≤ x
  · have hxm : x % 2 ^ K = x - 2 ^ K := by
      rw [Nat.mod_eq_sub_mod hb, Nat.mod_eq_of_lt (by rw [pow_succ] at hx; omega)]
    simp only [absW, hb, decide_true, hd_cons, ↓reduceIte, List.map_cons, Bool.not_true,
      bitsVal_cons_false]
    rw [hv, hxm] at hl
    refine ⟨?_, by omega⟩
    by_cases hxq : x = modQ (K + 1)
    · have h0 : ((x : ℕ) : ZMod (modQ (K + 1))) = 0 := by rw [hxq, ZMod.natCast_self]
      rw [h0]
      rw [hq] at hxq
      simp [zabs]; omega
    · have hxq' : x < modQ (K + 1) := by rw [hq] at hxq ⊢; rw [pow_succ] at hx; omega
      rw [zabs, ZMod.valMinAbs_def_pos, ZMod.val_natCast, Nat.mod_eq_of_lt hxq',
        if_neg (by rw [hq]; omega)]
      rw [hq] at hxq' ⊢
      omega
  · have hxK : x < 2 ^ K := by omega
    simp only [absW, hb, decide_false, hd_cons, Bool.false_eq_true, ↓reduceIte,
      bitsVal_cons_false]
    rw [hv, Nat.mod_eq_of_lt hxK]
    refine ⟨?_, hxK⟩
    have hxq' : x < modQ (K + 1) := by rw [hq]; omega
    rw [zabs, ZMod.valMinAbs_def_pos, ZMod.val_natCast, Nat.mod_eq_of_lt hxq',
      if_pos (by rw [hq]; omega)]
    simp

/-- **The box test on words.** -/
theorem inBoxCoef_eq (K B C x : ℕ) (hK : 1 ≤ K) (hx : x < 2 ^ K) :
    inBoxCoef K B C ((x : ℕ) : ZMod (modQ K)) =
      !decide (bitsVal (tw B C K) < bitsVal (absW (Component.bitsBE K x))) := by
  obtain ⟨h1, h2⟩ := zabs_eq K x hK hx
  rw [inBoxCoef, h1]
  exact le_T_iff B C K _ h2 hK

/-- The box test on words, for every `K` (at `K = 0` the only coefficient is `0`). -/
theorem inBoxCoef_eq' (K B C x : ℕ) (hx : x < 2 ^ K) :
    inBoxCoef K B C ((x : ℕ) : ZMod (modQ K)) =
      !decide (bitsVal (tw B C K) < bitsVal (absW (Component.bitsBE K x))) := by
  rcases Nat.eq_zero_or_pos K with h0 | hK
  · subst h0
    have : x = 0 := by simpa using hx
    subst this
    have e : Component.bitsBE 0 0 = [] := List.eq_nil_of_length_eq_zero (Component.length_bitsBE 0 0)
    simp [inBoxCoef, zabs, e, tw, absW, hd]
  · exact inBoxCoef_eq K B C x hK hx

end InBoxTM

end AdvancedCryptography.ExpLUT.Arch

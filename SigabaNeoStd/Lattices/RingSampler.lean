import SigabaNeoStd.Probability.Coins
import SigabaNeoStd.Lattices.BinarySampler
import SigabaNeoStd.Lattices.FloodRing
import SigabaNeoStd.Lattices.ModuleLWE
import SigabaNeoStd.Lattices.Stat

/-!
# Sampling negacyclic rings from disjoint coin blocks

The same word sampler is used for flooding and for reduction modulo
a Mersenne integer. The latter has one extra representative of zero.
The coefficient, polynomial and product bounds account for that bias.
-/

namespace SigabaNeo.Lattices.RingSampler

open Cslib Cslib.Probability SigabaNeo.CoinBlocks
open scoped ENNReal

variable (N q : ℕ)

/-- Sample each coefficient from a separate block of `k` bits. -/
def ringOf (k : ℕ) (f : List Bool → ZMod q) (l : List Bool) : Negacyclic (ZMod q) N :=
  Negacyclic.ofCoeffs fun j : Fin N => f (block k l j)

theorem ringOf_law [NeZero q] (k : ℕ) (f : List Bool → ZMod q) :
    (coins (N * k)).map (ringOf N q k f) =
      (PMF.pi fun _ : Fin N => (coins k).map f).map Negacyclic.ofCoeffs := by
  rw [← coins_map_blocks, PMF.map_comp]
  rfl

/-- One big-endian field reduced modulo `q`. -/
def word (k : ℕ) (l : List Bool) : ZMod q := (beVal k l : ZMod q)

theorem word_law (k : ℕ) :
    (coins k).map (word q k) =
      (PMF.uniformOfFintype (Fin (2 ^ k))).map fun i : Fin (2 ^ k) => ((i : ℕ) : ZMod q) := by
  rw [← coins_map_beFin, PMF.map_comp]
  rfl

theorem flood_law [NeZero q] (k : ℕ) :
    (coins (N * k)).map (ringOf N q k (word q k)) = floodRing N q (2 ^ k) := by
  rw [ringOf_law, floodRing, word_law, PMF.pi_map, PMF.pi_uniformOfFintype, PMF.map_comp]
  rfl

/-- One fair bit as a constant in any ring. -/
def bitRing (R : Type) [CommRing R] (l : List Bool) : R := bitVal (bit l 0)

theorem bitRing_law (R : Type) [CommRing R] : (coins 1).map (bitRing R) = bitLaw := by
  rw [coins_eq, PMF.map_comp, bitLaw,
    ← PMF.uniformOfFintype_map_equiv (Equiv.funUnique (Fin 1) Bool).symm, PMF.map_comp]
  congr 1

/-- **A `CBD(η)` coefficient** (`2η` coins): the number of ones among the first `η` coins minus
the number of ones among the next `η`. -/
def cbdCoef (q η : ℕ) (l : List Bool) : ZMod q :=
  (((Finset.univ.filter fun i : Fin η => bit l i).card : ℤ) -
    ((Finset.univ.filter fun i : Fin η => bit l (η + i)).card : ℤ) : ZMod q)

/-- **The law of a `CBD(η)` coefficient** is the module sampler's `CBD(η)`. -/
theorem cbdCoef_law (q η : ℕ) [NeZero q] :
    (coins (η + η)).map (cbdCoef q η) = ModuleLWE.coeffLaw q (.cbd η) := by
  let e : (Fin (η + η) → Bool) ≃ (Fin η → Bool) × (Fin η → Bool) :=
    (Equiv.arrowCongr finSumFinEquiv.symm (Equiv.refl Bool)).trans
      (Equiv.sumArrowEquivProdArrow _ _ _)
  rw [ModuleLWE.coeffLaw, ← PMF.uniformOfFintype_map_equiv e, PMF.map_comp, coins_eq, PMF.map_comp]
  congr 1
  funext b
  simp only [Function.comp_apply, cbdCoef, e, Equiv.trans_apply, Equiv.arrowCongr_apply,
    Equiv.sumArrowEquivProdArrow_apply_fst, Equiv.sumArrowEquivProdArrow_apply_snd,
    Equiv.symm_symm, Equiv.coe_refl, Function.comp_def, id]
  have h1 : ∀ i : Fin η, bit (List.ofFn b) i = b (Fin.castAdd η i) := fun i => by
    rw [show (i : ℕ) = ((Fin.castAdd η i : Fin (η + η)) : ℕ) from rfl, bit_ofFn]
  have h2 : ∀ i : Fin η, bit (List.ofFn b) (η + i) = b (Fin.natAdd η i) := fun i => by
    rw [show η + (i : ℕ) = ((Fin.natAdd η i : Fin (η + η)) : ℕ) from rfl, bit_ofFn]
  simp only [h1, h2, finSumFinEquiv_apply_left, finSumFinEquiv_apply_right]
  push_cast
  rfl

theorem cbd_law [NeZero q] (η : ℕ) :
    (coins (N * (η + η))).map (ringOf N q (η + η) (cbdCoef q η)) =
      (PMF.pi fun _ : Fin N => ModuleLWE.coeffLaw q (.cbd η)).map Negacyclic.ofCoeffs := by
  rw [ringOf_law, cbdCoef_law]

section Mersenne

/-- `i ↦ i mod (M − 1)` on `[0, M)` hits `0` twice and every other residue once. -/
theorem card_filter_cast_le {M : ℕ} (hM : 2 ≤ M) (a : ZMod (M - 1)) :
    (Finset.univ.filter fun i : Fin M => ((i : ℕ) : ZMod (M - 1)) = a).card ≤
      if a = 0 then 2 else 1 := by
  have : NeZero (M - 1) := ⟨by omega⟩
  set v := a.val
  have hv : v < M - 1 := ZMod.val_lt a
  have hsub : (Finset.univ.filter fun i : Fin M => ((i : ℕ) : ZMod (M - 1)) = a) ⊆
      (({⟨v, by omega⟩} : Finset (Fin M)) ∪ if a = 0 then {⟨M - 1, by omega⟩} else ∅) := by
    intro i hi
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
    have hi' : (i : ℕ) % (M - 1) = v := by
      show (i : ℕ) % (M - 1) = a.val
      rw [← hi, ZMod.val_natCast]
    rcases lt_or_ge (i : ℕ) (M - 1) with h | h
    · rw [Nat.mod_eq_of_lt h] at hi'
      exact Finset.mem_union_left _ (Finset.mem_singleton.mpr (Fin.ext hi'))
    · have hiM : (i : ℕ) = M - 1 := by have := i.isLt; omega
      have hv0 : v = 0 := by rw [← hi', hiM, Nat.mod_self]
      have ha : a = 0 := by
        rw [← ZMod.val_eq_zero]; exact hv0
      refine Finset.mem_union_right _ ?_
      rw [ite_eq_left ha]
      exact Finset.mem_singleton.mpr (Fin.ext hiM)
  refine (Finset.card_le_card hsub).trans ((Finset.card_union_le _ _).trans ?_)
  split_ifs <;> simp

variable (K : ℕ) [NeZero (2 ^ K - 1)]

local notation "Q" => (2 ^ K - 1 : ℕ)
local notation "R" => Negacyclic (ZMod Q) N

/-- The coefficient law induced by the canonical `K`-bit representation. -/
noncomputable def wordLaw : PMF (ZMod Q) := (coins K).map (word Q K)

/-- Independent `K`-bit words reduced modulo `2^K - 1`. -/
noncomputable def mersenneLaw : PMF R :=
  (coins (N * K)).map (ringOf N Q K (word Q K))

theorem mersenneLaw_eq :
    mersenneLaw N K = (PMF.pi fun _ : Fin N => wordLaw K).map Negacyclic.ofCoeffs :=
  ringOf_law N Q K (word Q K)

/-- **A reduced word is within `2^{−K}` of uniform.** -/
theorem closeTo_unifCoefLaw :
    CloseTo (wordLaw K) (PMF.uniformOfFintype (ZMod Q)) ((2 : ℝ≥0∞) ^ K)⁻¹ := by
  rw [closeTo_iff_tsum_tsub_le, wordLaw, word_law, tsum_fintype]
  have hK : 2 ≤ 2 ^ K := by
    have := NeZero.ne (2 ^ K - 1 : ℕ)
    omega
  have hq : (Fintype.card (ZMod Q) : ℝ≥0∞) = (2 ^ K - 1 : ℕ) := by rw [ZMod.card]
  -- the mass of `a` is `#{i | i ≡ a} / 2^K`
  have hmass : ∀ a : ZMod Q, ((PMF.uniformOfFintype (Fin (2 ^ K))).map
      fun i : Fin (2 ^ K) => ((i : ℕ) : ZMod Q)) a =
        ((Finset.univ.filter fun i : Fin (2 ^ K) => ((i : ℕ) : ZMod Q) = a).card : ℝ≥0∞) *
          ((2 : ℝ≥0∞) ^ K)⁻¹ := by
    intro a
    classical
    rw [PMF.map_apply, tsum_fintype]
    simp only [PMF.uniformOfFintype_apply, Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
    rw [Finset.card_eq_sum_ones, Nat.cast_sum, Finset.sum_mul, Finset.sum_filter]
    refine Finset.sum_congr rfl fun i _ => ?_
    split_ifs with h1 h2 h2
    · simp
    · exact absurd h1.symm h2
    · exact absurd h2.symm h1
    · rfl
  have hinv : ((2 : ℝ≥0∞) ^ K)⁻¹ ≤ ((Fintype.card (ZMod Q) : ℕ) : ℝ≥0∞)⁻¹ := by
    rw [hq]
    refine ENNReal.inv_le_inv.mpr ?_
    simp
  calc ∑ a : ZMod Q, (((PMF.uniformOfFintype (Fin (2 ^ K))).map
        fun i : Fin (2 ^ K) => ((i : ℕ) : ZMod Q)) a - PMF.uniformOfFintype (ZMod Q) a)
      ≤ ∑ a : ZMod Q, if a = 0 then ((2 : ℝ≥0∞) ^ K)⁻¹ else 0 := by
        refine Finset.sum_le_sum fun a _ => ?_
        rw [hmass, PMF.uniformOfFintype_apply]
        have hc := card_filter_cast_le hK a
        split_ifs with ha
        · rw [ite_eq_left ha] at hc
          refine tsub_le_iff_left.mpr ?_
          calc ((Finset.univ.filter fun i : Fin (2 ^ K) => ((i : ℕ) : ZMod Q) = a).card :
                ℝ≥0∞) * ((2 : ℝ≥0∞) ^ K)⁻¹ ≤ 2 * ((2 : ℝ≥0∞) ^ K)⁻¹ := by
                gcongr; exact_mod_cast hc
            _ = ((2 : ℝ≥0∞) ^ K)⁻¹ + ((2 : ℝ≥0∞) ^ K)⁻¹ := two_mul _
            _ ≤ ((Fintype.card (ZMod Q) : ℕ) : ℝ≥0∞)⁻¹ + ((2 : ℝ≥0∞) ^ K)⁻¹ := by gcongr
        · rw [ite_eq_right ha] at hc
          refine tsub_eq_zero_of_le ?_ |>.le
          calc ((Finset.univ.filter fun i : Fin (2 ^ K) => ((i : ℕ) : ZMod Q) = a).card :
                ℝ≥0∞) * ((2 : ℝ≥0∞) ^ K)⁻¹ ≤ 1 * ((2 : ℝ≥0∞) ^ K)⁻¹ := by
                gcongr; exact_mod_cast hc
            _ ≤ _ := by rw [one_mul]; exact hinv
    _ = ((2 : ℝ≥0∞) ^ K)⁻¹ := by simp

/-- **A polynomial of reduced words is within `N / 2^K` of uniform.** -/
theorem closeTo_unifRingLaw :
    CloseTo (mersenneLaw N K) (PMF.uniformOfFintype R) (N * ((2 : ℝ≥0∞) ^ K)⁻¹) := by
  have h := closeTo_pi (fun _ : Fin N => wordLaw K)
    (fun _ => PMF.uniformOfFintype (ZMod Q)) (fun _ => ((2 : ℝ≥0∞) ^ K)⁻¹)
    fun _ => closeTo_unifCoefLaw K
  rw [PMF.pi_uniformOfFintype] at h
  have hm := h.map (Negacyclic.ofCoeffs : (Fin N → ZMod Q) → R)
  rw [← mersenneLaw_eq, show (Negacyclic.ofCoeffs : (Fin N → ZMod Q) → R) =
    (Negacyclic.coeffsEquiv).symm from rfl, PMF.uniformOfFintype_map_equiv] at hm
  simpa using hm

/-- **A family of such polynomials** over a finite index `ι` is within `|ι| N / 2^K` of
uniform. -/
theorem closeTo_unifFamLaw (ι : Type) [Fintype ι] [DecidableEq ι] :
    CloseTo (PMF.pi fun _ : ι => mersenneLaw N K) (PMF.uniformOfFintype (ι → R))
      (Fintype.card ι * (N * ((2 : ℝ≥0∞) ^ K)⁻¹)) := by
  have h := closeTo_pi (fun _ : ι => mersenneLaw N K) (fun _ => PMF.uniformOfFintype R)
    (fun _ => N * ((2 : ℝ≥0∞) ^ K)⁻¹) fun _ => closeTo_unifRingLaw N K
  rw [PMF.pi_uniformOfFintype] at h
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using h

end Mersenne

end SigabaNeo.Lattices.RingSampler

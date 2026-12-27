import CslibFrontier.Foundations.Data.BitString.Block
import CslibFrontier.Foundations.Data.BitString.Parity.DotProduct
import CslibFrontier.Probability.PMF.Coin
import CslibFrontier.Probability.Product
import SigabaNeoDSL

/-! Parameters, noise and the sample encoding for binary decision LPN. -/

namespace SigabaNeo.Lattices.LPN

open Cslib Cslib.Probability Filter

/-- A positive dimension, a positive sample count and a real noise rate in `(0, 1/2)`. -/
structure Params where
  n : ℕ
  m : ℕ
  τ : ℝ
  n_pos : 0 < n
  m_pos : 0 < m
  τ_pos : 0 < τ
  τ_lt_half : τ < 1 / 2

/-- Each coordinate independently flips its label with probability `τ`. -/
noncomputable def errorLaw (p : Params) : PMF (BitString p.m) :=
  PMF.pi fun _ : Fin p.m ↦
    PMF.coin ⟨p.τ, p.τ_pos.le, p.τ_lt_half.le.trans (by norm_num)⟩

theorem errorLaw_apply (p : Params) (e : BitString p.m) :
    errorLaw p e = ∏ i, if e i then ENNReal.ofReal p.τ else ENNReal.ofReal (1 - p.τ) := by
  simp only [errorLaw, PMF.pi_apply, PMF.coin_apply]

/-- Over the Boolean ring, multiplication is AND and addition is XOR. -/
def labels {m n : ℕ} (A : Fin m → BitString n) (s : BitString n) (e : BitString m) :
    BitString m :=
  fun i ↦ (A i ⬝ᵥ s) ^^ e i

theorem labels_apply {m n : ℕ} (A : Fin m → BitString n) (s : BitString n) (e : BitString m)
    (i : Fin m) : labels A s e i = (parityOn {j | s j = true} (A i) ^^ e i) := by
  rw [labels, BitString.dotProduct_eq_parityOn]

/-- Interleave the rows of the matrix with their labels, one bit after each row.
The equivalence accounts for every bit and rules out any collisions or framing overhead. -/
def pack (m n : ℕ) :
    ((Fin m → BitString n) × BitString m) ≃ BitString (m * (n + 1)) :=
  let row : BitString n × Bool ≃ BitString (n + 1) :=
    (Equiv.prodComm _ _).trans (Fin.snocEquiv fun _ ↦ Bool)
  (Equiv.arrowProdEquivProdArrow (Fin m) (fun _ ↦ BitString n) (fun _ ↦ Bool)).symm.trans
    ((Equiv.arrowCongr (Equiv.refl _) row).trans BitString.blocksEquiv.symm)

/-- The single word sent in both worlds. -/
def encode {m n : ℕ} (A : Fin m → BitString n) (b : BitString m) : List Bool :=
  List.ofFn (pack m n (A, b))

@[simp] theorem encode_length {m n : ℕ} (A : Fin m → BitString n) (b : BitString m) :
    (encode A b).length = m * (n + 1) := List.length_ofFn

theorem encode_row {m n : ℕ} (A : Fin m → BitString n) (b : BitString m) (i : Fin m) :
    BitString.listBlock (n + 1) (encode A b) i = List.ofFn (A i) ++ [b i] := by
  rw [encode, BitString.listBlock_ofFn _ i]
  change List.ofFn (BitString.block (BitString.blocksEquiv.symm
    (fun j ↦ Fin.snoc (A j) (b j))) i) = _
  rw [BitString.block_blocksEquiv_symm, List.ofFn_succ']
  simp

/-- Theorem 1.1 of *Obfuscation from LPN Alone*. Use dimension one at index zero and a
quarter-noise fallback only when the inverse power is outside the admissible interval. -/
noncomputable def inversePower (C : ℕ) (δ : Set.Ioo (0 : ℝ) 1) (D : ℕ) : Params :=
  let n := max 1 D
  let μ := (n : ℝ) ^ (-δ.val)
  have hn : 0 < n := by unfold n; omega
  { n, m := n ^ C, τ := if μ < 1 / 2 then μ else 1 / 4
    n_pos := hn
    m_pos := pow_pos hn _
    τ_pos := by
      split
      · exact Real.rpow_pos_of_pos (by exact_mod_cast hn) _
      · norm_num
    τ_lt_half := by
      split
      · assumption
      · norm_num }

/-- The totalization at small dimensions does not change any eventual hypothesis. -/
theorem inversePower_eventually (C : ℕ) (δ : Set.Ioo (0 : ℝ) 1) :
    ∀ᶠ D in atTop, (inversePower C δ D).n = D ∧ (inversePower C δ D).m = D ^ C ∧
      (inversePower C δ D).τ = (D : ℝ) ^ (-δ.val) := by
  have ht := (tendsto_rpow_neg_atTop δ.property.1).comp
    (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop 1, ht.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)]
    with D hD hμ
  change (D : ℝ) ^ (-δ.val) < 1 / 2 at hμ
  simp only [inversePower, max_eq_right hD, ite_eq_left hμ, and_self]

end SigabaNeo.Lattices.LPN

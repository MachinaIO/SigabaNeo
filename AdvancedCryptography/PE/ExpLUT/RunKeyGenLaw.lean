import PE.ExpLUT.RunKeyGenTop
import PE.ExpLUT.RunLayout

/-!
# The perturbation of `keyGen`: its place in the key and its law

`pB D X cs`: the Gaussian perturbation that `keyMidB` writes from one tape `cs`: the ring element
at the position `r` of the key word has the coefficient `c` read from the block `r N + c` of the
tape.

* `eK`: the columns of the key in the order of the key word;
* `keyF_pB`: the key buffer after `keyMidB` is `keyF (pB D X cs)`;
* `law_pB`: the perturbation has the law `MP12.perturb`.
-/

set_option linter.overlappingInstances false

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo.Circuit.RingOps

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Cslib.Probability Dim
open SigabaNeo.Lattices.Trapdoor.MP12

namespace KGB

variable (D : Dims)

/-- The number of ring elements after the blocks `β_i`: the blocks `η_{i,k}` and the last
columns. -/
def nE2 : ℕ := 2 ^ D.b * (J2 D * C2 D) + C2 D

/-- The blocks `η_{i,k}`, then the last columns. -/
def eI : (Fin (2 ^ D.b) × Jh D × Col D.K) ⊕ Col D.K ≃ Fin (nE2 D) :=
  (Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl _)
      ((Equiv.prodCongr (jhEquiv (D := D)) (colEquiv (D := D))).trans finProdFinEquiv)).trans
      finProdFinEquiv) (colEquiv (D := D))).trans finSumFinEquiv

theorem eI_inl (i : Fin (2 ^ D.b)) (j : Jh D) (c : Col D.K) :
    (eI D (.inl (i, j, c)) : ℕ) = i * (J2 D * C2 D) + jIdx j * C2 D + colIdx c := by
  show ((colEquiv (D := D) c : ℕ) + C2 D * (jhEquiv (D := D) j : ℕ)) + J2 D * C2 D * i = _
  rw [colEquiv_val, jhEquiv_val]; ring

theorem eI_inr (c : Col D.K) : (eI D (.inr c) : ℕ) = 2 ^ D.b * (J2 D * C2 D) + colIdx c := by
  show 2 ^ D.b * (J2 D * C2 D) + (colEquiv (D := D) c : ℕ) = _
  rw [colEquiv_val]

theorem nKey_eq : 2 ^ D.b * BC D + nE2 D = nKey D := by
  simp only [nE2, nKey, BC, J2, C2]; ring

/-- **The columns of the key in the order of the key word.** -/
def eK : KColt D ≃ Fin (nKey D) :=
  ((Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl _) (bcolEquiv (D := D))).trans finProdFinEquiv)
    (eI D)).trans finSumFinEquiv).trans (finCongr (nKey_eq D))

theorem eK_B (i : Fin (2 ^ D.b)) (col : BCol (Wb D) D.K) :
    (eK D (.inl (i, col)) : ℕ) = i * BC D + bIdx col := by
  show (bcolEquiv (D := D) col : ℕ) + BC D * i = _
  rw [bcolEquiv_val]; ring

theorem eK_E (i : Fin (2 ^ D.b)) (j : Jh D) (col : Col D.K) :
    (eK D (.inr (.inl (i, j, col))) : ℕ) =
      kE D + i * (J2 D * C2 D) + jIdx j * C2 D + colIdx col := by
  show 2 ^ D.b * BC D + (eI D (.inl (i, j, col)) : ℕ) = _
  rw [eI_inl]; simp only [kE]; ring

theorem eK_L (col : Col D.K) : (eK D (.inr (.inr col)) : ℕ) = kL D + colIdx col := by
  show 2 ^ D.b * BC D + (eI D (.inr col) : ℕ) = _
  rw [eI_inr]; simp only [kL, kE]; ring

/-- **The key word at the position of a column.** -/
theorem keyF_eK (k : Keyt D) (x : KColt D) : keyF D k (eK D x) = k x := by
  unfold keyF lget
  rcases x with ⟨i, col⟩ | ⟨i, j, col⟩ | col
  · rw [eK_B]; exact getD_keyList_B k i col
  · rw [eK_E]; exact getD_keyList_E k i j col
  · rw [eK_L]; exact getD_keyList_L k col

/-- The key word at a position below its length. -/
theorem keyF_lt (k : Keyt D) {r : ℕ} (hr : r < nKey D) :
    keyF D k r = k ((eK D).symm ⟨r, hr⟩) := by
  rw [← keyF_eK D k ((eK D).symm ⟨r, hr⟩), Equiv.apply_symm_apply]

/-- Two keys with the same key word are equal. -/
theorem key_ext {k k' : Keyt D} (h : ∀ r < nKey D, keyF D k r = keyF D k' r) : k = k' := by
  funext x
  rw [← keyF_eK D k x, ← keyF_eK D k' x]
  exact h _ (eK D x).isLt

/-- **The perturbation** read from the tape of `keyMidB`. -/
noncomputable def pB (X : ℕ) (cs : List Bool) : Keyt D :=
  fun x => gaussianRing D.N D.K X cs (eK D x)

/-- **The key buffer after `keyMidB`.** -/
theorem keyF_pB (X : ℕ) (cs : List Bool) {r : ℕ} (hr : r < nKey D) :
    keyF D (pB D X cs) r = gaussianRing D.N D.K X cs r := by
  rw [keyF_lt D _ hr]
  show gaussianRing D.N D.K X cs (eK D ((eK D).symm ⟨r, hr⟩)) = _
  rw [Equiv.apply_symm_apply]

/-! ### The law of the perturbation -/

/-- The coefficients of the key: the coefficient `c` of the column at the position `r` of the key
word is at `r N + c`. -/
def eC : KColt D × Fin D.N ≃ Fin (nKey D * D.N) :=
  (Equiv.prodCongr (eK D) (Equiv.refl _)).trans finProdFinEquiv

theorem eC_val (x : KColt D) (c : Fin D.N) : (eC D (x, c) : ℕ) = c + D.N * eK D x := rfl

theorem pB_eq (X : ℕ) (cs : List Bool) :
    pB D X cs = famCoeffs.symm fun i =>
      Dyadic.coeff D.q X (Samplers.block (Dyadic.tapeBits X) cs (eC D i)) := by
  rw [Equiv.eq_symm_apply]
  funext x
  obtain ⟨k, c⟩ := x
  rw [famCoeffs_apply]
  show (gaussianRing D.N D.K X cs (eK D k)).coeffs c = _
  rw [gaussianRing, RingSampler.ringOf, Negacyclic.coeffs_ofCoeffs,
    CoinBlocks.block_block _ _ _ _ _ c.isLt, eC_val]
  show gaussCoef D.K X _ = gaussCoef D.K X _
  congr 2
  exact (Nat.add_comm _ _).trans (congrArg _ (Nat.mul_comm _ _))

/-- **The perturbation has the law of the finite Gaussian perturbation.** -/
theorem law_pB (X : ℕ) :
    (Samplers.coins (nKey D * D.N * Dyadic.tapeBits X)).map (pB D X) = MP12.perturb D X := by
  rw [MP12.perturb, Dyadic.perturb_coins _ _ _ X (eC D)]
  exact congrArg (fun f => PMF.map f _) (funext fun cs => pB_eq D X cs)

end KGB

end AdvancedCryptography.ExpLUT.Arch

import PE.ExpLUT.RunKeyGenTop
import PE.ExpLUT.RunDecWords
import SigabaNeoStd.Lattices.CircularRingLWEInst

/-!
# The proposal of `keyGen`: its place in the key and its law

`pB D B g c₂`: the proposal of box rejection that `keyMidB` writes from the draws `g i` (the short
coordinates of the blocks `β_i`) and `c₂` (the blocks `η_{i,k}` and the last `2K` columns).

* `keyB_eq`: the key buffer after `keyMidB` is `keyF (assemble (pB D B g c₂) 0)`;
* `law_pB`: the proposal is uniform on the big box;
* `drawsP_joinB`: `m` independent draws of `n` fair coins, joined, are `m n` fair coins.
-/

set_option linter.overlappingInstances false

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Cslib.Probability Dim

namespace KGB

variable (D : Dims)

/-- The number of ring elements of the second draw: the blocks `η_{i,k}` and the last columns. -/
def nE2 : ℕ := 2 ^ D.b * (nJ2 D * nC2 D) + nC2 D

/-- **The proposal** read from the draws of `keyMidB`. -/
noncomputable def pB (B : ℕ) (g : ℕ → List Bool) (c2 : List Bool) : Samplers.PI D → Rg D
  | .inl (i, w) => bxr D.N D.K B (g i) w
  | .inr (.inl (i, j, c)) => bxr D.N D.K B c2 (i * (nJ2 D * nC2 D) + jIdx j * nC2 D + colIdx c)
  | .inr (.inr c) => bxr D.N D.K B c2 (2 ^ D.b * (nJ2 D * nC2 D) + colIdx c)

/-! ### The place of the proposal in the key -/

theorem keyF_at (k : Keyt D) {r r' : ℕ} (h : r = r') : keyF D k r = (keyList k).getD r' 0 := by
  subst h; rfl

/-- **The key buffer after `keyMidB`**, from a zero `key`. -/
theorem keyB_eq (B : ℕ) (g : ℕ → List Bool) (c2 : List Bool) (r : ℕ) (hr : r < nKey D) :
    keyB B (nBC D) D.mb (2 ^ D.b) (kE D) (nE2 D) 0 g c2 r = keyF D (assemble (pB D B g c2) 0) r := by
  have hK := D.K_pos
  have hBC : 0 < nBC D := by simp only [nBC]; omega
  have hC2 : 0 < nC2 D := by simp only [nC2]; omega
  unfold keyB
  by_cases ha : r < kE D
  · rw [patch_out _ _ (Or.inl ha)]
    have ha' : r < 2 ^ D.b * nBC D := by simpa [kE] using ha
    have hi : r / nBC D < 2 ^ D.b := (Nat.div_lt_iff_lt_mul hBC).mpr ha'
    have hq : r % nBC D < nBC D := Nat.mod_lt _ hBC
    have hdm := Nat.div_add_mod r (nBC D)
    unfold fill
    by_cases hw : r % nBC D < D.mb
    · have hr' : r = ((⟨r / nBC D, hi⟩ : Fin (2 ^ D.b)) : ℕ) * nBC D +
          bIdx (Sum.inl ⟨r % nBC D, hw⟩ : BCol (Wb D) D.K) := by
        show r = r / nBC D * nBC D + r % nBC D; rw [Nat.mul_comm]; omega
      erw [if_pos ⟨ha', hw⟩, keyF_at D _ hr']
      erw [getD_keyList_B]
      rfl
    · have hc : r % nBC D - D.mb < D.K := by
        have : nBC D = D.mb + D.K := rfl
        omega
      have hr' : r = ((⟨r / nBC D, hi⟩ : Fin (2 ^ D.b)) : ℕ) * nBC D +
          bIdx (Sum.inr ⟨r % nBC D - D.mb, hc⟩ : BCol (Wb D) D.K) := by
        show r = r / nBC D * nBC D + (D.mb + (r % nBC D - D.mb)); rw [Nat.mul_comm]; omega
      erw [if_neg (fun h => hw h.2), keyF_at D _ hr']
      erw [getD_keyList_B]
      rfl
  · have hb : kE D ≤ r := by omega
    by_cases he : r < kE D + 2 ^ D.b * (nJ2 D * nC2 D)
    · rw [patch_in _ _ hb (by simp only [nE2]; omega)]
      have hJ2 : 0 < nJ2 D * nC2 D := Nat.pos_of_mul_pos_left (show 0 < 2 ^ D.b * (nJ2 D * nC2 D) by omega)
      obtain ⟨t, rfl⟩ : ∃ t, r = kE D + t := ⟨r - kE D, by omega⟩
      have ht : t < 2 ^ D.b * (nJ2 D * nC2 D) := by omega
      have hi : t / (nJ2 D * nC2 D) < 2 ^ D.b := (Nat.div_lt_iff_lt_mul hJ2).mpr ht
      obtain ⟨u, hu⟩ : ∃ u, u = t % (nJ2 D * nC2 D) := ⟨_, rfl⟩
      have hu' : u < nJ2 D * nC2 D := hu ▸ Nat.mod_lt _ hJ2
      have hj0 : u / nC2 D < nJ2 D := (Nat.div_lt_iff_lt_mul hC2).mpr hu'
      have hc0 : u % nC2 D < nC2 D := Nat.mod_lt _ hC2
      have hj1 : u / nC2 D / 2 < D.b := by
        have : nJ2 D = 2 * D.b := rfl
        omega
      have hc1 : u % nC2 D / D.K < 2 :=
        (Nat.div_lt_iff_lt_mul hK).mpr (by have : nC2 D = 2 * D.K := rfl; omega)
      have hjx : jIdx ((⟨u / nC2 D / 2, hj1⟩, ⟨u / nC2 D % 2, Nat.mod_lt _ (by norm_num)⟩) : Jh D) =
          u / nC2 D := by
        show u / nC2 D / 2 * 2 + u / nC2 D % 2 = u / nC2 D; omega
      have hcx : colIdx ((⟨u % nC2 D / D.K, hc1⟩, ⟨u % nC2 D % D.K, Nat.mod_lt _ hK⟩) : Col D.K) =
          u % nC2 D := by
        simp only [colIdx, Fin.val_mk]; exact Nat.div_add_mod' _ _
      have h1 := Nat.div_add_mod t (nJ2 D * nC2 D)
      have h2 := Nat.div_add_mod u (nC2 D)
      have hpos : ((⟨t / (nJ2 D * nC2 D), hi⟩ : Fin (2 ^ D.b)) : ℕ) * (nJ2 D * nC2 D) +
          jIdx ((⟨u / nC2 D / 2, hj1⟩, ⟨u / nC2 D % 2, Nat.mod_lt _ (by norm_num)⟩) : Jh D) * nC2 D +
          colIdx ((⟨u % nC2 D / D.K, hc1⟩, ⟨u % nC2 D % D.K, Nat.mod_lt _ hK⟩) : Col D.K) = t := by
        rw [hjx, hcx, Fin.val_mk]; rw [← hu] at h1; linarith
      have hr' : kE D + t = kE D + ((⟨t / (nJ2 D * nC2 D), hi⟩ : Fin (2 ^ D.b)) : ℕ) * (nJ2 D * nC2 D) +
          jIdx ((⟨u / nC2 D / 2, hj1⟩, ⟨u / nC2 D % 2, Nat.mod_lt _ (by norm_num)⟩) : Jh D) * nC2 D +
          colIdx ((⟨u % nC2 D / D.K, hc1⟩, ⟨u % nC2 D % D.K, Nat.mod_lt _ hK⟩) : Col D.K) := by
        omega
      erw [keyF_at D _ hr', getD_keyList_E]
      show _ = bxr D.N D.K B c2 _
      congr 1
      exact (Nat.add_sub_cancel_left _ _).trans hpos.symm
    · have hl : kL D ≤ r := by simp only [kL]; omega
      have hc0 : r - kL D < nC2 D := by
        simp only [kL, kE, nKey, nBC, nJ2, nC2, Nat.mul_assoc] at hr he ⊢; omega
      have hc1 : (r - kL D) / D.K < 2 :=
        (Nat.div_lt_iff_lt_mul hK).mpr (by have : nC2 D = 2 * D.K := rfl; omega)
      have hcx : colIdx ((⟨(r - kL D) / D.K, hc1⟩, ⟨(r - kL D) % D.K, Nat.mod_lt _ hK⟩) : Col D.K) =
          r - kL D := by
        simp only [colIdx, Fin.val_mk]; exact Nat.div_add_mod' _ _
      have hr' : r = kL D + colIdx ((⟨(r - kL D) / D.K, hc1⟩,
          ⟨(r - kL D) % D.K, Nat.mod_lt _ hK⟩) : Col D.K) := by rw [hcx]; omega
      rw [patch_in _ _ hb (by simp only [nE2, kL] at hc0 hl ⊢; omega)]
      erw [keyF_at D _ hr', getD_keyList_L]
      show _ = bxr D.N D.K B c2 _
      congr 1
      erw [hcx]
      simp only [kL]; omega

/-! ### The law of the proposal -/

theorem pi_snoc {α : Type} [Finite α] (d : PMF α) (k : ℕ) :
    (PMF.pi fun _ : Fin k => d).bind (fun v => d.map fun a => (Fin.snoc v a : Fin (k + 1) → α)) =
      PMF.pi fun _ : Fin (k + 1) => d := by
  classical
  ext w
  rw [PMF.bind_apply, tsum_eq_single (Fin.init w)]
  · rw [PMF.map_apply, tsum_eq_single (w (Fin.last k))]
    · rw [if_pos (Fin.snoc_init_self w).symm, PMF.pi_apply, PMF.pi_apply,
        Fin.prod_univ_castSucc]
      rfl
    · intro a ha
      rw [if_neg]
      intro h
      apply ha
      rw [h]
      simp
  · intro v hv
    rw [PMF.map_apply, ENNReal.tsum_eq_zero.mpr, mul_zero]
    intro a
    rw [if_neg]
    intro h
    apply hv
    rw [h]
    simp

theorem pi_fin_zero {α : Type} [Finite α] (d : PMF α) (v : Fin 0 → α) :
    PMF.pi (fun _ : Fin 0 => d) = PMF.pure v := by
  ext w
  rw [PMF.pi_apply, PMF.pure_apply, if_pos (Subsingleton.elim _ _)]
  simp

/-- **The draws of `drawsP` are independent.** -/
theorem drawsP_pi {β : Type} [Finite β] (p : PMF (List Bool)) (f : List Bool → β) :
    ∀ k, (drawsP p k).map (fun g (i : Fin k) => f (g i)) = PMF.pi fun _ : Fin k => p.map f
  | 0 => by rw [drawsP, PMF.pure_map, pi_fin_zero]
  | k + 1 => by
    rw [drawsP, PMF.map_bind, ← pi_snoc, ← drawsP_pi p f k, PMF.bind_map]
    refine congrArg _ (funext fun g => ?_)
    simp only [Function.comp_apply, PMF.map_bind, PMF.pure_map, PMF.map_comp]
    rw [← PMF.bind_pure_comp]
    refine congrArg _ (funext fun cs => ?_)
    refine congrArg PMF.pure (funext fun i => ?_)
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp
    · simp [Fin.snoc_castSucc, Nat.ne_of_lt j.isLt]

/-- **Joined independent draws are fair coins.** -/
theorem drawsP_joinB (n m : ℕ) :
    (drawsP (Samplers.coins n) m).map (joinB n m) = Samplers.coins (m * n) := by
  let f : List Bool → (Fin n → Bool) := fun l i => Samplers.bit l i
  let Ψ : (Fin m → Fin n → Bool) → List Bool := fun v =>
    List.ofFn fun k : Fin (m * n) =>
      have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; have := k.isLt; simp at this)
      v ⟨k / n, (Nat.div_lt_iff_lt_mul hn).mpr k.isLt⟩ ⟨k % n, Nat.mod_lt _ hn⟩
  have hJ : joinB n m = Ψ ∘ fun h (j : Fin m) => f (h j) := by
    funext h; rfl
  have hR : Samplers.coins (m * n) =
      ((Samplers.coins (m * n)).map fun l (j : Fin m) => f (Samplers.block n l j)).map Ψ := by
    rw [_root_.PMF.map_comp]
    conv_lhs => rw [Samplers.coins_eq]
    rw [Samplers.coins_eq, _root_.PMF.map_comp]
    congr 1
    funext b
    simp only [Function.comp_apply, Ψ, f]
    congr 1
    funext k
    have hn : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; have := k.isLt; simp at this)
    have hk : n * (k / n) + k % n = k := Nat.div_add_mod k n
    show b k = Samplers.bit (List.ofFn fun i : Fin n => Samplers.bit (List.ofFn b) (n * (k / n) + i))
      ((⟨k % n, Nat.mod_lt _ hn⟩ : Fin n) : ℕ)
    rw [Samplers.bit_ofFn]
    rw [hk, Samplers.bit_ofFn]
  rw [hR, Samplers.coins_map_blocks, hJ, ← _root_.PMF.map_comp, drawsP_pi]

theorem drawsP_joinB' (N B m : ℕ) :
    (drawsP (Samplers.coins (1 * N * B)) m).bind (fun h => PMF.pure (joinB (N * B) m h)) =
      Samplers.coins (m * N * B) := by
  rw [show 1 * N * B = N * B by ring, show m * N * B = m * (N * B) by ring, ← drawsP_joinB (N * B) m]
  rfl

/-- The short coordinates `(w, c) ↦ w N + c` of a block. -/
def eW : Wb D × Fin D.N ≃ Fin (D.mb * D.N) := finProdFinEquiv

/-- The blocks `η_{i,k}`, then the last columns. -/
def eI : (Fin (2 ^ D.b) × Jh D × Col D.K) ⊕ Col D.K ≃ Fin (nE2 D) :=
  (Equiv.sumCongr ((Equiv.prodCongr (Equiv.refl _)
      ((Equiv.prodCongr (jhEquiv (D := D)) (colEquiv (D := D))).trans finProdFinEquiv)).trans
      finProdFinEquiv) (colEquiv (D := D))).trans finSumFinEquiv

theorem eI_inl (i : Fin (2 ^ D.b)) (j : Jh D) (c : Col D.K) :
    (eI D (.inl (i, j, c)) : ℕ) = i * (nJ2 D * nC2 D) + jIdx j * nC2 D + colIdx c := by
  show ((colEquiv (D := D) c : ℕ) + nC2 D * (jhEquiv (D := D) j : ℕ)) + nJ2 D * nC2 D * i = _
  rw [colEquiv_val, jhEquiv_val]; ring

theorem eI_inr (c : Col D.K) : (eI D (.inr c) : ℕ) = 2 ^ D.b * (nJ2 D * nC2 D) + colIdx c := by
  show 2 ^ D.b * (nJ2 D * nC2 D) + (colEquiv (D := D) c : ℕ) = _
  rw [colEquiv_val]

/-- The coefficients of the second draw. -/
def e2 : ((Fin (2 ^ D.b) × Jh D × Col D.K) ⊕ Col D.K) × Fin D.N ≃ Fin (nE2 D * D.N) :=
  (Equiv.prodCongr (eI D) (Equiv.refl _)).trans finProdFinEquiv

/-- The coefficients of the proposal from the block coefficients `V` and the coefficients `u` of
the second draw. -/
def psi (V : Fin (2 ^ D.b) → Wb D × Fin D.N → ZMod D.q)
    (u : ((Fin (2 ^ D.b) × Jh D × Col D.K) ⊕ Col D.K) × Fin D.N → ZMod D.q) :
    Samplers.PI D × Fin D.N → ZMod D.q
  | (.inl (i, w), c) => V i (w, c)
  | (.inr y, c) => u (y, c)

/-- The coefficients `PI × Fin N` as blocks and the rest. -/
def eP : Samplers.PI D × Fin D.N ≃
    (Fin (2 ^ D.b) × (Wb D × Fin D.N)) ⊕ (((Fin (2 ^ D.b) × Jh D × Col D.K) ⊕ Col D.K) × Fin D.N) :=
  (Equiv.sumProdDistrib _ _ _).trans (Equiv.sumCongr (Equiv.prodAssoc _ _ _) (Equiv.refl _))

/-- **The independent blocks give the independent coefficients of the proposal.** -/
theorem pi_assemble (d : PMF (ZMod D.q)) :
    (PMF.pi fun _ : Fin (2 ^ D.b) => PMF.pi fun _ : Wb D × Fin D.N => d).bind (fun V =>
        (PMF.pi fun _ : ((Fin (2 ^ D.b) × Jh D × Col D.K) ⊕ Col D.K) × Fin D.N => d).map
          fun u => famCoeffs.symm (psi D V u)) =
      (PMF.pi fun _ : Samplers.PI D × Fin D.N => d).map famCoeffs.symm := by
  rw [← pi_comp_equiv d (eP D), pi_sum_eq, ← pi_curry, PMF.bind_map, PMF.map_comp, PMF.map_bind]
  refine congrArg _ (funext fun a => ?_)
  simp only [Function.comp_apply, PMF.map_comp]
  refine congrArg (fun f => PMF.map f _) (funext fun b => ?_)
  simp only [Function.comp_apply]
  congr 1
  funext x
  obtain ⟨p, c⟩ := x
  rcases p with ⟨i, w⟩ | y <;> rfl

/-- The block coefficients of a draw. -/
def vB (B : ℕ) (cs : List Bool) : Wb D × Fin D.N → ZMod D.q :=
  fun x => Samplers.boxCoef D B (Samplers.block B cs (eW D x))

/-- The coefficients of the second draw. -/
def vE (B : ℕ) (c2 : List Bool) : ((Fin (2 ^ D.b) × Jh D × Col D.K) ⊕ Col D.K) × Fin D.N → ZMod D.q :=
  fun x => Samplers.boxCoef D B (Samplers.block B c2 (e2 D x))

theorem e2_val (y : (Fin (2 ^ D.b) × Jh D × Col D.K) ⊕ Col D.K) (c : Fin D.N) :
    (e2 D (y, c) : ℕ) = c + D.N * eI D y := rfl

theorem pB_eq (B : ℕ) (g : ℕ → List Bool) (c2 : List Bool) :
    pB D B g c2 = famCoeffs.symm (psi D (fun i => vB D B (g i)) (vE D B c2)) := by
  rw [Equiv.eq_symm_apply]
  funext x
  obtain ⟨p, c⟩ := x
  rw [famCoeffs_apply]
  rcases p with ⟨i, w⟩ | (⟨i, j, col⟩ | col)
  · show (bxr D.N D.K B (g i) w).coeffs c = Samplers.boxCoef D B (Samplers.block B (g i) (eW D (w, c)))
    rw [bxr, Negacyclic.coeffs_ofCoeffs]
    congr 2
    show (w : ℕ) * D.N + c = c + D.N * w
    ring
  · show (bxr D.N D.K B c2 _).coeffs c =
      Samplers.boxCoef D B (Samplers.block B c2 (e2 D (.inl (i, j, col), c)))
    rw [bxr, Negacyclic.coeffs_ofCoeffs]
    erw [e2_val, eI_inl]
    congr 2
    exact (Nat.add_comm _ _).trans (congrArg _ (Nat.mul_comm _ _))
  · show (bxr D.N D.K B c2 _).coeffs c =
      Samplers.boxCoef D B (Samplers.block B c2 (e2 D (.inr col, c)))
    rw [bxr, Negacyclic.coeffs_ofCoeffs]
    erw [e2_val, eI_inr]
    congr 2
    exact (Nat.add_comm _ _).trans (congrArg _ (Nat.mul_comm _ _))

/-- **The proposal is uniform on the big box.** -/
theorem law_pB (B : ℕ) (hB : 2 ^ B ≤ D.q) :
    ((drawsP (Samplers.coins (D.mb * D.N * B)) (2 ^ D.b)).bind fun g =>
        (Samplers.coins (nE2 D * D.N * B)).map fun c2 => pB D B g c2) =
      PMF.uniformOfFinset (Samplers.bigBox D B hB) (Samplers.bigBox_nonempty D B hB) := by
  rw [Samplers.bigBox_law, ← pi_assemble]
  have h1 := drawsP_pi (Samplers.coins (D.mb * D.N * B)) (vB D B) (2 ^ D.b)
  rw [show (Samplers.coins (D.mb * D.N * B)).map (vB D B) =
    PMF.pi fun _ : Wb D × Fin D.N => (Samplers.coins B).map (Samplers.boxCoef D B) from
    Samplers.coins_map_blocksE (eW D) B _] at h1
  rw [← h1, PMF.bind_map, ← Samplers.coins_map_blocksE (e2 D) B (Samplers.boxCoef D B)]
  refine congrArg _ (funext fun g => ?_)
  simp only [Function.comp_apply, PMF.map_comp]
  refine congrArg (fun f => PMF.map f _) (funext fun c2 => ?_)
  rw [pB_eq]
  rfl

end KGB

end AdvancedCryptography.ExpLUT.Arch

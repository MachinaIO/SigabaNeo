import PE.ExpLUT.RunKeyGenC1Idx

/-!
# The public map on a key, in the order of `keyMidC1`

`keyMat_eq`: row `r` of `M_F p` is the sum `Yfin r` that `keyMidC1` computes: the blocks
`β_r` (`Yb`), the blocks `η_{r,k}` (`Yh`), minus the gadget terms of the blocks `η_{i,k}` with
`i · k = r` (`rot`), plus the last columns at `r = 0` (`Lt`).
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGC1

open SigabaNeo.Circuit.RingOps

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Matrix

noncomputable section

variable (D : Dims) {κ : ℕ} (mpk : MPKt D κ) (F : BP (Pos κ)) (p : Keyt D)

/-- The ring elements, as the Components compute with them. -/
abbrev RD := RR D.N D.K

/-- The automorphism of exponent `r`. -/
abbrev sg (r : ℕ) (a : RD D) : RD D := sigmaE D.N D.K (2 ^ D.b) r a

/-- The public key as a function. -/
def mpR : ℕ → RD D := mpkF D mpk

/-- The key `p` as a function. -/
def ky : ℕ → RD D := keyF D p

/-- The first row of the gadget. -/
def g0R : ℕ → RD D := g0F D

/-- The first row of `A_F`. -/
def matR : ℕ → RD D := matF D (keyPK (helperMap D) mpk F)

/-- The blocks `β_r`. -/
def Yb (r : ℕ) : RD D :=
  ∑ a ∈ Finset.range (D.mb + D.K), sg D r (mpR D mpk a) * ky D p (r * (D.mb + D.K) + a)

/-- The block `η_{r,k}`, its `σ_r(H_k)` part. -/
def Yh (r k : ℕ) : RD D :=
  ∑ c ∈ Finset.range (2 * D.K), sg D r (mpR D mpk (2 * (D.mb + D.K) + k * (4 * D.K) + c)) *
    ky D p (2 ^ D.b * (D.mb + D.K) + ((r * (2 * D.b) + k) * (2 * D.K) + c))

/-- The gadget part of the block `η_{i,(t,s)}`. -/
def gv (s t i : ℕ) : RD D :=
  ∑ c ∈ Finset.range (2 * D.K), g0R D c *
    ky D p (2 ^ D.b * (D.mb + D.K) + ((i * (2 * D.b) + (t * 2 + s)) * (2 * D.K) + c))

/-- The gadget parts landing in row `r`, for the helpers `(t, 0)` and `(t, 1)`. -/
def rot (t r : ℕ) : RD D :=
  gv D p 0 t ((r + 2 ^ D.b - 2 ^ t % 2 ^ D.b) % 2 ^ D.b) +
    gv D p 1 t ((r + 2 ^ D.b - (2 ^ D.b - 2 ^ t) % 2 ^ D.b) % 2 ^ D.b)

/-- The last columns. -/
def Lt : RD D :=
  ∑ c ∈ Finset.range (2 * D.K), matR D mpk F c *
    ky D p (2 ^ D.b * (D.mb + D.K) + (2 ^ D.b * (2 * D.b * (2 * D.K)) + c))

/-- Row `r` of `M_F p`. -/
def Yfin (r : ℕ) : RD D :=
  Yb D mpk p r + ∑ k ∈ Finset.range (2 * D.b), Yh D mpk p r k - ∑ t ∈ Finset.range D.b, rot D p t r +
    if r = 0 then Lt D mpk F p else 0

end

theorem σ_bridge (D : Dims) (i : ℕ) (a : Rg D) :
    (setting D).E.σ ((setting D).idx i) a = sg D i a := by
  show autσ D.N (gGen D.N (2 ^ D.b) ^ i) a = aut D.N (gGen D.N (2 ^ D.b) ^ i) a
  exact autσ_of_odd ((setting D).idx_odd i) a

theorem mod_two_W {a W : ℕ} (h : a < 2 * W) : a % W = if a < W then a else a - W := by
  split_ifs with h1
  · exact Nat.mod_eq_of_lt h1
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]

/-- **The row `i · k`, inverted.** -/
theorem mulRow_iff (D : Dims) (i r : Fin (setting D).E.W) (k : Jh D) :
    r = (helperMap D).mulRow i k ↔ i = ⟨((r : ℕ) + 2 ^ D.b - je D k % 2 ^ D.b) % 2 ^ D.b,
      Nat.mod_lt _ (by positivity)⟩ := by
  have hi : (i : ℕ) < 2 ^ D.b := i.isLt; have hr : (r : ℕ) < 2 ^ D.b := r.isLt
  have he := Nat.mod_lt (je D k) (show 0 < 2 ^ D.b by positivity)
  rw [Fin.ext_iff, Fin.ext_iff]
  show (r : ℕ) = ((i : ℕ) + je D k) % 2 ^ D.b ↔
    (i : ℕ) = ((r : ℕ) + 2 ^ D.b - je D k % 2 ^ D.b) % 2 ^ D.b
  rw [Nat.add_mod, Nat.mod_eq_of_lt hi, mod_two_W (a := i + je D k % 2 ^ D.b) (by omega),
    mod_two_W (a := r + 2 ^ D.b - je D k % 2 ^ D.b) (by omega)]
  split_ifs <;> omega

section Parts

variable (D : Dims) {κ : ℕ} (mpk : MPKt D κ) (F : BP (Pos κ)) (p : Keyt D)
  (r : Fin (setting D).E.W)

theorem part1 :
    ∑ x : Fin (setting D).E.W × BCol (Wb D) (setting D).τ,
      keyMat (helperMap D) mpk F r (Sum.inl x) * p (Sum.inl x) = Yb D mpk p r := by
  rw [Fintype.sum_prod_type, Finset.sum_eq_single r (fun i _ hi => by
    simp only [keyMat, Matrix.of_apply]
    exact Finset.sum_eq_zero fun c _ => by rw [if_neg (Ne.symm hi), zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)]
  simp only [keyMat, Matrix.of_apply, if_true]
  rw [Yb]
  refine sum_bcol_eq_range _ (fun a => sg D r (mpR D mpk a) * ky D p (r * (D.mb + D.K) + a))
    fun c => ?_
  rw [σ_bridge, ky]
  congr 1
  · exact congrArg _ (mpkF_B0 D mpk c)
  · exact keyF_blk D _ r c

theorem sum_pair' {R : Type*} [AddCommMonoid R] (n L : ℕ) (f : ℕ → R) :
    ∑ a : Fin n, ∑ b : Fin L, f (a * L + b) = ∑ q ∈ Finset.range (n * L), f q := by
  rw [← sum_pair, Fintype.sum_prod_type]

theorem part2H :
    ∑ t : Fin D.b, ∑ s : Fin 2, ∑ c1 : Fin 2, ∑ c2 : Fin (setting D).τ,
      (setting D).E.σ ((setting D).idx r) (mpk.H (t, s) 0 (c1, c2)) *
        p (Sum.inr (Sum.inl (r, (t, s), (c1, c2)))) =
      ∑ k ∈ Finset.range (2 * D.b), Yh D mpk p r k := by
  rw [show 2 * D.b = D.b * 2 by ring, ← sum_pair' D.b 2]
  refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun s _ => ?_
  rw [Yh, show 2 * D.K = 2 * D.K from rfl, ← sum_pair' 2 D.K]
  refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => ?_
  rw [σ_bridge, ky]
  congr 1
  · exact congrArg _ (mpkF_H D mpk (t, s) (c1, c2)).symm
  · exact (keyF_eta D _ r (t, s) (c1, c2)).symm

theorem g0_eq (c1 : Fin 2) (c2 : Fin (setting D).τ) :
    (setting D).G 0 (c1, c2) = g0R D (c1 * D.K + c2) := by
  have hc2 : (c2 : ℕ) < D.K := c2.isLt
  rw [G_apply]
  by_cases h : c1 = 0
  · subst h
    rw [if_pos rfl]
    unfold g0R g0F
    simp only [Fin.val_zero, zero_mul, zero_add]
    rw [if_pos hc2]
    rfl
  · have h1 : (c1 : ℕ) = 1 := by
      have := c1.isLt; have : (c1 : ℕ) ≠ 0 := fun h' => h (Fin.ext h'); omega
    rw [if_neg (Ne.symm h)]
    unfold g0R g0F
    rw [if_neg (by rw [h1]; omega)]

theorem part2G (t : Fin D.b) (s : Fin 2) :
    ∑ i : Fin (setting D).E.W, ∑ c1 : Fin 2, ∑ c2 : Fin (setting D).τ,
      (if r = (helperMap D).mulRow i (t, s) then (setting D).G 0 (c1, c2) else 0) *
        p (Sum.inr (Sum.inl (i, (t, s), (c1, c2)))) =
      gv D p s t (((r : ℕ) + 2 ^ D.b - je D (t, s) % 2 ^ D.b) % 2 ^ D.b) := by
  rw [Finset.sum_eq_single (⟨((r : ℕ) + 2 ^ D.b - je D (t, s) % 2 ^ D.b) % 2 ^ D.b,
      Nat.mod_lt _ (by positivity)⟩ : Fin (setting D).E.W)
    (fun i _ hi => Finset.sum_eq_zero fun c1 _ => Finset.sum_eq_zero fun c2 _ => by
      rw [if_neg (fun h => hi ((mulRow_iff D i r _).mp h)), zero_mul])
    (fun h => absurd (Finset.mem_univ _) h)]
  rw [gv, ← sum_pair' 2 D.K]
  refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => ?_
  rw [if_pos ((mulRow_iff D _ r _).mpr rfl), ky, g0_eq]
  congr 1
  exact (keyF_eta D _ _ (t, s) (c1, c2)).symm

theorem part2 :
    ∑ x : Fin (setting D).E.W × Jh D × Col (setting D).τ,
      keyMat (helperMap D) mpk F r (Sum.inr (Sum.inl x)) * p (Sum.inr (Sum.inl x)) =
      ∑ k ∈ Finset.range (2 * D.b), Yh D mpk p r k - ∑ t ∈ Finset.range D.b, rot D p t r := by
  simp only [Fintype.sum_prod_type]
  simp only [keyMat, Matrix.of_apply, sub_mul, Finset.sum_sub_distrib]
  congr 1
  · rw [Finset.sum_eq_single r (fun i _ hi => Finset.sum_eq_zero fun t _ => Finset.sum_eq_zero
        fun s _ => Finset.sum_eq_zero fun c1 _ => Finset.sum_eq_zero fun c2 _ => by
          rw [if_neg (Ne.symm hi), zero_mul])
      (fun h => absurd (Finset.mem_univ _) h)]
    simp only [if_true]
    exact part2H D mpk p r
  · rw [← Fin.sum_univ_eq_sum_range (fun t => rot D p t r), Finset.sum_comm]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Finset.sum_comm, Fin.sum_univ_two, rot]
    have h0 : je D (t, 0) = 2 ^ (t : ℕ) := by simp [je]
    have h1 : je D (t, 1) = 2 ^ D.b - 2 ^ (t : ℕ) := by simp [je]
    have e0 := part2G D p r t 0
    have e1 := part2G D p r t 1
    rw [h0] at e0
    rw [h1] at e1
    exact congrArg₂ (· + ·) e0 e1

theorem part3 :
    ∑ c : Col (setting D).τ,
      keyMat (helperMap D) mpk F r (Sum.inr (Sum.inr c)) * p (Sum.inr (Sum.inr c)) =
      if (r : ℕ) = 0 then Lt D mpk F p else 0 := by
  simp only [Fintype.sum_prod_type]
  simp only [keyMat, Matrix.of_apply]
  by_cases hr : (r : ℕ) = 0
  · have h : r = (setting D).row0 := Fin.ext hr
    rw [if_pos hr]
    simp only [h, if_true]
    rw [Lt, ← sum_pair' 2 D.K]
    refine Finset.sum_congr rfl fun c1 _ => Finset.sum_congr rfl fun c2 _ => ?_
    rw [ky]
    congr 1
    · exact (matF_row0 D _ (c1, c2)).symm
    · exact (keyF_L D _ (c1, c2)).symm
  · have h : r ≠ (setting D).row0 := fun h => hr (by rw [h]; rfl)
    simp only [if_neg h, zero_mul, Finset.sum_const_zero, if_neg hr]

/-- **Row `r` of `M_F p`.** -/
theorem keyMat_eq : (keyMat (helperMap D) mpk F *ᵥ p) r = Yfin D mpk F p r := by
  show ∑ c, keyMat (helperMap D) mpk F r c * p c = _
  rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Yfin]
  exact (congrArg₂ (· + ·) (part1 D mpk F p r)
    (congrArg₂ (· + ·) (part2 D mpk F p r) (part3 D mpk F p r))).trans (by abel)

end Parts

end AdvancedCryptography.ExpLUT.Arch.KGC1

import PE.ExpLUT.RunSetup

/-!
# The law of `setup`

From the run of `setup` (`run_setup`): the coins of its samplers, read as ring elements, have the
laws of `setupCoinsLawU`, and the elements it writes are the words of `setup`'s keys
(`setup_law`). Hence `setupSpec : SetupSpec`.
-/

set_option linter.overlappingInstances false

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit Cslib Cslib.Probability Dim SigabaNeo.Lattices

/-! ### Reading ring elements back -/

/-- Dropping whole chunks of a list of chunks of equal length. -/
theorem drop_flatMap_uniform {α β : Type} (f : α → List β) (n : ℕ) :
    ∀ (L : List α) (i : ℕ), (∀ x ∈ L, (f x).length = n) →
      (L.flatMap f).drop (i * n) = (L.drop i).flatMap f
  | [], i, _ => by simp
  | x :: L, 0, _ => by simp
  | x :: L, i + 1, h => by
    rw [List.flatMap_cons, Nat.succ_mul, Nat.add_comm, ← List.drop_drop,
      List.drop_left' (h x (by simp)), drop_flatMap_uniform f n L i fun y hy => h y (by simp [hy])]
    rfl

/-- Entry `j k + i` of a matrix listed row after row. -/
theorem getD_rows {α : Type} {m k : ℕ} (g : Fin m → Fin k → α) (d : α) {j i : ℕ} (hj : j < m)
    (hi : i < k) :
    ((fins m).flatMap fun w => (fins k).map (g w)).getD (j * k + i) d = g ⟨j, hj⟩ ⟨i, hi⟩ := by
  rw [List.getD_eq_getElem?_getD, ← List.getElem?_drop,
    drop_flatMap_uniform _ k _ j fun x _ => by simp,
    List.drop_eq_getElem_cons (by simpa using hj), List.flatMap_cons,
    List.getElem?_append_left (by simpa using hi)]
  simp [List.getElem?_eq_getElem (show i < (fins k).length by simpa using hi)]

theorem relem_take {N K m : ℕ} (hm : N ≤ m) (Y : List ℕ) : relem N K (Y.take m) = relem N K Y := by
  apply Negacyclic.ext
  funext i
  simp only [relem, Negacyclic.coeffs_ofCoeffs, List.getD_eq_getElem?_getD, List.getElem?_take,
    show (i : ℕ) < m by omega, ite_true]

variable (D : Dims)

theorem relems_take (Y : List ℕ) {r m : ℕ} (hr : (r + 1) * D.N ≤ m) :
    relems D.N D.K (Y.take m) r = relems D.N D.K Y r := by
  rw [relems, relems, List.drop_take, relem_take]
  rw [Nat.succ_mul] at hr
  omega

theorem getD_range_map {α : Type} (n : ℕ) (f : ℕ → α) (d : α) {i : ℕ} (hi : i < n) :
    ((List.range n).map f).getD i d = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

theorem getD_fins_map {α : Type} (n : ℕ) (f : Fin n → α) (d : α) {i : ℕ} (hi : i < n) :
    ((fins n).map f).getD i d = f ⟨i, hi⟩ := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- The gadget row's first `K` entries are the gadget. -/
theorem relems_gRow {i : ℕ} (hi : i < D.K) :
    relems D.N D.K ((gRow D.N D.K).take (D.K * D.N)) i = gad D.N D.K i := by
  rw [relems_take D _ (Nat.mul_le_mul_right _ (by omega)), gRow, rlist_eq D, relems_flatMap,
    getD_range_map _ _ _ (by omega)]
  have h1 : i / (2 * D.K) = 0 := Nat.div_eq_of_lt (by omega)
  have h2 : i % (2 * D.K) / D.K = 0 := by rw [Nat.mod_eq_of_lt (by omega)]; exact Nat.div_eq_of_lt hi
  have h3 : i % D.K = i := Nat.mod_eq_of_lt hi
  rw [h1, h2, h3]
  simp only [relems, Nat.zero_mul, List.drop_zero]
  rw [relem_append _ _ (by simp [rcoefs])]
  rw [show relem D.N D.K (rcoefs D.N D.K 1) = (1 : Rg D) from relem_coefsOf D 1, one_mul, one_mul]

theorem gad_eq_RunSetupLaw (c : Fin (setting D).τ) : gad D.N D.K c = (setting D).D.g c := rfl

/-- **The last `K` entries of `B⁽¹⁾`**: `g − Ā T`. -/
theorem bRest_eq (Abar : Wb D → Rg D) (T : Matrix (Wb D) (Fin (setting D).τ) (Rg D)) :
    bRest D.N D.K D.mb (((fins D.mb).map Abar).flatMap (coefsOf D))
        (((fins D.mb).flatMap fun w => (fins (setting D).τ).map (T w)).flatMap (coefsOf D)) =
      ((fins (setting D).τ).map fun c => (setting D).D.g c - ∑ w, Abar w * T w c).flatMap
        (coefsOf D) := by
  rw [bRest, rlist_eq D]
  congr 1
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp only [List.length_map, List.length_range] at h1
  simp only [List.getElem_map, List.getElem_range, List.getElem_finRange]
  rw [relems_gRow D h1, x1Of, rlist_eq D, relems_flatMap, getD_range_map _ _ _ h1,
    Finset.sum_range]
  rw [gad_eq_RunSetupLaw D ⟨i, h1⟩]
  congr 1
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [relems_flatMap, relems_flatMap, getD_fins_map _ _ _ w.isLt,
    show (w : ℕ) * D.K + i = w * (setting D).τ + i from rfl,
    getD_rows T 0 w.isLt (show i < (setting D).τ from h1)]
  rfl

/-! ### Laws of the blocks -/

/-- **Nine independent blocks.** Mapping each block before the continuation. -/
theorem chain9 {α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ α₉ β₁ β₂ β₃ β₄ β₅ β₆ β₇ β₈ β₉ γ : Type}
    {p₁ : PMF α₁} {p₂ : PMF α₂} {p₃ : PMF α₃} {p₄ : PMF α₄} {p₅ : PMF α₅} {p₆ : PMF α₆}
    {p₇ : PMF α₇} {p₈ : PMF α₈} {p₉ : PMF α₉} {f₁ : α₁ → β₁} {f₂ : α₂ → β₂} {f₃ : α₃ → β₃}
    {f₄ : α₄ → β₄} {f₅ : α₅ → β₅} {f₆ : α₆ → β₆} {f₇ : α₇ → β₇} {f₈ : α₈ → β₈} {f₉ : α₉ → β₉}
    {q₁ : PMF β₁} {q₂ : PMF β₂} {q₃ : PMF β₃} {q₄ : PMF β₄} {q₅ : PMF β₅} {q₆ : PMF β₆}
    {q₇ : PMF β₇} {q₈ : PMF β₈} {q₉ : PMF β₉}
    (h₁ : p₁.map f₁ = q₁) (h₂ : p₂.map f₂ = q₂) (h₃ : p₃.map f₃ = q₃) (h₄ : p₄.map f₄ = q₄)
    (h₅ : p₅.map f₅ = q₅) (h₆ : p₆.map f₆ = q₆) (h₇ : p₇.map f₇ = q₇) (h₈ : p₈.map f₈ = q₈)
    (h₉ : p₉.map f₉ = q₉)
    (G : β₁ → β₂ → β₃ → β₄ → β₅ → β₆ → β₇ → β₈ → β₉ → γ) :
    (p₁.bind fun a₁ => p₂.bind fun a₂ => p₃.bind fun a₃ => p₄.bind fun a₄ =>
      p₅.bind fun a₅ => p₆.bind fun a₆ => p₇.bind fun a₇ => p₈.bind fun a₈ => p₉.map fun a₉ =>
        G (f₁ a₁) (f₂ a₂) (f₃ a₃) (f₄ a₄) (f₅ a₅) (f₆ a₆) (f₇ a₇) (f₈ a₈) (f₉ a₉)) =
    (q₁.bind fun b₁ => q₂.bind fun b₂ => q₃.bind fun b₃ => q₄.bind fun b₄ =>
      q₅.bind fun b₅ => q₆.bind fun b₆ => q₇.bind fun b₇ => q₈.bind fun b₈ => q₉.map fun b₉ =>
        G b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈ b₉) := by
  subst h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈ h₉
  simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]

/-- A family of families of matrices is a family over `((a, (b, c)), d)`. -/
theorem map_pi4 {α β γ δ ε ζ : Type} [Fintype α] [Fintype β] [Fintype γ] [Fintype δ] [Finite ε]
    (U : PMF ε) (f : (α → β → γ → δ → ε) → ζ) :
    (PMF.pi fun _ : α => PMF.pi fun _ : β => PMF.pi fun _ : γ => PMF.pi fun _ : δ => U).map f =
      (PMF.pi fun _ : (α × (β × γ)) × δ => U).map (fun v => f fun a b c d => v ((a, (b, c)), d)) := by
  rw [map_pi_pi_pi, map_pi_pi]

theorem map_sprod {α β γ : Type} (la : List α) (lb : List β) (g : α × β → γ) :
    (la ×ˢ lb).map g = la.flatMap fun a => lb.map fun b => g (a, b) :=
  (flatMap_product la lb fun a b => g (a, b)).symm

/-- The index of an entry of a family of digit matrices, from its position `(t, a, j, ri, c)`. -/
def adIdx_RunSetupLaw {ι : Type} {τ : ℕ} (p : ι × (Fin 2 × (Col τ × (Col τ × Col τ)))) :
    (ι × (Dig τ × Fin 2)) × Col τ :=
  ((p.1, ((p.2.2.2.1.1, p.2.2.1, p.2.2.2.1.2), p.2.1)), p.2.2.2.2)

set_option synthInstance.maxSize 512 in
/-- The entries of a family of digit matrices, in the order of `adL`. -/
def enumAd {ι : Type} [DecidableEq ι] (E : Enum ι) (τ : ℕ) : Enum ((ι × (Dig τ × Fin 2)) × Col τ) :=
  (E.prod ((Enum.fin 2).prod ((enumCols τ).prod ((enumCols τ).prod (enumCols τ))))).map adIdx_RunSetupLaw
    (by
      rintro ⟨t, a, j, ⟨r, i⟩, c⟩ ⟨t', a', j', ⟨r', i'⟩, c'⟩ h
      simp only [adIdx_RunSetupLaw, Prod.mk.injEq] at h
      obtain ⟨⟨rfl, ⟨rfl, rfl, rfl⟩, rfl⟩, rfl⟩ := h
      rfl)
    (by
      rintro ⟨⟨t, ⟨r, j, i⟩, a⟩, c⟩
      exact ⟨(t, a, j, (r, i), c), rfl⟩)

section Blocks

variable (U : PMF (Rg D))

theorem law_vec (n : ℕ) (hn : D.mb = n) : (fam U (Wb D)).map (fun A => (fins D.mb).map A) = lawL U n :=
  lawL_enum U (Enum.fin D.mb) (by rw [← hn]; simp [Enum.fin]) _ fun _ => rfl

theorem law_trap (χ : PMF (Rg D)) (n : ℕ) (hn : D.mb * D.K = n) :
    (fam (fam χ (Fin (setting D).τ)) (Wb D)).map
        (fun T => (fins D.mb).flatMap fun w => (fins (setting D).τ).map (T w)) = lawL χ n := by
  rw [map_pi_pi]
  exact lawL_enum χ ((Enum.fin D.mb).prod (Enum.fin (setting D).τ))
    (by rw [← hn]; simp only [Enum.prod, Enum.fin]; rw [length_sprod]; simp) _
    fun v => by simp only [flatMap_product]; rfl

theorem law_mats {ι : Type} [Fintype ι] [DecidableEq ι] (E : Enum ι) (n : ℕ)
    (hn : E.l.length * (4 * D.K) = n) :
    (fam (fam (fam U (Col (setting D).τ)) (Fin 2)) ι).map
        (fun H => E.l.flatMap fun k => matL (H k)) = lawL U n := by
  rw [map_pi_pi_pi]
  refine lawL_enum U (E.prod ((Enum.fin 2).prod (enumCols _))) ?_ _ fun v => ?_
  · rw [← hn]
    simp only [Enum.prod, Enum.fin, enumCols]
    rw [length_sprod, length_sprod]
    simp only [List.length_finRange, length_cols, setting_τ]
    ring
  · simp only [Enum.prod, Enum.fin, enumCols, map_sprod, matL, rowL]

theorem law_mat (n : ℕ) (hn : 4 * D.K = n) :
    (fam (fam U (Col (setting D).τ)) (Fin 2)).map
        (fun A : Fin 2 → Col (setting D).τ → Rg D => matL A) = lawL U n := by
  rw [map_pi_pi]
  refine lawL_enum U ((Enum.fin 2).prod (enumCols _)) ?_ _ fun v => ?_
  · rw [← hn]
    simp only [Enum.prod, Enum.fin, enumCols]
    try rw [length_sprod]
    simp only [List.length_finRange, length_cols, setting_τ]
    ring
  · simp only [Enum.prod, Enum.fin, enumCols, map_sprod, matL, rowL]

set_option synthInstance.maxSize 512 in
theorem law_ads {ι : Type} [Fintype ι] [DecidableEq ι] (E : Enum ι) (n : ℕ)
    (hn : E.l.length * (16 * D.K * D.K * D.K) = n) :
    (fam (fam (fam (fam U (Col (setting D).τ)) (Fin 2)) (Dig (setting D).τ)) ι).map
        (fun A => E.l.flatMap fun t => adL (A t)) = lawL U n := by
  rw [map_pi4]
  refine lawL_enum U (enumAd E _) ?_ _ fun v => ?_
  · rw [← hn]
    simp only [enumAd, Enum.map, Enum.prod, Enum.fin, enumCols, List.length_map]
    rw [length_sprod, length_sprod, length_sprod, length_sprod]
    simp only [List.length_finRange, length_cols, setting_τ]
    ring
  · simp only [enumAd, Enum.map, Enum.prod, Enum.fin, enumCols, List.map_map, map_sprod, adL,
      List.map_flatMap, Function.comp_def, adIdx_RunSetupLaw]

theorem law_d : (fam U (Fin 2)).map (fun d => [d 0, d 1]) = lawL U 2 :=
  lawL_enum U (Enum.fin 2) rfl _ fun _ => rfl

/-- `n` trapdoor entries `bitRing` from `n` coins. -/
theorem law_bits (n : ℕ) :
    (Samplers.coins n).map
        (fun cs => (List.range n).map fun r => (bitVal (Samplers.bit cs r) : Rg D)) =
      lawL bitLaw n := by
  have h := Samplers.coins_map_blocks n 1 (Samplers.bitRing D)
  rw [Samplers.bitRing_law, Nat.mul_one] at h
  rw [lawL, ← h, PMF.map_comp]
  congr 1
  funext cs
  simp only [Function.comp_apply]
  rw [ofFn_eq_range n fun j => Samplers.bitRing D (Samplers.block 1 cs j)]
  congr 1
  funext r
  simp [Samplers.bitRing, Samplers.block, Samplers.bit]

end Blocks

/-! ### The words of `setup` -/

/-- The elements of `setup`'s output, from the lists of ring elements its samplers draw. -/
noncomputable def setupG (l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉ : List (Rg D)) : List Bool :=
  encodeTuple [unchunk D.K (l₁.flatMap (coefsOf D) ++
      bRest D.N D.K D.mb (l₁.flatMap (coefsOf D)) (l₂.flatMap (coefsOf D)) ++
      l₃.flatMap (coefsOf D) ++ l₄.flatMap (coefsOf D) ++ l₅.flatMap (coefsOf D) ++
      l₆.flatMap (coefsOf D) ++ l₇.flatMap (coefsOf D) ++ l₈.flatMap (coefsOf D) ++
      l₉.flatMap (coefsOf D)),
    unchunk D.K ((l₁.flatMap (coefsOf D) ++
      bRest D.N D.K D.mb (l₁.flatMap (coefsOf D)) (l₂.flatMap (coefsOf D)) ++
      l₃.flatMap (coefsOf D) ++ l₄.flatMap (coefsOf D) ++ l₅.flatMap (coefsOf D) ++
      l₆.flatMap (coefsOf D) ++ l₇.flatMap (coefsOf D) ++ l₈.flatMap (coefsOf D) ++
      l₉.flatMap (coefsOf D)) ++ l₂.flatMap (coefsOf D))]

theorem rlist_bits (n : ℕ) (cs : List Bool) :
    rlist D.N D.K n (fun r => bitVal (Samplers.bit cs r)) =
      ((List.range n).map fun r => (bitVal (Samplers.bit cs r) : Rg D)).flatMap (coefsOf D) :=
  rlist_eq D n _

/-- The rows of `B`. -/
theorem brows_eq (Abar : Wb D → Rg D) (T : Wb D → Fin (setting D).τ → Rg D)
    (B2 : BCol (Wb D) (setting D).τ → Rg D) :
    (fins 2).flatMap (fun a => (bcols D).map ((Matrix.of ![trapRow Abar T, B2] :
        Matrix (Fin 2) (BCol (Wb D) (setting D).τ) (Rg D)) a)) =
      (fins D.mb).map Abar ++
        (fins (setting D).τ).map (fun c => (setting D).D.g c - ∑ w, Abar w * T w c) ++
        (bcols D).map B2 := by
  rw [show fins 2 = [0, 1] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, bcols, bcolsOf, List.map_append,
    List.map_map]
  rfl

theorem setup_words (κ : ℕ) (Abar : Wb D → Rg D) (T : Wb D → Fin (setting D).τ → Rg D)
    (B2 : BCol (Wb D) (setting D).τ → Rg D) (H : Jh D → Fin 2 → Col (setting D).τ → Rg D)
    (a : Pos κ → Col (setting D).τ → Rg D) (A0 : Fin 2 → Col (setting D).τ → Rg D)
    (Ain : Pos κ → Dig (setting D).τ → Fin 2 → Col (setting D).τ → Rg D)
    (Aaut : Fin (setting D).b → Dig (setting D).τ → Fin 2 → Col (setting D).τ → Rg D)
    (d : Fin 2 → Rg D) :
    setupG D ((fins D.mb).map Abar) ((fins D.mb).flatMap fun w => (fins (setting D).τ).map (T w))
        ((bcols D).map B2) ((jhs D).flatMap fun k => matL (H k)) ((fins κ).flatMap fun t => rowL (a t))
        (matL A0) ((fins κ).flatMap fun t => adL (Ain t)) ((fins D.b).flatMap fun t => adL (Aaut t))
        [d 0, d 1] =
      encodeTuple [mpkWord D (setup (⟨Abar, T, B2, H, a, A0, Ain, Aaut, d⟩ :
          SetupCoins (setting D) (Wb D) (Jh D) (Pos κ))).1,
        mskWord D (setup (⟨Abar, T, B2, H, a, A0, Ain, Aaut, d⟩ :
          SetupCoins (setting D) (Wb D) (Jh D) (Pos κ))).2] := by
  rw [setupG, bRest_eq D Abar T]
  simp only [mpkWord, mskWord, ringsWord, setup, mskList, mpkList, brows_eq, List.flatMap_append,
    List.append_assoc]

/-! ### The law of `setup` -/

/-- **The law of `setup`.** -/
theorem setup_law (S κ : ℕ) (hN : envG S κ "N" = D.N) (hK : envG S κ "K" = D.K)
    (hb : envG S κ "b" = D.b) (hmb : envG S κ "mb" = D.mb) (x : List Bool) :
    (⟨explutCircuit S, "setup", κ⟩ : Program).run x =
      (setupLawU D κ (Samplers.unifRingLaw D) bitLaw).map fun v =>
        encodeTuple [mpkWord D v.1, mskWord D v.2] := by
  rw [run_setup S κ hN hK x, hmb]
  simp only [sampleCoefs_unif, rlist_bits]
  refine (chain9 (coins_law D _ _ (by ring)) (law_bits D _) (coins_law D _ _ (by ring))
    (coins_law D _ _ (by ring)) (coins_law D _ _ (by ring)) (coins_law D _ _ (by ring))
    (coins_law D _ _ (by ring)) (coins_law D _ _ (by ring)) (coins_law D _ _ (by ring))
    (setupG D)).trans ?_
  symm
  have h1 := law_vec D (Samplers.unifRingLaw D) D.mb rfl
  have h2 := law_trap D bitLaw (envG S κ "Tn") (by rw [env_Tn, hmb, hK])
  have h3 := law_b D (Samplers.unifRingLaw D) (envG S κ "BC") (by rw [env_BC, hmb, hK])
  have h4 := law_mats D (Samplers.unifRingLaw D) (enumJhs D) (envG S κ "J2" * envG S κ "M4")
    (by simp only [enumJhs, jhs_eq, length_sprod, List.length_finRange, env_J2, env_M4, hb, hK]; ring)
  have h5 := law_rows D (Samplers.unifRingLaw D) (Enum.fin κ) (κ * envG S κ "C2")
    (by simp [Enum.fin, env_C2, hK])
  have h6 := law_mat D (Samplers.unifRingLaw D) (envG S κ "M4") (by rw [env_M4, hK])
  have h7 := law_ads D (Samplers.unifRingLaw D) (Enum.fin κ) (κ * envG S κ "AD")
    (by simp only [Enum.fin, List.length_finRange, env_AD, hK])
  have h8 := law_ads D (Samplers.unifRingLaw D) (Enum.fin (setting D).b) (envG S κ "b" * envG S κ "AD")
    (by simp only [Enum.fin, List.length_finRange, env_AD, hK, hb, setting_b])
  have h9 := law_d D (Samplers.unifRingLaw D)
  rw [← chain9 h1 h2 h3 h4 h5 h6 h7 h8 h9]
  simp only [setupLawU, setupCoinsLawU, PMF.map_bind, PMF.map_comp, Function.comp_def, Enum.fin,
    enumJhs]
  refine congrArg _ (funext fun a₁ => ?_)
  refine congrArg _ (funext fun a₂ => ?_)
  refine congrArg _ (funext fun a₃ => ?_)
  refine congrArg _ (funext fun a₄ => ?_)
  refine congrArg _ (funext fun a₅ => ?_)
  refine congrArg _ (funext fun a₆ => ?_)
  refine congrArg _ (funext fun a₇ => ?_)
  refine congrArg _ (funext fun a₈ => ?_)
  refine congrArg (fun f => PMF.map f _) (funext fun a₉ => ?_)
  exact (setup_words D κ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉).symm

/-- **`setup` meets its specification.** -/
theorem setupSpec : SetupSpec := fun κ =>
  setup_law (Dk κ) Sw κ (envD_N Sw κ) (envD_K Sw κ) (envD_b Sw κ) (envD_mb Sw κ) _

end AdvancedCryptography.ExpLUT.Arch

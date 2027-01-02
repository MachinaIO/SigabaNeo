import SigabaNeoStd.Encode.ListBlocks
import PE.ExpLUT.RunSetup

/-!
# The law of `setup`

From the run of `setup` (`run_setup`): the coins of its samplers, read as ring elements, have the
laws of `setupCoinsLawU`, and the elements it writes are the words of `setup`'s keys
(`setup_law`). Hence `setupSpec : SetupSpec`.
-/

set_option linter.overlappingInstances false

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo.Encode

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps SigabaNeo.Probability

open SigabaNeo SigabaNeo.Circuit Cslib Cslib.Probability Dim SigabaNeo.Lattices

/-! ### Reading ring elements back -/

variable (D : Dims)

/-- The gadget row's first `K` entries are the gadget. -/
theorem relems_gRow {i : ℕ} (hi : i < D.K) :
    relems D.N D.K ((gRow D.N D.K).take (D.K * D.N)) i = gad D.N D.K i := by
  rw [relems_take _ (Nat.mul_le_mul_right _ (by omega)), gRow, rlist_eq D, relems_flatMap,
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
  rw [relems_flatMap, relems_flatMap, getD_finRange_map _ _ w,
    show (w : ℕ) * D.K + i = w * (setting D).τ + i from rfl,
    getD_fins_flatMap (n := (setting D).τ) (fun _ => by rw [List.length_map, List.length_finRange])
      _ w (show i < (setting D).τ from h1)]
  exact congrArg (Abar w * ·) (getD_finRange_map (T w) 0 ⟨i, h1⟩)

/-! ### Laws of the blocks -/

/-- The index of an entry of a family of digit matrices, from its position `(t, a, j, ri, c)`. -/
def adIdx_RunSetupLaw {ι : Type} {τ : ℕ} (p : ι × (Fin 2 × (Col τ × (Col τ × Col τ)))) :
    (ι × (Dig τ × Fin 2)) × Col τ :=
  ((p.1, ((p.2.2.2.1.1, p.2.2.1, p.2.2.2.1.2), p.2.1)), p.2.2.2.2)

set_option synthInstance.maxSize 512 in
/-- The entries of a family of digit matrices, in the order of `adL`. -/
abbrev enumAd {ι : Type} [DecidableEq ι] (E : Enum ι) (τ : ℕ) : Enum ((ι × (Dig τ × Fin 2)) × Col τ) :=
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
  lawL_enum U (Enum.fin D.mb) (by rw [← hn]; simp +instances [Enum.fin]) _ fun _ => rfl

theorem law_trap (χ : PMF (Rg D)) (n : ℕ) (hn : D.mb * D.K = n) :
    (fam (fam χ (Fin (setting D).τ)) (Wb D)).map
        (fun T => (fins D.mb).flatMap fun w => (fins (setting D).τ).map (T w)) = lawL χ n := by
  rw [map_pi_pi]
  exact lawL_enum χ ((Enum.fin D.mb).prod (Enum.fin (setting D).τ))
    (by rw [← hn]; simp +instances only [Enum.prod, Enum.fin]; rw [List.length_product]; simp) _
    fun v => by simp only [flatMap_product]; rfl

theorem law_mats {ι : Type} [Fintype ι] [DecidableEq ι] (E : Enum ι) (n : ℕ)
    (hn : E.list.length * (4 * D.K) = n) :
    (fam (fam (fam U (Col (setting D).τ)) (Fin 2)) ι).map
        (fun H => E.list.flatMap fun k => matL (H k)) = lawL U n := by
  rw [map_pi_pi_pi]
  refine lawL_enum U (E.prod ((Enum.fin 2).prod (enumCols _))) ?_ _ fun v => ?_
  · rw [← hn]
    simp +instances only [Enum.prod, Enum.fin, enumCols]
    rw [List.length_product, List.length_product]
    simp only [List.length_finRange, length_cols, setting_τ]
    ring
  · simp +instances only [Enum.prod, Enum.fin, enumCols, map_sprod, matL, rowL]

theorem law_mat (n : ℕ) (hn : 4 * D.K = n) :
    (fam (fam U (Col (setting D).τ)) (Fin 2)).map
        (fun A : Fin 2 → Col (setting D).τ → Rg D => matL A) = lawL U n := by
  rw [map_pi_pi]
  refine lawL_enum U ((Enum.fin 2).prod (enumCols _)) ?_ _ fun v => ?_
  · rw [← hn]
    simp +instances only [Enum.prod, Enum.fin, enumCols]
    try rw [List.length_product]
    simp only [List.length_finRange, length_cols, setting_τ]
    ring
  · simp +instances only [Enum.prod, Enum.fin, enumCols, map_sprod, matL, rowL]

set_option synthInstance.maxSize 512 in
theorem law_ads {ι : Type} [Fintype ι] [DecidableEq ι] (E : Enum ι) (n : ℕ)
    (hn : E.list.length * (16 * D.K * D.K * D.K) = n) :
    (fam (fam (fam (fam U (Col (setting D).τ)) (Fin 2)) (Dig (setting D).τ)) ι).map
        (fun A => E.list.flatMap fun t => adL (A t)) = lawL U n := by
  rw [map_pi4]
  refine lawL_enum U (enumAd E _) ?_ _ fun v => ?_
  · rw [← hn]
    simp +instances only [enumAd, Enum.map, Enum.prod, Enum.fin, enumCols, List.length_map]
    rw [List.length_product, List.length_product, List.length_product, List.length_product]
    simp only [List.length_finRange, length_cols, setting_τ]
    ring
  · simp +instances only [enumAd, Enum.map, Enum.prod, Enum.fin, enumCols, List.map_map, map_sprod, adL,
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
  simp [Samplers.bitRing, RingSampler.bitRing, Samplers.block, Samplers.bit]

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
  let U := Samplers.unifRingLaw D
  let e := envG S κ
  trans (lawL U D.mb).bind fun l₁ =>
    (lawL bitLaw (e "Tn")).bind fun l₂ =>
    (lawL U (e "BC")).bind fun l₃ =>
    (lawL U (e "J2" * e "M4")).bind fun l₄ =>
    (lawL U (κ * e "C2")).bind fun l₅ =>
    (lawL U (e "M4")).bind fun l₆ =>
    (lawL U (κ * e "AD")).bind fun l₇ =>
    (lawL U (e "b" * e "AD")).bind fun l₈ =>
    (lawL U 2).map fun l₉ => setupG D l₁ l₂ l₃ l₄ l₅ l₆ l₇ l₈ l₉
  · dsimp only [e, U]
    refine bind_map_congr (coins_law D _ _ (by ring)) fun _ => ?_
    refine bind_map_congr (law_bits D _) fun _ => ?_
    iterate 6 refine bind_map_congr (coins_law D _ _ (by ring)) fun _ => ?_
    exact map_map_congr (coins_law D _ _ (by ring)) fun _ => rfl
  symm
  have h1 := law_vec D (Samplers.unifRingLaw D) D.mb rfl
  have h2 := law_trap D bitLaw (envG S κ "Tn") (by rw [env_Tn, hmb, hK])
  have h3 := law_b D (Samplers.unifRingLaw D) (envG S κ "BC") (by rw [env_BC, hmb, hK])
  have h4 := law_mats D (Samplers.unifRingLaw D) (enumJhs D) (envG S κ "J2" * envG S κ "M4")
    (by simp +instances only [enumJhs, jhs_eq, List.length_product, List.length_finRange, env_J2, env_M4, hb, hK]; ring)
  have h5 := law_rows D (Samplers.unifRingLaw D) (Enum.fin κ) (κ * envG S κ "C2")
    (by simp +instances [Enum.fin, env_C2, hK])
  have h6 := law_mat D (Samplers.unifRingLaw D) (envG S κ "M4") (by rw [env_M4, hK])
  have h7 := law_ads D (Samplers.unifRingLaw D) (Enum.fin κ) (κ * envG S κ "AD")
    (by simp +instances only [Enum.fin, List.length_finRange, env_AD, hK])
  have h8 := law_ads D (Samplers.unifRingLaw D) (Enum.fin (setting D).b) (envG S κ "b" * envG S κ "AD")
    (by simp +instances only [Enum.fin, List.length_finRange, env_AD, hK, hb, setting_b])
  have h9 := law_d D (Samplers.unifRingLaw D)
  simp +instances only [setupLawU, setupCoinsLawU, PMF.map_bind, PMF.map_comp, Function.comp_def, Enum.fin,
    enumJhs]
  refine bind_map_congr h1 fun a₁ => ?_
  refine bind_map_congr h2 fun a₂ => ?_
  refine bind_map_congr h3 fun a₃ => ?_
  refine bind_map_congr h4 fun a₄ => ?_
  refine bind_map_congr h5 fun a₅ => ?_
  refine bind_map_congr h6 fun a₆ => ?_
  refine bind_map_congr h7 fun a₇ => ?_
  refine bind_map_congr h8 fun a₈ => ?_
  exact map_map_congr h9 fun a₉ => (setup_words D κ a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉).symm

/-- **`setup` meets its specification.** -/
theorem setupSpec : SetupSpec := fun κ =>
  setup_law (Dk κ) Sw κ (envD_N Sw κ) (envD_K Sw κ) (envD_b Sw κ) (envD_mb Sw κ) _

end AdvancedCryptography.ExpLUT.Arch

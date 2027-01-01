import PE.ExpLUT.RunEncMathRows
import PE.ExpLUT.RunSim

/-!
# `encOutLaw` is the law of the scheme's encryption (`encMath : EncMath`)

The eight coin blocks of `enc` have the laws of the eight coin families of `Enc` (`chain8`): the
secret and the error of `c_m` are single `CBD(η)` draws, the other six blocks list independent
errors in the order of the ciphertext. On the coins `r`, the output word of `enc` is the word of
`encrypt … r` (`ctFinal_ctList`).
-/

namespace AdvancedCryptography.ExpLUT.Arch.EncRun

open SigabaNeo.Encode

open SigabaNeo.Probability

open SigabaNeo SigabaNeo.Lattices Dim
open AdvancedCryptography.PE.BranchingProgram

/-! ### The laws of the coin blocks -/

/-- A family over pairs of digit encodings, listed as `cdL` blocks. -/
theorem law_digs_pair (D : Dims) (U : PMF (Rg D)) {ι : Type} [Fintype ι] [DecidableEq ι] (E : Enum ι)
    (n : ℕ) (hn : E.list.length * (8 * D.K * D.K * D.K) = n) :
    (fam (fam U (Col (setting D).τ)) (ι × Dig (setting D).τ)).map
        (fun e => E.list.flatMap fun t => cdL fun d c => e (t, d) c) = lawL U n := by
  rw [← law_digs D U E n hn]
  exact (map_pi_pi (fam U (Col (setting D).τ))
    (fun c : ι → Dig (setting D).τ → Col (setting D).τ → Rg D => E.list.flatMap fun t => cdL (c t))).symm

/-! ### The law of `enc` -/

section Main

variable (S κ : ℕ) (mpk : MPKt (dims S κ) κ) (x : Growing.Attribute κ) (μ : Bool)

/-- The output word of `enc` from the secret and the samples. -/
noncomputable def encG (s : Rg (dims S κ)) (L1 L2 L3 L4 L5 L6 : List (Rg (dims S κ)))
    (em : Rg (dims S κ)) : List Bool :=
  encodeTuple [ringsWord (dims S κ) ((List.range (Cc (dims S κ) κ)).map
    (ctFinal (dims S κ) κ S (mpOf (dims S κ) mpk) (xvOf x) μ s L1 L2 L3 L4 L5 L6 em))]

theorem encOutLaw_eq :
    encOutLaw S κ mpk x μ =
      (Samplers.χs S κ).bind fun s =>
      (lawL (Samplers.χe S κ) (BC (dims S κ))).bind fun L1 =>
      (lawL (Samplers.χe S κ) (J2 (dims S κ) * C2 (dims S κ))).bind fun L2 =>
      (lawL (Samplers.χfl S κ) ((dims S κ).b * CD (dims S κ))).bind fun L3 =>
      (lawL (Samplers.χfl S κ) (κ * C2 (dims S κ))).bind fun L4 =>
      (lawL (Samplers.χfl S κ) (κ * CD (dims S κ))).bind fun L5 =>
      (lawL (Samplers.χfl S κ) (C2 (dims S κ))).bind fun L6 =>
      (Samplers.χe S κ).map fun em => encG S κ mpk x μ s L1 L2 L3 L4 L5 L6 em := by
  unfold encOutLaw
  refine bind_map_congr ((coins_map_first_block _ _).trans (Samplers.χs_coins S κ)) fun _ => ?_
  iterate 2
    refine bind_map_congr ((coins_map_list _ _ _).trans
      (congrArg (lawL · _) (Samplers.χe_coins S κ))) fun _ => ?_
  iterate 4
    refine bind_map_congr ((coins_map_list _ _ _).trans
      (congrArg (lawL · _) (Samplers.χfl_coins S κ))) fun _ => ?_
  exact map_map_congr ((coins_map_first_block _ _).trans (Samplers.χe_coins S κ)) fun _ => rfl

theorem encLaw_eq :
    (encLaw (setting (dims S κ)) (Wb (dims S κ)) (Jh (dims S κ)) (Pos κ) (Samplers.χs S κ)
        (Samplers.χe S κ) (Samplers.χfl S κ) (helperMap (dims S κ)) S (half (dims S κ)) mpk
        (Predicate.attr x) (msgR (dims S κ) μ)).map (fun c => encodeTuple [ctWord (dims S κ) c]) =
      (Samplers.χs S κ).bind fun s =>
      (lawL (Samplers.χe S κ) (BC (dims S κ))).bind fun L1 =>
      (lawL (Samplers.χe S κ) (J2 (dims S κ) * C2 (dims S κ))).bind fun L2 =>
      (lawL (Samplers.χfl S κ) ((dims S κ).b * CD (dims S κ))).bind fun L3 =>
      (lawL (Samplers.χfl S κ) (κ * C2 (dims S κ))).bind fun L4 =>
      (lawL (Samplers.χfl S κ) (κ * CD (dims S κ))).bind fun L5 =>
      (lawL (Samplers.χfl S κ) (C2 (dims S κ))).bind fun L6 =>
      (Samplers.χe S κ).map fun em => encG S κ mpk x μ s L1 L2 L3 L4 L5 L6 em := by
  have hF : (fun c => encodeTuple [ctWord (dims S κ) c]) ∘
      encrypt (helperMap (dims S κ)) S (half (dims S κ)) mpk (Predicate.attr x) (msgR (dims S κ) μ) =
      fun r => encG S κ mpk x μ r.s (eL1 r) (eL2 r) (eL3 r) (eL4 r) (eL5 r) (eL6 r) r.em := by
    funext r
    simp only [Function.comp_apply, ctWord, encG]
    rw [ctFinal_ctList]
  rw [encLaw, PMF.map_comp, hF]
  simp only [encCoinsLaw, PMF.map_bind, PMF.map_comp, Function.comp_def]
  refine bind_map_congr (PMF.map_id (Samplers.χs S κ)) fun _ => ?_
  refine bind_map_congr (law_b (dims S κ) (Samplers.χe S κ) (BC (dims S κ)) rfl) fun _ => ?_
  refine bind_map_congr (law_h (dims S κ) (Samplers.χe S κ)
    (J2 (dims S κ) * C2 (dims S κ)) rfl) fun _ => ?_
  refine bind_map_congr (law_digs_pair (dims S κ) (Samplers.χfl S κ) (Enum.fin (dims S κ).b)
    ((dims S κ).b * CD (dims S κ)) (by simp +instances [Enum.fin])) fun _ => ?_
  refine bind_map_congr (law_rows (dims S κ) (Samplers.χfl S κ) (Enum.fin κ)
    (κ * C2 (dims S κ)) (by simp +instances [Enum.fin])) fun _ => ?_
  refine bind_map_congr (law_digs_pair (dims S κ) (Samplers.χfl S κ) (Enum.fin κ)
    (κ * CD (dims S κ)) (by simp +instances [Enum.fin])) fun _ => ?_
  refine bind_map_congr (law_row (dims S κ) (Samplers.χfl S κ) (C2 (dims S κ)) rfl) fun _ => ?_
  rfl

/-- **`encOutLaw` is the law of `Enc`.** -/
theorem encMath : EncMath := fun S κ mpk x μ =>
  (encOutLaw_eq S κ mpk x μ).trans (encLaw_eq S κ mpk x μ).symm

end Main

end AdvancedCryptography.ExpLUT.Arch.EncRun

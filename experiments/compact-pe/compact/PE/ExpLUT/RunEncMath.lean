import PE.ExpLUT.RunEncMathRows
import PE.ExpLUT.RunSimBase

/-!
# `encOutLaw` is the law of the scheme's encryption (`encMath : EncMath`)

The eight coin blocks of `enc` have the laws of the eight coin families of `Enc` (`chain8`): the
secret and the error of `c_m` are single `CBD(η)` draws, the other six blocks list independent
errors in the order of the ciphertext. On the coins `r`, the output word of `enc` is the word of
`encrypt … r` (`ctFinal_ctList`).
-/

namespace AdvancedCryptography.ExpLUT.Arch.EncRun

open SigabaNeo SigabaNeo.Lattices Dim
open AdvancedCryptography.PE.BranchingProgram

/-- **Eight independent blocks.** Mapping each block before the continuation. -/
theorem chain8 {α₁ α₂ α₃ α₄ α₅ α₆ α₇ α₈ β₁ β₂ β₃ β₄ β₅ β₆ β₇ β₈ γ : Type}
    {p₁ : PMF α₁} {p₂ : PMF α₂} {p₃ : PMF α₃} {p₄ : PMF α₄} {p₅ : PMF α₅} {p₆ : PMF α₆}
    {p₇ : PMF α₇} {p₈ : PMF α₈} {f₁ : α₁ → β₁} {f₂ : α₂ → β₂} {f₃ : α₃ → β₃} {f₄ : α₄ → β₄}
    {f₅ : α₅ → β₅} {f₆ : α₆ → β₆} {f₇ : α₇ → β₇} {f₈ : α₈ → β₈} {q₁ : PMF β₁} {q₂ : PMF β₂}
    {q₃ : PMF β₃} {q₄ : PMF β₄} {q₅ : PMF β₅} {q₆ : PMF β₆} {q₇ : PMF β₇} {q₈ : PMF β₈}
    (h₁ : p₁.map f₁ = q₁) (h₂ : p₂.map f₂ = q₂) (h₃ : p₃.map f₃ = q₃) (h₄ : p₄.map f₄ = q₄)
    (h₅ : p₅.map f₅ = q₅) (h₆ : p₆.map f₆ = q₆) (h₇ : p₇.map f₇ = q₇) (h₈ : p₈.map f₈ = q₈)
    (G : β₁ → β₂ → β₃ → β₄ → β₅ → β₆ → β₇ → β₈ → γ) :
    (p₁.bind fun a₁ => p₂.bind fun a₂ => p₃.bind fun a₃ => p₄.bind fun a₄ =>
      p₅.bind fun a₅ => p₆.bind fun a₆ => p₇.bind fun a₇ => p₈.map fun a₈ =>
        G (f₁ a₁) (f₂ a₂) (f₃ a₃) (f₄ a₄) (f₅ a₅) (f₆ a₆) (f₇ a₇) (f₈ a₈)) =
    (q₁.bind fun b₁ => q₂.bind fun b₂ => q₃.bind fun b₃ => q₄.bind fun b₄ =>
      q₅.bind fun b₅ => q₆.bind fun b₆ => q₇.bind fun b₇ => q₈.map fun b₈ =>
        G b₁ b₂ b₃ b₄ b₅ b₆ b₇ b₈) := by
  subst h₁ h₂ h₃ h₄ h₅ h₆ h₇ h₈
  simp only [PMF.bind_map, PMF.map_comp, Function.comp_def]

/-! ### The laws of the coin blocks -/

/-- `n` blocks of `k` coins, each mapped by `f`, listed in order. -/
theorem blocks_law {α : Type} [Finite α] (n k : ℕ) (f : List Bool → α) :
    (Samplers.coins (n * k)).map (fun cs => (List.range n).map fun r => f (Samplers.block k cs r)) =
      lawL ((Samplers.coins k).map f) n := by
  rw [lawL, ← Samplers.coins_map_blocks n k f, PMF.map_comp]
  congr 1
  funext cs
  exact (ofFn_eq_range n _).symm

/-- One block of `k` coins, mapped by `f`. -/
theorem block0_law {α : Type} [Finite α] (k : ℕ) (f : List Bool → α) :
    (Samplers.coins (1 * k)).map (fun cs => f (Samplers.block k cs 0)) = (Samplers.coins k).map f := by
  have h := congrArg (PMF.map fun v : Fin 1 → α => v 0) (Samplers.coins_map_blocks 1 k f)
  rw [PMF.map_comp, Cslib.Probability.PMF.pi_map_eval] at h
  exact h

/-- A family over pairs of digit encodings, listed as `cdL` blocks. -/
theorem law_digs_pair (D : Dims) (U : PMF (Rg D)) {ι : Type} [Fintype ι] [DecidableEq ι] (E : Enum ι)
    (n : ℕ) (hn : E.l.length * (8 * D.K * D.K * D.K) = n) :
    (fam (fam U (Col (setting D).τ)) (ι × Dig (setting D).τ)).map
        (fun e => E.l.flatMap fun t => cdL fun d c => e (t, d) c) = lawL U n := by
  rw [← law_digs D U E n hn]
  exact (map_pi_pi (fam U (Col (setting D).τ))
    (fun c : ι → Dig (setting D).τ → Col (setting D).τ → Rg D => E.l.flatMap fun t => cdL (c t))).symm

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
      (Samplers.χe S κ).map fun em => encG S κ mpk x μ s L1 L2 L3 L4 L5 L6 em :=
  chain8 ((block0_law _ _).trans (Samplers.χs_coins S κ))
    ((blocks_law _ _ _).trans (congrArg (lawL · _) (Samplers.χe_coins S κ)))
    ((blocks_law _ _ _).trans (congrArg (lawL · _) (Samplers.χe_coins S κ)))
    ((blocks_law _ _ _).trans (congrArg (lawL · _) (Samplers.χfl_coins S κ)))
    ((blocks_law _ _ _).trans (congrArg (lawL · _) (Samplers.χfl_coins S κ)))
    ((blocks_law _ _ _).trans (congrArg (lawL · _) (Samplers.χfl_coins S κ)))
    ((blocks_law _ _ _).trans (congrArg (lawL · _) (Samplers.χfl_coins S κ)))
    ((block0_law _ _).trans (Samplers.χe_coins S κ)) (encG S κ mpk x μ)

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
  rw [← chain8 (PMF.map_id (Samplers.χs S κ))
    (law_b (dims S κ) (Samplers.χe S κ) (BC (dims S κ)) rfl)
    (law_h (dims S κ) (Samplers.χe S κ) (J2 (dims S κ) * C2 (dims S κ)) rfl)
    (law_digs_pair (dims S κ) (Samplers.χfl S κ) (Enum.fin (dims S κ).b) ((dims S κ).b * CD (dims S κ))
      (by simp [Enum.fin]))
    (law_rows (dims S κ) (Samplers.χfl S κ) (Enum.fin κ) (κ * C2 (dims S κ)) (by simp [Enum.fin]))
    (law_digs_pair (dims S κ) (Samplers.χfl S κ) (Enum.fin κ) (κ * CD (dims S κ)) (by simp [Enum.fin]))
    (law_row (dims S κ) (Samplers.χfl S κ) (C2 (dims S κ)) rfl) (PMF.map_id (Samplers.χe S κ))]
  simp only [encCoinsLaw, PMF.map_bind, PMF.map_comp, Function.comp_def]
  rfl

/-- **`encOutLaw` is the law of `Enc`.** -/
theorem encMath : EncMath := fun S κ mpk x μ =>
  (encOutLaw_eq S κ mpk x μ).trans (encLaw_eq S κ mpk x μ).symm

end Main

end AdvancedCryptography.ExpLUT.Arch.EncRun

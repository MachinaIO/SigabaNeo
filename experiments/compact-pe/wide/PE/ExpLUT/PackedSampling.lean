import PE.ExpLUT.PackedGame
import SigabaNeoStd.Lattices.CircularRingLWEInst

/-!
# Direct sampling for the packed public row format

Each sampler keeps the order of the original draws, replacing the two digit
families indexed by `Dig` with families indexed by `Position`. The projections
preserve the full joint law, including the shared trapdoor in setup.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.PublicRow
open SigabaNeo.Lattices Cslib.Probability

private def digitSplit (τ : ℕ) : Dig τ ≃ Position τ ⊕ Position τ where
  toFun d := if d.1 = 0 then .inl d.2 else .inr d.2
  invFun := Sum.elim (fun p => (0, p)) (fun p => (1, p))
  left_inv := by
    rintro ⟨i, p⟩
    fin_cases i <;> rfl
  right_inv := by
    rintro (p | p) <;> rfl

/-- Discarding the first summand leaves the product law on the second. -/
theorem pi_lower {X : Type} [Finite X] (μ : PMF X) (τ : ℕ) :
    (PMF.pi fun _ : Dig τ => μ).map lower = (PMF.pi fun _ : Position τ => μ) := by
  rw [← pi_comp_equiv μ (digitSplit τ), PMF.map_comp, PMF.map, pi_sum_bind]
  change (PMF.pi fun _ : Position τ => μ).bind (fun _ =>
    (PMF.pi fun _ : Position τ => μ).bind PMF.pure) = _
  rw [PMF.bind_const, PMF.bind_pure]

/-- Restrict each independently drawn array to its lower digit positions. -/
theorem pi_lower_family (I : Type) [Fintype I] {X : Type} [Finite X] (μ : PMF X) (τ : ℕ) :
    (PMF.pi fun _ : I => PMF.pi fun _ : Dig τ => μ).map (fun f => lower ∘ f) =
      (PMF.pi fun _ : I => PMF.pi fun _ : Position τ => μ) := by
  simpa only [pi_lower, Function.comp_def] using
    (PMF.pi_map (fun _ : I => PMF.pi fun _ : Dig τ => μ) (fun _ => lower)).symm

/-- The flat product index used for the independent encryption errors. -/
theorem iidFam_lower (I : Type) [Fintype I] {X : Type} [Fintype X] (μ : PMF X) (τ : ℕ) :
    (iidFam μ (I × Dig τ) (Col τ)).map (fun f p => f (p.1, 1, p.2)) =
      iidFam μ (I × Position τ) (Col τ) := by
  have h := pi_lower_family I (iidLaw μ (Col τ)) τ
  rw [← pi_curry (ι := I) (κ := Dig τ), ← pi_curry (ι := I) (κ := Position τ),
    PMF.map_comp] at h
  have h' := congrArg (PMF.map Function.uncurry) h
  rw [PMF.map_comp, PMF.map_comp] at h'
  exact h'.trans (PMF.map_id _)

/-- Uniform nested arrays, for both public matrices and ciphertext rows. -/
theorem uniform_lower_family (I X : Type) [Fintype I] [DecidableEq I] [Fintype X]
    [Nonempty X] (τ : ℕ) :
    (PMF.uniformOfFintype (I → Dig τ → X)).map (fun f => lower ∘ f) =
      PMF.uniformOfFintype (I → Position τ → X) := by
  simpa only [PMF.pi_uniformOfFintype] using pi_lower_family I (PMF.uniformOfFintype X) τ

variable {R : Type} [CommRing R] [Fintype R] (S : Setting R) (Wb J Pos : Type)
  [Fintype Wb] [Fintype J] [Fintype Pos]

/-- Draw the packed encryption coins directly, omitting both top error arrays. -/
def randomnessLaw (χs χ χfl : PMF R) : PMF (Randomness S Wb J Pos) :=
  χs.bind fun s =>
  (iidLaw χ (BCol Wb S.τ)).bind fun eb =>
  (iidFam χ J (Col S.τ)).bind fun eh =>
  (iidFam χfl (Fin S.b × Position S.τ) (Col S.τ)).bind fun eaut =>
  (iidFam χfl Pos (Col S.τ)).bind fun ein =>
  (iidFam χfl (Pos × Position S.τ) (Col S.τ)).bind fun edin =>
  (iidLaw χfl (Col S.τ)).bind fun e0 =>
  χ.map fun em => ⟨s, eb, eh, fun t d => eaut (t, d), ein, fun t d => edin (t, d), e0, em⟩

theorem encCoinsLaw_map_randomness (χs χ χfl : PMF R) :
    (encCoinsLaw S Wb J Pos χs χ χfl).map randomness = randomnessLaw S Wb J Pos χs χ χfl := by
  simp only [encCoinsLaw, randomnessLaw, ← iidFam_lower, PMF.map_bind, PMF.bind_map, PMF.map_comp]
  rfl

variable [DecidableEq Wb] [DecidableEq J] [DecidableEq Pos]

/-- Draw just the lower public digit matrices. The same trapdoor determines the first
row of the public key and is returned alongside that key in the private state. -/
def pairLaw (χT : PMF R) : PMF (Public S Wb J Pos × Private S Wb J Pos) :=
  (PMF.uniformOfFintype (Wb → R)).bind fun Abar =>
  (iidFam χT Wb (Fin S.τ)).bind fun T =>
  (PMF.uniformOfFintype (BCol Wb S.τ → R)).bind fun B2 =>
  (PMF.uniformOfFintype (J → Matrix (Fin 2) (Col S.τ) R)).bind fun H =>
  (PMF.uniformOfFintype (Pos → Col S.τ → R)).bind fun a =>
  (PMF.uniformOfFintype (Matrix (Fin 2) (Col S.τ) R)).bind fun A0 =>
  (PMF.uniformOfFintype (Pos → Position S.τ → Matrix (Fin 2) (Col S.τ) R)).bind fun Ain =>
  (PMF.uniformOfFintype (Fin S.b → Position S.τ → Matrix (Fin 2) (Col S.τ) R)).bind fun Aaut =>
  (PMF.uniformOfFintype (Fin 2 → R)).map fun d =>
    let p : Public S Wb J Pos :=
      ⟨Matrix.of ![trapRow (S := S) Abar T, B2], H, a, A0, Ain, Aaut, d⟩
    (p, (p, T))

theorem setupLaw_map_pair (χT : PMF R) :
    (setupLaw S Wb J Pos χT).map pair = pairLaw S Wb J Pos χT := by
  simp only [setupLaw, setupCoinsLaw, pairLaw, ← uniform_lower_family, PMF.map_bind,
    PMF.bind_map, PMF.map_comp]
  rfl

/-- Uniform simulation of the packed ciphertext in the sampling order of `ctU`. -/
def payloadU : PMF (Payload S Wb J Pos) :=
  (PMF.uniformOfFintype (BCol Wb S.τ → R)).bind fun b =>
  (PMF.uniformOfFintype (J → Col S.τ → R)).bind fun h =>
  (PMF.uniformOfFintype R).bind fun cm =>
  (PMF.uniformOfFintype (Pos → Col S.τ → R)).bind fun cb =>
  (PMF.uniformOfFintype (Col S.τ → R)).bind fun c0 =>
  (PMF.uniformOfFintype (Pos → Position S.τ → Col S.τ → R)).bind fun cin =>
  (PMF.uniformOfFintype (Fin S.b → Position S.τ → Col S.τ → R)).map fun caut =>
    ⟨b, h, caut, cb, cin, c0, cm⟩

theorem ctU_map_data : (ctU S Wb J Pos).map data = payloadU S Wb J Pos := by
  simp only [ctU, payloadU, ← uniform_lower_family, PMF.map_bind, PMF.bind_map, PMF.map_comp]
  rfl

end AdvancedCryptography.ExpLUT.PublicRow

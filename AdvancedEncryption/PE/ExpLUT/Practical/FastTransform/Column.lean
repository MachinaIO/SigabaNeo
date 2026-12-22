import PE.ExpLUT.Practical.FastTransform.Model

namespace AdvancedEncryption.ExpLUT.Practical.FastTransform
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint Source
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}

open BlockSampler SamplerError
variable [NeZero p.q] (d : ℕ) (I : Input p) (P : Profile p) (D : Tables p)

variable {α β : Type}
theorem chain {a : PMF (Option α)} {b : PMF α}
    {f : α → PMF (Option β)} {g : α → PMF β} {ε δ : ℝ≥0∞}
    (ha : CloseTo a (b.map some) ε) (hf : ∀ x, CloseTo (f x) ((g x).map some) δ) :
    CloseTo (proceed a f) ((b.bind g).map some) (ε+δ) := by
  have e : (b.bind g).map some = proceed (b.map some) (fun x => (g x).map some) := by
    rw [proceed, PMF.bind_map, PMF.map_bind]
    rfl
  rw [e]
  apply ha.bind
  intro x hx
  obtain ⟨y, _, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hx
  exact hf y

theorem passMap {a : PMF (Option α)} {b : PMF α} {ε : ℝ≥0∞}
    (h : CloseTo a (b.map some) ε) (f : α → β) :
    CloseTo (a.map (Option.map f)) ((b.map f).map some) ε := by
  have e := h.map (Option.map f)
  rw [PMF.map_comp] at e
  rw [PMF.map_comp]
  exact e

def resultQ : PMF (Option (Column p)) :=
  proceed (perturbation D (fastScheme d I P)) fun y =>
    let v := syndrome I y
    (gSteps D v (GPV.schedule p) ⟨0,0⟩).map
      (Option.map fun d => y + stack I.T (finish P.ok v d))

theorem result_exact {x : Column p} (hx : some x ∈ (resultQ d I P D).support) :
    row I x = I.u := by
  obtain ⟨y, _, hy⟩ := (PMF.mem_support_bind_iff _ _ _).mp hx
  cases y with
  | none => simp at hy
  | some y =>
    obtain ⟨d, _, eq⟩ := (PMF.mem_support_map_iff _ _ _).mp hy
    cases d with
    | none => contradiction
    | some d =>
      have he : y + stack I.T (finish P.ok (syndrome I y) d) = x := Option.some.inj eq
      rw [← he]
      exact preimage_eq I (G_finish _ _ _)

theorem result_tv {r g : ℝ≥0∞}
    (hr : ∀ a, discrepancy (D.rounding a)
      (CDT.roundDraw (fastScheme d I P).pos a P.gadget.f P.roundCut P.gadget.k) ≤ r)
    (hg : ∀ v e d, discrepancy (D.gadget v e d) (finiteDigit P v e d) ≤ g) :
    CloseTo (resultQ d I P D) ((impl I (fastScheme d I P)).map some) (overhead I P D r g) := by
  unfold resultQ impl samplePre PreimageSampling.run overhead
  refine chain (perturbation_tv D _ hr) fun y => ?_
  rw [sampleG, ← GPV.schedule_length P.ok]
  simp only [PMF.map_comp, Function.comp_def]
  have h := passMap (gSteps_tv P D (syndrome I y) (hg _) (GPV.schedule p) ⟨0,0⟩)
    (fun d => y + stack I.T (finish P.ok (syndrome I y) d))
  rw [PMF.map_comp] at h
  exact h

theorem table_tv (h : Strict.DrawBounds I P D) :
    CloseTo (resultQ d I P D) ((impl I (fastScheme d I P)).map some)
      (ENNReal.ofReal (calls p * (1/2^50:ℝ))) := by
  apply (result_tv d I P D h.rounding h.digit).mono
  rw [overhead, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast, calls,
    Nat.cast_add, Nat.cast_add, add_mul, add_mul]
  exact add_le_add (add_le_add (mul_le_mul_right h.grid _) le_rfl) le_rfl

open Cslib SigabaNeo.Encode SigabaNeo.Tape.Reject FiniteSampler
def columnQ : Draw (Option (Column p)) :=
  (FiniteSampler.perturb D (fastScheme d I P)).attempt (FiniteSampler.width * (GPV.schedule p).length) fun y =>
    let v := syndrome I y
    ((steps D v (GPV.schedule p) ⟨0,0⟩).map
      (Option.map fun d => y + stack I.T (finish P.ok v d))).read

theorem column_lawQ : (columnQ d I P D).law = resultQ d I P D := by
  rw [columnQ, Draw.law_attempt, perturb_law, resultQ]
  congr 1
  funext y
  dsimp only [Draw.map]
  rw [← PMF.map_comp, ← steps_law, Draw.law, steps_size]

theorem column_exactQ (w : List Bool) (hw : w.length = (columnQ d I P D).size)
    {x : Column p} (hx : (columnQ d I P D).read w = some x) : row I x = I.u := by
  apply result_exact d I P D
  rw [← column_lawQ, Draw.law]
  exact (PMF.mem_support_map_iff _ _ _).mpr
    ⟨w, BitString.mem_support_uniformList_iff.mpr hw, hx⟩


end
end AdvancedEncryption.ExpLUT.Practical.FastTransform

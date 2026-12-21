import PE.ExpLUT.Practical.Assumptions
import PE.AgreementHiding
import CslibFrontier.Probability.StatisticalDistance.CloseTo

/-! Reduction accounting for the practical registry. A transcript compiler
must work for each admissible interactive adversary, including its adaptive
queries. A single fixed-query instance does not supply such a compiler. -/

namespace AdvancedEncryption.ExpLUT.Practical
open SigabaNeo Cslib Filter

noncomputable section
variable {ι : Type} (S : Schedule ι) (θ : ι) (n : ℕ)

def stage (w : World) := hybrid (S.instanceAt θ n) (S.kernels θ n) w

/-- The statistical endpoints and the exact real-sample simulation required
of the circular reduction. B consumes the programmed view and R consumes
the circular instance. The same B observes H1, H2 and H3. -/
structure Alignment (real ideal : PMF (List Bool)) (D B R : Machine)
    (e01 e45 : ℝ) : Prop where
  start : |D.acceptProb real - B.acceptProb (stage S θ n .h1)| ≤ e01
  simulate : B.acceptProb (stage S θ n .h3) =
    R.acceptProb ((S.instanceAt θ n).circularLaw true)
  finish : |R.acceptProb ((S.instanceAt θ n).circularLaw false) - D.acceptProb ideal| ≤ e45

/-- Distributional version of the alignment obligation. The endpoint
conditions may be discharged by statistical distance on the full outputs. -/
theorem Alignment.of_tv {real ideal : PMF (List Bool)} {D B R : Machine} {e f : ℝ}
    (he : 0 ≤ e) (hf : 0 ≤ f)
    (start : Probability.CloseTo (real.bind D.run)
      ((stage S θ n .h1).bind B.run) (ENNReal.ofReal e))
    (sim : (stage S θ n .h3).bind B.run =
      ((S.instanceAt θ n).circularLaw true).bind R.run)
    (finish : Probability.CloseTo (((S.instanceAt θ n).circularLaw false).bind R.run)
      (ideal.bind D.run) (ENNReal.ofReal f)) :
    Alignment S θ n real ideal D B R e f := by
  constructor
  · simpa only [Machine.acceptProb, PMF.toOuterMeasure_apply_singleton] using
      Probability.CloseTo.abs_toReal_sub_le he start {[true]}
  · unfold Machine.acceptProb
    rw [sim]
  · simpa only [Machine.acceptProb, PMF.toOuterMeasure_apply_singleton] using
      Probability.CloseTo.abs_toReal_sub_le hf finish {[true]}

private theorem five (a b c d e f : ℝ) :
    (a-f)^2 ≤ 5 * ((a-b)^2 + (b-c)^2 + (c-d)^2 + (d-e)^2 + (e-f)^2) := by
  have aux (x y z u v : ℝ) :
      (x+y+z+u+v)^2 ≤ 5*(x^2+y^2+z^2+u^2+v^2) := by
    linarith only [sq_nonneg (x-y), sq_nonneg (x-z), sq_nonneg (x-u), sq_nonneg (x-v),
      sq_nonneg (y-z), sq_nonneg (y-u), sq_nonneg (y-v), sq_nonneg (z-u),
      sq_nonneg (z-v), sq_nonneg (u-v)]
  convert aux (a-b) (b-c) (c-d) (d-e) (e-f) using 2
  ring

def edge (r : Relaxation) : Problem := (assumptions S r).problem θ n

/-- Five transitions, with the two endpoint errors kept separate. -/
theorem hybrid_gain {real ideal : PMF (List Bool)} {D B R : Machine} {e f : ℝ}
    (h : Alignment S θ n real ideal D B R e f) :
    (Problem.decision real ideal).gain D ≤ 5 * (e^2 +
      (edge S θ n .hintCircular).gain B + (edge S θ n .smallSigma).gain B +
      (edge S θ n .circularQ).gain R + f^2) := by
  have t := five (D.acceptProb real) (B.acceptProb (stage S θ n .h1))
    (B.acceptProb (stage S θ n .h2)) (B.acceptProb (stage S θ n .h3))
    (R.acceptProb ((S.instanceAt θ n).circularLaw false)) (D.acceptProb ideal)
  apply t.trans
  have l := pow_le_pow_left₀ (abs_nonneg _) h.start 2
  have r := pow_le_pow_left₀ (abs_nonneg _) h.finish 2
  rw [sq_abs] at l r
  have m : (B.acceptProb (stage S θ n .h3) -
      R.acceptProb ((S.instanceAt θ n).circularLaw false))^2 =
      (edge S θ n .circularQ).gain R := by rw [h.simulate]; rfl
  rw [m]
  exact mul_le_mul_of_nonneg_left (add_le_add (add_le_add_left
    (add_le_add_left (add_le_add_left l _) _) _) r) (by norm_num)

/-- A concrete compiler obligation. Its budget mentions only the costs of
the two machines and the statistical distances, never their gains. -/
def Compiles (U : PE.Universe) (p : PE.Params) (I : Impl PE.sig) (sim : Machine)
    (bits : ℕ) : Prop :=
  ∀ A : Machine 3, PE.Admissible U p I sim A → ∀ D : Machine,
    ∃ (B R : Machine) (e f : ℝ),
      Alignment S θ n ((PE.real U p I A).map PE.view)
        ((PE.ideal U p I sim A).map PE.view) D B R e f ∧
      (2:ℝ)^p.secBits * (5 * (e^2 + B.cost / (2:ℝ)^bits +
        B.cost / (2:ℝ)^bits + R.cost / (2:ℝ)^bits + f^2)) ≤
          ((A.cost + D.cost : ℕ) : ℝ)

theorem attributeHiding {U : PE.Universe} {p : PE.Params} {I : Impl PE.sig}
    {sim : Machine} {bits : ℕ} (compiler : Compiles S θ n U p I sim bits)
    (hard : ∀ r, PE.PointwiseHard (edge S θ n r) bits) :
    PE.AttributeHiding U p I := by
  refine ⟨sim, fun A ha D => ?_⟩
  obtain ⟨B,R,e,f,h,cost⟩ := compiler A ha D
  have bound (r : Relaxation) (M : Machine) :
      (edge S θ n r).gain M ≤ M.cost / (2:ℝ)^bits := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact hard r M
  apply le_trans (mul_le_mul_of_nonneg_left (hybrid_gain S θ n h) (by positivity))
  apply le_trans _ cost
  gcongr <;> apply bound

/-- A growing schedule with sufficient headroom in every registry entry
gives the PE experiment's indexed weak attribute hiding guarantee. -/
theorem indexedAttributeHiding (U : ℕ → PE.Universe) (p : ℕ → PE.Params)
    (I : ℕ → Impl PE.sig) (sim : ℕ → Machine)
    (premises : PracticalAssumptions S) (b : ℕ) (hb : 0 < b)
    (strength : ∀ r, (⟨b,1,0,by exact_mod_cast hb, Or.inl (by decide)⟩ : Growth) <
      S.strength r θ)
    (bits : ∀ᶠ n in atTop, n ≤ (p n).secBits)
    (compilers : ∀ᶠ n in atTop, Compiles S θ n (U n) (p n) (I n) (sim n) (b*n)) :
    PE.IndexedAttributeHiding U p Growth.linearExponent I := by
  have hp (r : Relaxation) : ∀ᶠ n in atTop, PE.PointwiseHard (edge S θ n r) (b*n) :=
    PE.eventually_pointwiseHard (premises r θ) b hb (strength r)
  apply PE.indexedHiding_of_concrete U p I bits
  filter_upwards [compilers, hp .hintCircular, hp .smallSigma, hp .circularQ]
    with i hc hh hs hq
  apply attributeHiding S θ i hc
  intro r
  cases r <;> assumption

open SigabaNeo.DSL in
/-- The attribute-hiding requirement of the DSL primitive. -/
theorem attributeHiding_requirement (U : ℕ → PE.Universe) (p : ℕ → PE.Params)
    (I : ℕ → Impl PE.sig) (sim : ℕ → Machine)
    (premises : PracticalAssumptions S) (b : ℕ) (hb : 0 < b)
    (strength : ∀ r, (⟨b,1,0,by exact_mod_cast hb, Or.inl (by decide)⟩ : Growth) <
      S.strength r θ)
    (bits : ∀ᶠ n in atTop, n ≤ (p n).secBits)
    (compilers : ∀ᶠ n in atTop, Compiles S θ n (U n) (p n) (I n) (sim n) (b*n))
    (J : ℕ → OracleImpl Oracle.none.ops) :
    (PredicateEncryption U p Growth.linearExponent (fun n => PE.preds (p n) (I n)) []).prop
      .attributeHiding Oracle.none (fun n => PE.toImpl (I n)) J :=
  PE.Hiding.attributeHiding_of_indexed U p _ I
    (indexedAttributeHiding S θ U p I sim premises b hb strength bits compilers) J

end
end AdvancedEncryption.ExpLUT.Practical

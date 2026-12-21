import PE.ExpLUT.Practical.Reliability.Targets

/-! Whole-column retries, including exhaustion. The TV cost uses the probability of consulting the next trial, uniformly in the trial limit. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

open SpectralSampler AnchorTail Correctness

variable {α β : Type}

/-- Only a failed first attempt consults the remaining trials. -/
theorem next_attempt (q : PMF (Option α)) (u v : PMF (Option α)) {δ : ℝ≥0∞}
    (h : CloseTo u v δ) :
    CloseTo (q.bind fun z => match z with | none => u | some a => PMF.pure (some a))
      (q.bind fun z => match z with | none => v | some a => PMF.pure (some a)) (q none * δ) := by
  intro E
  rw [PMF.toOuterMeasure_bind_apply,PMF.toOuterMeasure_bind_apply]
  let extra := ({none} : Set (Option α)).indicator (fun _ => δ)
  have he : avg q extra = q none * δ := by
    rw [avg, tsum_eq_single none]
    · simp [extra]
    · intro x hx
      simp [extra,hx]
  rw [← he,avg,← tsum_add]
  apply tsum_le_tsum
  intro x
  cases x with
  | none =>
    simpa [extra,mul_add] using mul_le_mul_of_nonneg_left (h E) (show 0 ≤ q none from bot_le)
  | some x => simp [extra]

theorem retry_tv {q v : PMF (Option α)} {ε a δ : ℝ≥0∞}
    (h : CloseTo q v ε) (ha : q none ≤ a) (hd : a*δ+ε ≤ δ) (r : ℕ) :
    CloseTo (Extension.retry q r) (Extension.retry v r) δ := by
  induction r with
  | zero => exact (CloseTo.refl _).mono bot_le
  | succ r ih =>
    rw [Extension.retry,Extension.retry]
    have ht := next_attempt q _ _ ih
    exact (ht.trans (h.bind_left _)).mono ((add_le_add (mul_le_mul_left ha _) le_rfl).trans hd)

def multiplier (e : ℝ) := 72*e/71

theorem accept_tv {q v : PMF (Option (Column p))} {e : ℝ} (he : 0 ≤ e)
    (h : CloseTo q v (ENNReal.ofReal e))
    (ha : q.toOuterMeasure (Extension.badColumn p) ≤ ENNReal.ofReal (1/72)) (r : ℕ) :
    CloseTo (ColumnRetry.accepted q r) (ColumnRetry.accepted v r)
      (ENNReal.ofReal (multiplier e)) := by
  refine retry_tv (h.map ColumnRetry.check) (a := ENNReal.ofReal (1/72)) ?_ ?_ r
  · rw [← PMF.toOuterMeasure_apply_singleton,PMF.toOuterMeasure_map_apply]
    exact le_trans (MeasureTheory.measure_mono (fun x hx => (ColumnRetry.check_none x).mp hx)) ha
  · rw [← ENNReal.ofReal_mul (by norm_num),← ENNReal.ofReal_add (by unfold multiplier; positivity) he]
    exact ENNReal.ofReal_le_ofReal (by unfold multiplier; linarith)

def retryRows (q : Sampler p) (r : ℕ) : Sampler p :=
  fun I => ColumnRetry.accepted (q I) r

variable [NeZero p.q]

def anchorsAt (q : Sampler p) (F : FinitePE.BP p) (K : PK p) (T : Trap p) (v : Key p) :=
  (independent fun i => q (FinitePE.target K T F v i)).map (fun a => a.bind (checkedKey v))

abbrev KeyLaw (p : Params) := FinitePE.BP p → PK p → Trap p → PMF (Option (Key p))

def keyWith (ext : PMF (Option (Key p))) (q : Sampler p) : KeyLaw p :=
  fun F K T => proceed ext (anchorsAt q F K T)

def extLaw (p : Params) [NeZero p.q] (a : Extension.Profile) (extra : ℕ) :=
  (Extension.extension a (Extension.encode p) (Extension.slots p) (extra+1)).map
    (Option.map (Extension.inflate p))

theorem all_columns {q v : Sampler p} (T : Trap p) {ε : ℝ≥0∞}
    (h : ∀ a u, CloseTo (q ⟨a,T,u⟩) (v ⟨a,T,u⟩) ε)
    (ext : PMF (Option (Key p))) (F : FinitePE.BP p) (K : PK p) :
    CloseTo (keyWith ext q F K T) (keyWith ext v F K T) (p.W * ε) := by
  refine CloseTo.bind_right ext ?_
  rintro (_|w) _
  · exact (CloseTo.refl _).mono bot_le
  have hc := closeTo_pi (fun i => q (FinitePE.target K T F w i))
    (fun i => v (FinitePE.target K T F w i)) (fun _ => ε) (fun _ => h _ _)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hc
  exact (hc.map gather).map (fun a => a.bind (checkedKey w))

/-- The ideal comparison preserves the actual extension law, column
acceptance test, number of trials and final check on the assembled key. -/
theorem retried_tv {P : Profile p} {D : Tables p} {s e : ℝ}
    (h : Within P D s e) (he : 0 ≤ e) (T : Trap p) (ha : Source.Admitted P T s)
    (hr : Reliable T P D (1/72)) (r : ℕ) (ext : PMF (Option (Key p)))
    (F : FinitePE.BP p) (K : PK p) :
    CloseTo (keyWith ext (retryRows (concrete P D) r) F K T)
      (keyWith ext (retryRows (reference P) r) F K T) (p.W * ENNReal.ofReal (multiplier e)) := by
  refine all_columns T (fun a u => accept_tv he (h ⟨a,T,u⟩ ha) ?_ r) ext F K
  rw [concrete,FiniteSampler.column_law]
  exact hr a u

#print axioms retry_tv
#print axioms retried_tv
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

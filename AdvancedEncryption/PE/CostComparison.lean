import SigabaNeo.Standings
import PE.ExpLUT.Submission
import PE.RingBTVW.Submission

/-! Comparison of the charged public machines at the same primitive parameters. -/
open Filter
namespace AdvancedEncryption.PE
open SigabaNeo BranchingProgram

instance (w : Width) : Fintype (primitive w).PropIndex :=
  (show Fintype PropIndex from
    ⟨{.correctness, .attributeHiding, .expressiveness}, by intro i; cases i <;> decide⟩)

private noncomputable def expEntry : CheckedSubmission (primitive w8) ExpLUT.Family.registry :=
  ⟨_, ExpLUT.Sub.degree_nineteen_spec⟩

private noncomputable def ringEntry : CheckedSubmission (primitive w8) RingBTVW.Family.registry :=
  ⟨_, RingBTVW.Sub.degree_fifty_three_spec⟩

/-- Compare the two certified submissions under the current strengths of their own registries. -/
noncomputable def rankedImplementations (exp : ExpLUT.Family.registry.Strength)
    (ring : RingBTVW.Family.registry.Strength) :=
  Standings.rankedTogether (P := primitive w8)
    [⟨RingBTVW.Family.registry, ⟨ring, [ringEntry]⟩⟩,
     ⟨ExpLUT.Family.registry, ⟨exp, [expEntry]⟩⟩]

theorem initial_ranked_rates :
    (rankedImplementations (Registry.initial fun (_ : Unit) => ExpLUT.Family.assumption)
      (Registry.initial RingBTVW.Family.assumptions)).map (fun e => e.2.submission.N) =
      [↑(Growth.polynomial 19 (by decide)), ↑(Growth.polynomial 53 (by decide))] := by
  have order : ¬ ringEntry.submission.N ≤ expEntry.submission.N := by decide
  have he := ExpLUT.Sub.valid_submission (.polynomial 19 (by decide))
  have hr := RingBTVW.Sub.valid_submission (.polynomial 53 (by decide))
  change expEntry.submission.Valid _ at he
  change ringEntry.submission.Valid _ at hr
  simp [rankedImplementations, Standings.rankedTogether, eligibleSubmissions, he, hr, order]
  exact ⟨rfl, rfl⟩

private theorem compare_degrees {f g : ℕ → ℕ} {d e : ℕ} (hf : PolyCost f d) (hg : ∀ n, n ^ e ≤ g n)
    (h : d < e) (k : ℕ) : ∀ᶠ n in atTop, k * f n < g n := by
  obtain ⟨C, hC⟩ := hf
  filter_upwards [eventually_ge_atTop (k * C * 2^d + 1), eventually_ge_atTop 1] with n hc hn
  calc k * f n ≤ k * (C * (n + 1)^d) := Nat.mul_le_mul_left _ (hC n)
       _ ≤ k * (C * (2*n)^d) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _))
       _ = (k * C * 2^d) * n^d := by rw [mul_pow]; ring
       _ < n * n^d := Nat.mul_lt_mul_of_pos_right (by omega) (Nat.pow_pos (by omega))
       _ = n^(d + 1) := (pow_succ' _ _).symm
       _ ≤ n^e := Nat.pow_le_pow_right hn h
       _ ≤ g n := hg n

/-- Every fixed multiple of ExpLUT's public charge is eventually below RingBTVW's. -/
theorem eventually_expLUT_lt_ringBTVW (k : ℕ) :
    ∀ᶠ n in atTop, k * cost (linearUseParams n) (ExpLUT.Family.implementation n) <
      cost (linearUseParams n) (RingBTVW.Family.publicImplementation n) := by
  obtain ⟨C, h⟩ := ExpLUT.Sub.total_cost_bounds
  obtain ⟨_, g⟩ := RingBTVW.Sub.total_cost_bounds
  exact compare_degrees (d := 19) (e := 53) ⟨C, fun n => (h n).2⟩ (fun n => (g n).1) (by decide) k

/-- In Ring-BTVW both charged invocations of the stream dominate Setup and Enc together. -/
theorem ringBTVW_setup_enc_negligible (k : ℕ) :
    ∀ᶠ n in atTop, let I := RingBTVW.Family.publicImplementation n
      k * ((I.machine .setup).cost + (I.machine .enc).cost) <
        min (I.machine .keyGen).time (I.machine .dec).time := by
  apply compare_degrees
    (RingBTVW.Family.public_setup_degree.add RingBTVW.Family.Encryption.public_enc_degree)
    (e := 52) _ (by decide) k
  intro n
  have h := RingBTVW.Family.Register.stream_sum_lower n
  exact le_min (RingBTVW.Family.key_time_of_stream_lower h)
    (RingBTVW.Family.dec_time_of_stream_lower h)

/-- ExpLUT Setup disappears even when compared solely with the public KeyGen clock. -/
theorem expLUT_setup_negligible (k : ℕ) :
    ∀ᶠ n in atTop, let I := ExpLUT.Family.implementation n
      k * (I.machine .setup).cost < (I.machine .keyGen).time :=
  compare_degrees ExpLUT.Family.public_setup_degree
    (fun n => (Nat.pow_le_pow_left (Nat.le_succ n) 18).trans (ExpLUT.Sub.key_correction_lower n))
    (by decide) k

private theorem sum_of_charges (n : ℕ) (I : Impl sig) :
    cost (familyParams n) I = (I.machine .setup).cost + (I.machine .enc).cost +
        ((I.machine .keyGen).cost + (I.machine .dec).cost) := by
  simp only [cost, familyParams, Machine.cost, Nat.one_mul]
  omega

/-- The ExpLUT public total is within a fixed multiple of KeyGen alone, at every size. -/
theorem expLUT_key_comparison :
    ∃ C : ℕ, ∀ n, let I := ExpLUT.Family.implementation n
      let k := (I.machine .keyGen).cost
      k ≤ cost (familyParams n) I ∧ cost (familyParams n) I ≤ C*k := by
  obtain ⟨C,hC⟩ := (ExpLUT.Family.public_setup_degree.add
    ExpLUT.Family.public_encryption_degree).add ExpLUT.Family.public_decryption_degree
  refine ⟨C+1,fun n => ?_⟩
  let I := ExpLUT.Family.implementation n
  let k := (I.machine .keyGen).cost
  have hk : (n+1)^18 ≤ k := (ExpLUT.Sub.key_correction_lower n).trans (Nat.le_add_right ..)
  have cap := (hC n).trans (Nat.mul_le_mul_left C hk)
  change (I.machine .setup).cost + (I.machine .enc).cost + (I.machine .dec).cost ≤ C*k at cap
  change k ≤ cost (familyParams n) I ∧ cost (familyParams n) I ≤ (C+1)*k
  rw [sum_of_charges,Nat.add_mul,Nat.one_mul]
  dsimp only [k] at *
  omega

private theorem slack_factor (t : Growth) (a b : ℝ) (h : a < b) (C : ℕ) :
    ∀ᶠ n in atTop, (C : ℝ) * t.bound a n ≤ t.bound b n := by
  have grow := ((tendsto_rpow_atTop_of_base_gt_one 2 (by norm_num : (1 : ℝ) < 2)).comp
    (t.scale_top.const_mul_atTop (sub_pos.mpr h))).eventually_ge_atTop (C : ℝ)
  filter_upwards [grow] with n hn
  unfold Growth.bound
  rw [show ((t.c : ℝ)+b)*t.scale n = (b-a)*t.scale n + ((t.c : ℝ)+a)*t.scale n by ring,
    Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
  exact mul_le_mul_of_nonneg_right hn (by positivity)

/-- An ordinary constant factor preserves the tight rate, including its leading coefficient. -/
private theorem tight_factor {f g : ℕ → ℕ} (t : Growth) (A B : ℕ)
    (hf : ∀ᶠ n in atTop, f n ≤ A*g n) (hg : ∀ᶠ n in atTop, g n ≤ B*f n)
    (h : TightCost f t) : TightCost g t := by
  constructor
  · intro ε he
    filter_upwards [h.upper (ε/2) (by linarith), hg, slack_factor t (ε/2) ε (by linarith) B]
      with n hu hgf hs
    calc (g n : ℝ) ≤ B*(f n : ℝ) := by exact_mod_cast hgf
         _ ≤ B*t.bound (ε/2) n := mul_le_mul_of_nonneg_left hu (by positivity)
         _ ≤ _ := hs
  · intro ε he
    filter_upwards [h.lower (ε/2) (by linarith), hf, slack_factor t (-ε) (-(ε/2)) (by linarith) (A+1)]
      with n hl hfg hs
    have ha : (f n : ℝ) ≤ (A+1 : ℝ)*(g n : ℝ) := by
      exact_mod_cast hfg.trans (Nat.mul_le_mul_right _ (Nat.le_succ _))
    push_cast at hs
    exact le_of_mul_le_mul_left (hs.trans (hl.trans ha)) (by positivity : 0 < (A+1 : ℝ))

/-- The degree of a single invocation is determined by the KeyGen cost. -/
theorem expLUT_single_use_iff_tight_key (t : Growth) :
    TightCost (fun n => cost (familyParams n) (ExpLUT.Family.implementation n)) t ↔
      TightCost (fun n => ((ExpLUT.Family.implementation n).machine .keyGen).cost) t := by
  obtain ⟨C,h⟩ := expLUT_key_comparison
  constructor
  · apply tight_factor t C 1 (Eventually.of_forall fun n => (h n).2)
    exact Eventually.of_forall fun n => by simpa using (h n).1
  · apply tight_factor t 1 C _ (Eventually.of_forall fun n => (h n).2)
    exact Eventually.of_forall fun n => by simpa using (h n).1

/-- The relative error of retaining only KeyGen and Dec tends to zero in the public total. -/
theorem ringBTVW_total_remainder (k : ℕ) :
    ∀ᶠ n in atTop, let I := RingBTVW.Family.publicImplementation n
      let r := (I.machine .keyGen).cost + (I.machine .dec).cost
      r ≤ cost (familyParams n) I ∧ k * cost (familyParams n) I ≤ (k + 1) * r := by
  filter_upwards [ringBTVW_setup_enc_negligible k] with n h
  let I := RingBTVW.Family.publicImplementation n
  let a := (I.machine .setup).cost + (I.machine .enc).cost
  let r := (I.machine .keyGen).cost + (I.machine .dec).cost
  change k*a < min (I.machine .keyGen).time (I.machine .dec).time at h
  have hkey : (I.machine .keyGen).time ≤ (I.machine .keyGen).cost := Nat.le_add_right ..
  have hz : k*a ≤ r := h.le.trans ((min_le_left ..).trans (hkey.trans (Nat.le_add_right ..)))
  change r ≤ cost (familyParams n) I ∧ k * cost (familyParams n) I ≤ (k+1)*r
  rw [sum_of_charges]
  change r ≤ a+r ∧ k*(a+r) ≤ (k+1)*r
  rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
  omega

/-- Removing Setup from ExpLUT's public total has vanishing relative error. -/
theorem expLUT_total_remainder (k : ℕ) :
    ∀ᶠ n in atTop, let I := ExpLUT.Family.implementation n
      let r := (I.machine .enc).cost + ((I.machine .keyGen).cost + (I.machine .dec).cost)
      r ≤ cost (familyParams n) I ∧ k * cost (familyParams n) I ≤ (k + 1) * r := by
  filter_upwards [expLUT_setup_negligible k] with n h
  let I := ExpLUT.Family.implementation n
  let a := (I.machine .setup).cost
  let r := (I.machine .enc).cost + ((I.machine .keyGen).cost + (I.machine .dec).cost)
  change k*a < (I.machine .keyGen).time at h
  have hkey : (I.machine .keyGen).time ≤ (I.machine .keyGen).cost := Nat.le_add_right ..
  have hz : k*a ≤ r := (h.le.trans hkey).trans ((Nat.le_add_right ..).trans (Nat.le_add_left ..))
  change r ≤ cost (familyParams n) I ∧ k * cost (familyParams n) I ≤ (k+1)*r
  rw [sum_of_charges, Nat.add_assoc]
  change r ≤ a+r ∧ k*(a+r) ≤ (k+1)*r
  rw [Nat.mul_add, Nat.add_mul, Nat.one_mul]
  omega

end AdvancedEncryption.PE

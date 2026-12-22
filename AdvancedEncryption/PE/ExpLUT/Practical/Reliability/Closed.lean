import PE.ExpLUT.Practical.Reliability.Admission

/-! Full authorized transcript guarantees, including the signed product law,
all cutoff and retry events, and the four compiled machines. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

open Correctness

theorem plus {a b c : ℝ} {x y : ℝ≥0∞} (h : x ≤ y + ENNReal.ofReal b)
    (hy : y ≤ ENNReal.ofReal a) (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : a + b ≤ c) :
    x ≤ ENNReal.ofReal c := by
  refine h.trans ((add_le_add hy le_rfl).trans ?_)
  rw [← ENNReal.ofReal_add ha hb]
  exact ENNReal.ofReal_le_ofReal hc

theorem small_closed (F : FinitePE.BP small) (x : Attr small) (b : Bool)
    (auth : F.result x = 0) :
    failed small_fits F x b smallPE ≤ ENNReal.ofReal (1/62000) ∧
    failed small_fits F x b ColumnRetry.small23 ≤ ENNReal.ofReal (1202/10^14) := by
  obtain ⟨h₀,h₁⟩ := small_total F x b auth
  exact ⟨plus h₀ small_admission (by norm_num) (by norm_num) (by norm_num),
    plus h₁ small_admission (by norm_num) (by norm_num) (by norm_num)⟩

theorem noisy_closed (F : FinitePE.BP smallNoisy) (x : Attr smallNoisy) (b : Bool)
    (auth : F.result x = 0) :
    failed noisy_fits F x b noisyPE ≤ ENNReal.ofReal (1/62000) ∧
    ENNReal.ofReal (5885014697/10^22) ≤ failed noisy_fits F x b ColumnRetry.noisy23 ∧
    failed noisy_fits F x b ColumnRetry.noisy23 ≤ ENNReal.ofReal (126/10^13) := by
  obtain ⟨h₀,h₁,h₂⟩ := noisy_total F x b auth
  exact ⟨plus h₀ noisy_admission (by norm_num) (by norm_num) (by norm_num),h₁,
    plus h₂ noisy_admission (by norm_num) (by norm_num) (by norm_num)⟩

theorem calendar_closed (F : FinitePE.BP calendar) (x : Attr calendar) (b : Bool)
    (auth : F.result x = 0) :
    ENNReal.ofReal (1/2) < failed calendar_fits F x b calendarPE ∧
    failed calendar_fits F x b Extension.calendarFivePE ≤ ENNReal.ofReal (977/1000) ∧
    failed calendar_fits F x b ColumnRetry.calendar23 ≤ ENNReal.ofReal (4391/10^18) ∧
    failed calendar_fits F x b ColumnRetry.calendar64 ≤ ENNReal.ofReal (4391/10^18) := by
  obtain ⟨h₀,h₁,h₂,h₃⟩ := calendar_total F x b auth
  exact ⟨h₀, plus h₁ calendar_admission (by norm_num) (by norm_num) (by norm_num),
    plus h₂ calendar_admission (by norm_num) (by norm_num) (by norm_num),
    plus h₃ calendar_admission (by norm_num) (by norm_num) (by norm_num)⟩

open ConcreteSpectral

theorem calendar_any (F : FinitePE.BP calendar) (x : Attr calendar) (b : Bool)
    (auth : F.result x = 0) {r : ℕ} (hr : 23 ≤ r) :
    failed calendar_fits F x b (ColumnRetry.core calendar_fits calendarProfile
      (generated calendarProfile factors calendarInitialized) r Extension.long) ≤
        ENNReal.ofReal (4391/10^18) :=
  plus (calendar_retried F x b auth r hr) calendar_admission
    (by norm_num) (by norm_num) (by norm_num)

/-- The same circuit family serves all runtime predicates, attributes and
bits. The numerical bound includes Setup, the entire key, encryption and
the actual decoder. Arbitrary physical tape padding is covered by Executes. -/
def Certified (H : Fits p) (C : Core p) (δ : ℝ) :=
  ∃ (u : ℕ) (G : Gates C), cost G.machines ≤ cap H C factors u ∧ Executes H G.machines ∧
    ∀ (F : FinitePE.BP p) (x : Attr p) (b : Bool), F.result x = 0 →
      chance (G.machines.joint (wiring H F x b)) (fun y => y.2.2.2 ≠ [b]) ≤ ENNReal.ofReal δ

theorem certify {H : Fits p} {C : Core p} {δ : ℝ} (ready : Built H C)
    (bound : ∀ (F : FinitePE.BP p) (x : Attr p) (b : Bool), F.result x = 0 →
      failed H F x b C ≤ ENNReal.ofReal δ) : Certified H C δ := by
  obtain ⟨u,G,_,cost,exec⟩ := ready
  refine ⟨u,G,cost,exec,?_⟩
  intro F x b h
  rw [compiled_failure H F x b C G exec]
  exact bound F x b h

theorem certified :
    Certified small_fits ColumnRetry.small23 (1202/10^14) ∧
    Certified noisy_fits ColumnRetry.noisy23 (126/10^13) ∧
    Certified calendar_fits ColumnRetry.calendar23 (4391/10^18) ∧
    Certified calendar_fits ColumnRetry.calendar64 (4391/10^18) :=
  ⟨certify small_machines.2 fun F x b h => (small_closed F x b h).2,
   certify noisy_machines.2 fun F x b h => (noisy_closed F x b h).2.2,
   certify calendar_machines.2.2.1 fun F x b h => (calendar_closed F x b h).2.2.1,
   certify calendar_machines.2.2.2 fun F x b h => (calendar_closed F x b h).2.2.2⟩

#print axioms small_closed
#print axioms noisy_closed
#print axioms calendar_closed
#print axioms calendar_any
#print axioms certified
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

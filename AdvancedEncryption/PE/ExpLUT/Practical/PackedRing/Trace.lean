import PE.ExpLUT.Practical.PackedRing.Trap
import PE.ExpLUT.Practical.PackedRing.LiftRange
import PE.ExpLUT.Practical.Gadget.Paths

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
open PreimageSampling BlockSampler FastWords FinitePE Cslib.Probability
variable {p : Params} {es : List (GPV.Event p)} {D S : Draws p} {v : Compact.R p}
    {T : Tables p}

theorem tape_steps (T : Tables p) (v : Compact.R p) (es : List (GPV.Event p))
    (D : Draws p) (tape : List Bool) :
    (FiniteSampler.steps T v es D).read tape ∈ (gSteps T v es D).support := by
  induction es generalizing D tape with
  | nil => simp [gSteps,FiniteSampler.steps,FiniteSampler.Draw.constant]
  | cons e es ih =>
    rw [gSteps,proceed,PMF.mem_support_bind_iff]
    refine ⟨_,tape_retry (T.gadget v e D) 128 (tape.take FiniteSampler.width),?_⟩
    simp only [FiniteSampler.steps,FiniteSampler.Draw.attempt,FiniteSampler.Draw.thenRead,
      FiniteSampler.sample]
    cases (FiniteSampler.retries (T.gadget v e D) 128).read (tape.take FiniteSampler.width) with
    | none => simp
    | some z => exact ih _ _

theorem step_cons {e : GPV.Event p} (hs : some S ∈ (gSteps T v (e::es) D).support) :
    ∃ z, some z ∈ (draw (T.gadget v e D)).support ∧
      some S ∈ (gSteps T v es (GPV.write e D z)).support := by
  rw [gSteps,proceed,PMF.mem_support_bind_iff] at hs
  obtain ⟨_|z,hz,hs⟩ := hs
  · simp at hs
  · exact ⟨z,hz,hs⟩

theorem fixed {e : GPV.Event p} (he : e ∉ es) (hs : some S ∈ (gSteps T v es D).support) :
    Gadget.read S e = Gadget.read D e := by
  induction es generalizing D with
  | nil => have : S=D := by simpa [gSteps] using hs
           rw [this]
  | cons f es ih =>
    obtain ⟨z,_,hz⟩ := step_cons hs
    simp only [List.mem_cons,not_or] at he
    rw [ih he.2 hz,Gadget.read_write,Function.update_of_ne he.1]

theorem trace_step (ho : es.Pairwise (fun a b => Gadget.order p a < Gadget.order p b))
    (hc : Gadget.Canonical D)
    (hi : ∀ e ∈ es, Gadget.read D e = 0)
    (hs : some S ∈ (gSteps T v es D).support) :
    Gadget.Canonical S ∧ ∀ e ∈ es, ∃ d, Gadget.Canonical d ∧
      some (Gadget.read S e) ∈ (draw (T.gadget v e d)).support ∧
      (∀ u, Gadget.order p e ≤ Gadget.order p u → Gadget.read d u = 0 ∨ u ∉ es) ∧
      (∀ u, Gadget.order p u < Gadget.order p e → Gadget.read S u = Gadget.read d u) := by
  induction es generalizing D with
  | nil =>
    have : S=D := by simpa [gSteps] using hs
    simp [this,hc]
  | cons e es ih =>
    obtain ⟨z,hd,hz⟩ := step_cons hs
    obtain ⟨hlt,ho⟩ := List.pairwise_cons.mp ho
    have hn : e ∉ es := fun h => (hlt _ h).false
    obtain ⟨hS,ha⟩ := ih ho (Gadget.write_canonical e D hc z)
      (fun u hu => by rw [Gadget.read_write,Function.update_of_ne (ne_of_apply_ne (Gadget.order p) (hlt u hu).ne'),
        hi _ (List.mem_cons_of_mem e hu)]) hz
    refine ⟨hS,?_⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl|hf
    · refine ⟨D,hc,?_,fun u _ => or_iff_not_imp_right.mpr (fun h => hi _ (not_not.mp h)),?_⟩
      · rw [fixed hn hz,Gadget.read_write,Function.update_self];exact hd
      · intro u hu
        rw [fixed (fun h => (hu.trans (hlt _ h)).false) hz,Gadget.read_write,Function.update_of_ne (ne_of_apply_ne (Gadget.order p) hu.ne)]
    · obtain ⟨d,hc',h₁,h₂,h₃⟩ := ha _ hf
      refine ⟨d,hc',h₁,fun u hu => ?_,h₃⟩
      exact (h₂ _ hu).imp_right (fun hn h => hn ((List.mem_cons.mp h).resolve_left
        (fun he => (hlt _ hf).not_ge (he ▸ hu))))

def actual := generated calendarProfile factors calendar_geometry.initialized

theorem trace_all {v : Compact.R calendar} {S : Draws calendar}
    (hs : some S ∈ (gSteps actual v (GPV.schedule calendar) ⟨0,0⟩).support) :
    Gadget.Canonical S ∧ ∀ e, ∃ d, Gadget.Canonical d ∧
      Drew calendar_geometry v e d (Gadget.read S e) ∧
      (∀ u, Gadget.order calendar e ≤ Gadget.order calendar u → Gadget.read d u = 0) ∧
      (∀ u, Gadget.order calendar u < Gadget.order calendar e → Gadget.read S u = Gadget.read d u) := by
  obtain ⟨hc,ht⟩ := trace_step (Gadget.ordered _) (by intros i j k _;rfl)
    (by intro e _;simp [Gadget.read]) hs
  refine ⟨hc,fun e => ?_⟩
  obtain ⟨d,h₁,h₂,h₃,h₄⟩ := ht e (Gadget.in_schedule _)
  exact ⟨d,h₁,h₂,fun u hu => (h₃ _ hu).resolve_right (not_not.mpr (Gadget.in_schedule _)),h₄⟩

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing

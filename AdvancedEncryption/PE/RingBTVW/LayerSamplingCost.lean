import PE.RingBTVW.LayerSetupCost

namespace AdvancedEncryption.RingBTVW.LayerProgram

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg Family RingBTVW.Prog

/-- A family of sampler bounds with polynomial threshold, output and scratch growth,
and a clock polynomial on polynomial input and workspace sizes. -/
structure PolynomialSampler (B : ℕ → Bnd) : Prop where
  threshold : ∃ d, PolyCost (fun n => (B n).S₀) d
  output : ∃ d, PolyCost (fun n => (B n).a) d
  scratch : ∃ d, PolyCost (fun n => (B n).s) d
  clock {x cap : ℕ → ℕ} {a b : ℕ} : PolyCost x a → PolyCost cap b →
    ∃ d, PolyCost (fun n => (B n).T (x n) (cap n)) d

namespace PolynomialSampler

theorem seq {B C} (p : PolynomialSampler B) (q : PolynomialSampler C) :
    PolynomialSampler (fun n => (B n).seq (C n)) := by
  obtain ⟨_,hs⟩ := p.threshold
  obtain ⟨_,ht⟩ := q.threshold
  obtain ⟨_,ha⟩ := p.output
  obtain ⟨_,hb⟩ := q.output
  obtain ⟨_,hc⟩ := p.scratch
  obtain ⟨_,hd⟩ := q.scratch
  refine ⟨⟨_,hs.max ht⟩,⟨_,ha.add hb⟩,⟨_,hc.add hd⟩,?_⟩
  intro x cap a b hx hm
  obtain ⟨_,h⟩ := p.clock hx hm
  obtain ⟨_,k⟩ := q.clock (hx.add ha) (hm.add hc)
  exact ⟨_,h.add k⟩

theorem count {B f e} (p : PolynomialSampler B) (hf : PolyCost f e) :
    PolynomialSampler (fun n => (B n).count (f n)) := by
  obtain ⟨_,hs⟩ := p.threshold
  obtain ⟨_,ha⟩ := p.output
  obtain ⟨_,hc⟩ := p.scratch
  refine ⟨⟨_,hs.max hf⟩,⟨_,hf.mul ha⟩,⟨_,hf.mul hc⟩,?_⟩
  intro x cap a b hx hm
  have v := hx.add (hf.mul ha)
  have w := hm.add (hf.mul hc)
  obtain ⟨_,body⟩ := p.clock v w
  let k := PolyCost.const
  let scan := ((k 2).mul (v.add w)).add (k 3)
  let start := (((k 2).mul hf).add (k 1)).mul (((k 4).mul (hx.add hm)).add (k 12))
  let prepare := ((k 2).mul (hx.add hm)).add (k 3)
  let rounds := (hf.mul ((scan.add body).add (k 1))).add (k 2)
  exact ⟨_,((start.add prepare).add rounds).add scan⟩


theorem coins : PolynomialSampler (fun _ => bCoin) :=
  ⟨⟨_,PolyCost.const 1⟩,⟨_,PolyCost.const 1⟩,⟨_,PolyCost.const 0⟩,
    fun hx hm => ⟨_,((PolyCost.const 6).mul (hx.add hm)).add (PolyCost.const 16)⟩⟩

theorem zeros : PolynomialSampler (fun _ => Bnd.prim 1 0) :=
  ⟨⟨_,PolyCost.const 0⟩,⟨_,PolyCost.const 1⟩,⟨_,PolyCost.const 0⟩,
    fun hx hm => ⟨_,((PolyCost.const 2).mul ((hx.add hm).add (PolyCost.const 1))).add (PolyCost.const 3)⟩⟩

theorem noise (S : ℕ) : PolynomialSampler (fun t =>
    (sampler (parameterIndex S (t+1)) (predicateBound S (t+1))).B) := by
  have w := (width_upper S).succIndex
  refine ⟨⟨_,w.mono fun _ => sampler_threshold ..⟩,?_,?_,?_⟩
  · exact ⟨_,w.mono fun _ => (sampler_width ..).le⟩
  · exact ⟨_,(PolyCost.const 64).mono fun _ => (sampler_scratch ..).le⟩
  · intro x cap a b hx hm
    have h := (PolyCost.const 1000000).mul (w.add (PolyCost.const 1))
    exact ⟨_,(h.mul ((hx.add hm).add h)).mono fun t => sampler_linear _ _ (x t) (cap t)⟩

/-- Actual tape clocks and exit widths on any polynomial initial store. -/
theorem physical {B : ℕ → Bnd} {p : ℕ → XProg 7} (poly : PolynomialSampler B)
    (cert : ∀ t, ATBb (p t) (B t)) {l : ℕ → Fin 7 → ℕ} {e : ℕ}
    (input : PolyCost (fun t => supB (l t)) e) :
    (∃ d, PolyCost (fun t => (p t).timeBoundT (l t)) d) ∧
    ∃ d, PolyCost (fun t => supB ((p t).lenBoundT (l t))) d := by
  obtain ⟨_,threshold⟩ := poly.threshold
  let M t := max (supB (l t)) (B t).S₀
  have hm := input.max threshold
  obtain ⟨_,clock⟩ := poly.clock hm hm
  obtain ⟨_,out⟩ := poly.output
  obtain ⟨_,scratch⟩ := poly.scratch
  have fits (t) : l t ≤ shp (0 : Fin 7) (M t) (M t) := fun i => by
    simp only [shp,ite_self]; exact (le_supB _ _).trans (Nat.le_max_left ..)
  have shape t := cert t (M t) (M t) (Nat.le_max_right ..)
  refine ⟨⟨_,clock.mono fun t => ((p t).timeBoundT_mono (fits t)).trans (shape t).1⟩,?_⟩
  refine ⟨_,((hm.add out).max (hm.add scratch)).mono fun t => Finset.sup_le fun i _ => ?_⟩
  have h := ((p t).lenBoundT_mono (fits t) i).trans ((shape t).2 i)
  exact h.trans (by unfold shp; split <;> first | exact Nat.le_max_left .. | exact Nat.le_max_right ..)

/-- A sampler running in a sub-bank retains polynomial time and space on the full
physical bank, including values held on tapes outside its frame. -/
theorem framed {k e : ℕ} (ports : Fin 7 ↪ Fin k) {B : ℕ → Bnd} {p : ℕ → XProg 7}
    (poly : PolynomialSampler B) (cert : ∀ t, ATBb (p t) (B t))
    {l : ℕ → Fin k → ℕ} (input : PolyCost (fun t => supB (l t)) e) :
    (∃ d, PolyCost (fun t => (frame ports (p t)).timeBoundT (l t)) d) ∧
    ∃ d, PolyCost (fun t => supB ((frame ports (p t)).lenBoundT (l t))) d := by
  let inside t i := l t (ports i)
  have h : PolyCost (fun t => supB (inside t)) e :=
    input.mono fun t => Finset.sup_le fun i _ => le_supB (l t) (ports i)
  obtain ⟨time,_,space⟩ := poly.physical cert h
  refine ⟨time,⟨_,(input.max space).mono fun t => Finset.sup_le fun i _ => ?_⟩⟩
  rcases embedF_cases ports (l t) ((p t).lenBoundT (inside t)) i with ⟨_,outside⟩ | ⟨j,_,inner⟩
  · change embedF _ _ _ _ ≤ _; rw [outside]; exact (le_supB _ _).trans (Nat.le_max_left ..)
  · change embedF _ _ _ _ ≤ _; rw [inner]; exact (le_supB _ _).trans (Nat.le_max_right ..)

end PolynomialSampler
end AdvancedEncryption.RingBTVW.LayerProgram

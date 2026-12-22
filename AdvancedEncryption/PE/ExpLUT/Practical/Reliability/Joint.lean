import PE.ExpLUT.Practical.Reliability.TrapTape
import PE.ExpLUT.Practical.Reliability.Budgets
import PE.ExpLUT.Practical.Correctness.Family

/-! Exact shared-master failure law and composable bounds for full authorized
machine transcripts. A given key schedule may depend on both K and T. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

open Correctness

variable {α β : Type}

def avg (q : PMF α) (f : α → ℝ≥0∞) := ∑' x, q x * f x

theorem avg_const (q : PMF α) (d : ℝ≥0∞) : avg q (fun _ => d) = d := by
  rw [avg, ENNReal.tsum_mul_right, q.tsum_coe, one_mul]

theorem avg_add (q : PMF α) (f g : α → ℝ≥0∞) :
    avg q (fun x => f x + g x) = avg q f + avg q g := by
  simp only [avg, mul_add, tsum_add]

theorem avg_indicator (q : PMF α) (E : Set α) :
    avg q (E.indicator (fun _ => 1)) = q.toOuterMeasure E := by
  rw [avg, PMF.toOuterMeasure_apply]
  refine tsum_congr fun x => ?_
  by_cases h : x ∈ E <;> simp [h]

theorem avg_mono (q : PMF α) {f g : α → ℝ≥0∞} (h : ∀ x, f x ≤ g x) :
    avg q f ≤ avg q g :=
  tsum_le_tsum fun x => mul_le_mul_of_nonneg_left (h x) bot_le

theorem chance_le (q : PMF α) (E : α → Prop) : chance q E ≤ 1 := by
  refine le_trans (le_add_right le_rfl) (AnchorTail.complement q {x | E x}).le

theorem some_chance (q : PMF α) (f : α → Option β) :
    chance q (fun x => f x ≠ none) = 1 - (q.map f) none := by
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  exact chance_not q (fun x => f x = none)

theorem difference {a : ℝ≥0∞} (h : a ≤ 1) : 1 - (1 - a) = a := by
  have hf : 1 - a ≠ (∞:ℝ≥0∞) := ne_of_lt (lt_of_le_of_lt tsub_le_self ENNReal.one_lt_top)
  exact (ENNReal.add_left_inj hf).mp (by
    rw [tsub_add_cancel_of_le tsub_le_self, add_tsub_cancel_of_le h])

def either (a b : ℝ≥0∞) := 1 - (1-a)*(1-b)

theorem either_left {a : ℝ≥0∞} (ha : a ≤ 1) (b : ℝ≥0∞) :
    a ≤ either a b :=
  (difference ha).symm.le.trans
    (tsub_le_tsub_left (mul_le_of_le_one_right' tsub_le_self) 1)

theorem either_right (a : ℝ≥0∞) {b : ℝ≥0∞} (hb : b ≤ 1) :
    b ≤ either a b :=
  (difference hb).symm.le.trans
    (tsub_le_tsub_left (mul_le_of_le_one_left' tsub_le_self) 1)

theorem either_le {a b : ℝ≥0∞} (ha : a ≤ 1) (hb : b ≤ 1) :
    either a b ≤ a + b := by
  apply tsub_le_iff_right.mpr
  calc
    1 = a + ((1-a)*b+(1-a)*(1-b)) := by
      rw [← mul_add, add_tsub_cancel_of_le hb, mul_one, add_tsub_cancel_of_le ha]
    _ ≤ _ := by
      rw [← add_assoc]
      exact add_le_add (add_le_add le_rfl (mul_le_of_le_one_left' tsub_le_self)) le_rfl

variable (H : Fits p) (body : KeyBody p factors) (F : FinitePE.BP p)
  (x : Attr p) (b : Bool)

def failed (C : Core p) :=
  chance (C.tmJoint (wiring H F x b)) (fun y => y.2.2.2 ≠ [b])

def keyRisk (K : PK p) (T : Trap p) :=
  ((fair body.bits).map (body.run F K T)) none

def after : Option (PK p × Trap p) → ℝ≥0∞
  | none => 1
  | some (K,T) => either (keyRisk body F K T) (encRisk p)

theorem key_le (K : PK p) (T : Trap p) : keyRisk body F K T ≤ 1 := PMF.coe_le_one _ _
theorem enc_le (p : Params) : encRisk p ≤ 1 := chance_le _ _

theorem remaining (hs : p.sigmaChi = 0 ∨ p.sigmaChi = chi) (A : Option (PK p × Trap p)) :
    chance (fair (body.bits+encBits p)) (fun w =>
      (predict H body F x b A (w.take body.bits) (w.drop body.bits)).2.2.2 ≠ [b]) =
      after body F A := by
  cases A with
  | none =>
    apply (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr
    intro w _
    simp [predict,report]
  | some z =>
    obtain ⟨K,T⟩ := z
    have he (w : Tape) :
        (predict H body F x b (some (K,T)) (w.take body.bits) (w.drop body.bits)).2.2.2 ≠ [b] ↔
          ¬ (body.run F K T (w.take body.bits) ≠ none ∧
            enc factors x b K (w.drop body.bits) ≠ none) := by
      cases hk : body.run F K T (w.take body.bits) <;>
        cases hc : enc factors x b K (w.drop body.bits) <;> simp [predict,report,hk,hc]
    rw [chance_eq _ he, chance_not, split_chance _ _ (fun u => body.run F K T u ≠ none)
      (fun v => enc factors x b K v ≠ none), some_chance, some_chance, enc_failure hs]
    rfl

theorem staged (margin : Safe p) (auth : F.result x = 0) :
    (protocol H body).tmJoint (wiring H F x b) = (setupLaw p).bind fun A =>
      (fair (body.bits+encBits p)).map (fun w =>
        predict H body F x b A (w.take body.bits) (w.drop body.bits)) := by
  rw [joint H body F x b margin auth, setupLaw, PMF.bind_map]
  exact split (setupBits p) (body.bits+encBits p)
    (fun u v => predict H body F x b (FinitePE.setup p factors u)
      (v.take body.bits) (v.drop body.bits))

/-- Exact mass of an empty output. The product in 'after' is conditional
on a single shared setup, so no independence between K and T is assumed. -/
theorem failure_eq (hs : p.sigmaChi = 0 ∨ p.sigmaChi = chi)
    (margin : Safe p) (auth : F.result x = 0) :
    failed H F x b (protocol H body) = avg (setupLaw p) (after body F) := by
  rw [failed, staged H body F x b margin auth, chance, PMF.toOuterMeasure_bind_apply]
  refine tsum_congr fun A => ?_
  rw [PMF.toOuterMeasure_map_apply]
  exact congrArg (fun y => setupLaw p A * y) (remaining H body F x b hs A)

variable (hs : p.sigmaChi = 0 ∨ p.sigmaChi = chi) (margin : Safe p) (auth : F.result x = 0)
include hs margin auth

theorem enc_floor : encRisk p ≤ failed H F x b (protocol H body) := by
  rw [failure_eq H body F x b hs margin auth, ← avg_const (setupLaw p) (encRisk p)]
  apply avg_mono
  rintro (_|⟨K,T⟩)
  · exact enc_le p
  exact either_right _ (enc_le p)

theorem key_floor (δ : ℝ≥0∞) (hδ : δ ≤ 1)
    (h : ∀ K T, δ ≤ keyRisk body F K T) :
    δ ≤ failed H F x b (protocol H body) := by
  rw [failure_eq H body F x b hs margin auth, ← avg_const (setupLaw p) δ]
  apply avg_mono
  rintro (_|⟨K,T⟩)
  · exact hδ
  exact (h K T).trans (either_left (key_le body F K T) _)

theorem failure_bound (S : Trap p → Prop) (δ : ℝ≥0∞)
    (h : ∀ K T, S T → keyRisk body F K T ≤ δ) :
    failed H F x b (protocol H body) ≤
      setupLaw p none + TrapLaw.excluded p S + (δ + encRisk p) := by
  let E := {A : Option (PK p × Trap p) | ∃ K T, A = some (K,T) ∧ ¬S T}
  let A : Set (Option (PK p × Trap p)) := {none}
  rw [failure_eq H body F x b hs margin auth]
  refine le_trans (b := avg (setupLaw p) (fun y =>
    (A.indicator (fun _ => 1) y + E.indicator (fun _ => 1) y) + (δ+encRisk p))) ?_ ?_
  · apply avg_mono
    rintro (_|⟨K,T⟩)
    · rw [Set.indicator_of_mem (show none ∈ A from rfl)]
      exact le_add_right (le_add_right le_rfl)
    · by_cases hg : S T
      · exact (either_le (key_le body F K T) (enc_le p)).trans
          (le_add_left (add_le_add (h K T hg) le_rfl))
      · have hh : some (K,T) ∈ E := ⟨K,T,rfl,hg⟩
        rw [Set.indicator_of_mem hh]
        exact le_add_right (le_add_left tsub_le_self)
  · rw [avg_add, avg_add, avg_indicator, avg_indicator, avg_const, PMF.toOuterMeasure_apply_singleton]
    exact le_rfl

#print axioms failure_eq
#print axioms enc_floor
#print axioms key_floor
#print axioms failure_bound
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

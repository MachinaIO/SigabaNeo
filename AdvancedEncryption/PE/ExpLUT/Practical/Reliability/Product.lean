import PE.ExpLUT.Practical.Reliability.Slots

/-! Probabilities of tests on nonoverlapping tape regions. The factorization
is derived from splitting the uniform tape at the actual slot boundaries. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

variable {α β : Type}

def chance (d : PMF α) (ok : α → Prop) := d.toOuterMeasure {x | ok x}

theorem chance_eq {ok ok' : α → Prop} (d : PMF α) (h : ∀ x, ok x ↔ ok' x) :
    chance d ok = chance d ok' := congrArg (chance d) (funext fun x => propext (h x))

theorem chance_map (d : PMF α) (f : α → β) (ok : β → Prop) :
    chance (d.map f) ok = chance d (fun x => ok (f x)) :=
  PMF.toOuterMeasure_map_apply _ _ _

theorem chance_not (d : PMF α) (ok : α → Prop) :
    chance d (fun x => ¬ok x) = 1 - chance d ok := by
  rw [← AnchorTail.complement d {x | ok x}, chance, chance,
    ENNReal.add_sub_cancel_left (d.toOuterMeasure_ne_top _)]
  rfl

theorem chance_of_bad (d : PMF α) (ok : α → Prop) :
    chance d ok = 1 - chance d (fun x => ¬ok x) := by
  rw [← AnchorTail.complement d {x | ok x}, add_comm]
  exact (ENNReal.add_sub_cancel_left (d.toOuterMeasure_ne_top {x | ok x}ᶜ)).symm

theorem chance_both (d : PMF α) (e : PMF β) (A : α → Prop) (B : β → Prop) :
    chance (d.bind fun x => e.map (Prod.mk x)) (fun z => A z.1 ∧ B z.2) =
      chance d A * chance e B := by
  unfold chance
  rw [PMF.toOuterMeasure_bind_apply, PMF.toOuterMeasure_apply d, ← ENNReal.tsum_mul_right]
  refine tsum_congr fun x => ?_
  rw [PMF.toOuterMeasure_map_apply]
  by_cases h : A x
  · rw [Set.indicator_of_mem (show x ∈ {x | A x} from h)]
    congr 2
    ext y
    simp [h]
  · rw [Set.indicator_of_notMem (show x ∉ {x | A x} from h), zero_mul]
    simp [h]

theorem split_chance (m n : ℕ) (A B : Tape → Prop) :
    chance (fair (m+n)) (fun w => A (w.take m) ∧ B (w.drop m)) =
      chance (fair m) A * chance (fair n) B := by
  rw [← chance_both, ← split m n Prod.mk, chance_map]

theorem head_tail (ok : Tape → Prop) (n k : ℕ) (w : Tape) :
    SlotsGood ok 0 (n+1) k w ↔ ok (w.take k) ∧ SlotsGood ok 0 n k (w.drop k) := by
  have e (i : ℕ) : slot (w.drop k) (0+i*k) k = slot w (0+(i+1)*k) k := by
    simp [slot, Nat.succ_mul, Nat.add_comm k]
  constructor
  · intro h
    exact ⟨by simpa [slot] using h 0,fun i => (e i.val).symm ▸ h i.succ⟩
  · rintro ⟨h,g⟩ i
    refine Fin.cases ?_ (fun j => ?_) i
    · simpa [slot] using h
    · rw [Fin.val_succ, ← e j.val]
      exact g j

theorem slots_mass (ok : Tape → Prop) (n k : ℕ) :
    chance (fair (n*k)) (SlotsGood ok 0 n k) =
      (1 - chance (fair k) (fun w => ¬ok w))^n := by
  rw [← chance_of_bad _ ok]
  induction n with
  | zero =>
    rw [pow_zero]
    exact (PMF.toOuterMeasure_apply_eq_one_iff _ _).mpr fun _ _ i => Fin.elim0 i
  | succ n ih =>
    rw [Nat.succ_mul, add_comm (n*k), chance_eq _ (head_tail ok n k), split_chance,
      ih, pow_succ' _ n]

theorem slots_take (ok : Tape → Prop) (n k : ℕ) (w : Tape) :
    SlotsGood ok 0 n k (w.take (n*k)) ↔ SlotsGood ok 0 n k w := by
  have e : w.take (n*k) = slot w 0 (n*k) := by simp [slot]
  rw [e]
  unfold SlotsGood
  apply forall_congr'
  intro i
  rw [subslot _ _ _ _ _ (by rw [zero_add, ← Nat.succ_mul]; exact Nat.mul_le_mul_right _ i.isLt),
    zero_add]

theorem slots_drop (ok : Tape → Prop) (a n k : ℕ) (w : Tape) :
    SlotsGood ok 0 n k (w.drop a) ↔ SlotsGood ok a n k w := by
  simp [SlotsGood, slot, List.drop_drop]

/-- An exact product, with no union loss or assumption of independence. -/
theorem two_regions (A B : Tape → Prop) (m k n l : ℕ) :
    chance (fair (m*k+n*l)) (fun w => SlotsGood A 0 m k w ∧ SlotsGood B (m*k) n l w) =
      (1-chance (fair k) (fun w => ¬A w))^m *
        (1-chance (fair l) (fun w => ¬B w))^n := by
  rw [← slots_mass, ← slots_mass, ← split_chance]
  exact chance_eq _ (fun w => by rw [slots_take, slots_drop])

#print axioms two_regions
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

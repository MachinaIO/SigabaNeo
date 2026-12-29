import PE.ExpLUT.FFTPath

/-! # Forward and reverse traversal of exactly the active tiers -/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Timeline
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid FlatTree
open Sweep (Bounds transfer transfer_run constant constant_run scanTo writes_before writes_frame)
open FlatPass (rows)
open RotatePlanes (Plane)

variable {D : Dims} {κ r R v j d : ℕ} {p : Plan} {e : Env} {s t : Bank D}
  {x y : Mem D} {g : Shape}

open Sweep (channel channel_in Saved)
variable {side inv : Bool} {a : Slot} {i : ℕ}

variable {op : Node} {m n : ℕ}

theorem prefix_cut (hs : Saved side t n (s (channel side)))
    (le : m ≤ n) (hx : Saved side s m x) : Saved side t m x := by
  intro i hi
  exact (hs i (hi.trans_le le)).trans (by simpa using hx i hi)

theorem tier_space (h : Bounds D p e r R v) (hi : i < depth r) :
    4 ≤ (tier r 5 i).e ∧ (tier r 5 i).e + 3 ≤ R ∧
    8 * (tier r 5 i).cells ≤ 2^R ∧ (tier r 5 i).child.cells ≤ FlatTree.width r := by
  have h4 : ¬ (tier r 5 i).e ≤ 3 := mt (stopped r 5 i).mp (by omega)
  have hmax := (Sweep.fixed h.first 5 i).2
  have := h.depth
  refine ⟨by omega,by omega,(Nat.mul_le_mul_left 8 (fits _ _ _ hi.le)).trans h.active,?_⟩
  rw [← tier_step]
  exact fits _ _ _ hi

theorem outward (ending : EndSpec D κ p r R v false op)
    (h : Bounds D p e r R v) (alloc : 2^R ≤ span p) (q : Ready s r R)
    (hx : Saved side s (2^r) x) (hi : i ≤ depth r) :
    ∃ t, Path D κ p e (roundNode false side op) 0 s (length r i) t ∧ Ready t r R ∧
      t (channel (!side)) = s (channel (!side)) ∧
      Saved side t (tier r 5 i).cells (front D r 5 i x) := by
  induction i with
  | zero =>
    rw [zero_length,active,add_zero]
    exact ⟨s,.refl,q,rfl,hx⟩
  | succ k ih =>
    obtain ⟨a,ra,qa,ka,xa⟩ := ih (by omega)
    obtain ⟨h4,hr,hp,hc⟩ := tier_space h hi
    have cap := (ascending h.first hi).trans (finish_le h.first)
    rw [stride h.first] at cap
    obtain ⟨t,rt,qt,kt,xt⟩ := tier_run (m := length r k) (side := side) ending h alloc qa
      h4 hr hp hc cap (fun _ hj => at_round h.first hj) xa
    rw [stride h.first,front_step,tier_step]
    exact ⟨t,ra.append rt,qt,kt.trans ka,xt⟩

theorem inward (ending : EndSpec D κ p r R v true op)
    (h : Bounds D p e r R v) (alloc : 2^R ≤ span p) (q : Ready s r R)
    (hi : i ≤ depth r) (hx : Saved side s (tier r 5 i).cells x) :
    ∃ t, Path D κ p e (roundNode true side op) (limit r-length r i) s (limit r) t ∧
      Ready t r R ∧ Saved side t (2^r) (back D r 5 i x) := by
  induction i generalizing s x with
  | zero =>
    rw [zero_length,Nat.sub_zero]
    rw [active,add_zero] at hx
    exact ⟨s,.refl,q,hx⟩
  | succ k ih =>
    obtain ⟨h4,hr,hp,hc⟩ := tier_space h hi
    have cap := (ascending h.first hi).trans (finish_le h.first)
    have split : limit r-length r (k+1)+rows (tier r 5 k) = limit r-length r k := by
      have hs := stride h.first k
      change _ + count (tier r 5 k).e = _
      omega
    rw [tier_step] at hx
    obtain ⟨a,ra,qa,_,xa⟩ := tier_run (m := limit r-length r (k+1)) (side := side)
      ending h alloc q h4 hr hp hc (by rw [split]; omega) (fun _ hj => reversed h.first hi hj) hx
    rw [split] at ra
    obtain ⟨t,rt,qt,xt⟩ := ih qa (by omega) xa
    rw [back_step]
    exact ⟨t,ra.append rt,qt,xt⟩

theorem sweep_forward (ending : EndSpec D κ p r R v false op)
    (h : Bounds D p e r R v) (alloc : 2^R ≤ span p) (q : Ready s r R)
    (hx : Saved side s (2^r) x) :
    ∃ t, Runs D κ p e (sweep false side op) s t ∧ Ready t r R ∧
      t (channel (!side)) = s (channel (!side)) ∧
      Saved side t (tier r 5 (depth r)).cells (front D r 5 (depth r) x) := by
  obtain ⟨a,ra,qa,ka,xa⟩ := outward ending h alloc q hx le_rfl
  obtain ⟨t,rt,qt,kt,xt⟩ := idle side ending h alloc qa (finish_le h.first) le_rfl
    (fun _ hi _ => at_rest h.first hi)
  have cap := fits r 5 (depth r) le_rfl
  have := h.active
  exact ⟨t,(ra.append rt).run h,qt,kt.trans ka,prefix_cut xt (by omega) xa⟩

theorem sweep_reverse (ending : EndSpec D κ p r R v true op)
    (h : Bounds D p e r R v) (alloc : 2^R ≤ span p) (q : Ready s r R)
    (hx : Saved side s (tier r 5 (depth r)).cells x) :
    ∃ t, Runs D κ p e (sweep true side op) s t ∧ Ready t r R ∧
      Saved side t (2^r) (back D r 5 (depth r) x) := by
  obtain ⟨a,ra,qa,_,xa⟩ := idle (m := 0) (n := limit r - length r (depth r))
    side ending h alloc q (by omega) (by omega) (fun _ _ lt => reverse_rest h.first lt)
  have cap := fits r 5 (depth r) le_rfl
  have := h.active
  obtain ⟨t,rt,qt,xt⟩ := inward ending h alloc qa le_rfl (prefix_cut xa (by omega) hx)
  exact ⟨t,(ra.append rt).run h,qt,xt⟩

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Timeline

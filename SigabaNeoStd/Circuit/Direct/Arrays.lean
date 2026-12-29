import SigabaNeoStd.Circuit.Direct.Mersenne

/-! Coefficient arrays, public indexing and sums of canonical words. -/
namespace SigabaNeo.Circuit.Direct
open Block
set_option autoImplicit false

theorem div_word {i w : Nat} (j : Nat) (hi : i < w) : (j*w+i)/w = j := by
  rw [Nat.mul_comm j w,Nat.mul_add_div (by omega : w > 0),Nat.div_eq_of_lt hi,Nat.add_zero]

theorem mod_word {i w : Nat} (j : Nat) (hi : i < w) : (j*w+i)%w = i := by
  rw [Nat.mul_comm j w,Nat.mul_add_mod,Nat.mod_eq_of_lt hi]

theorem fold_invariant (n w : Nat) (init : Block) (r : Nat → Route) (body : Block)
    (x : Bus) (P : Nat → Bus → Prop) (base : P 0 (init.run x))
    (step : ∀ j < n, ∀ y, P j y → P (j+1) (body.run (append w y (Pin.read x ∘ r j)))) :
    P n ((fold n w init r body).run x) := by
  let f := fun (s : Signals) (j : Nat) => body.evaluate (append w s.read (Pin.read x ∘ r j))
  have inv (t : Nat) (ht : t ≤ n) : P t ((List.range t).foldl f (init.evaluate x)).read := by
    induction t with
    | zero => exact base
    | succ t ih =>
      rw [List.range_succ,List.foldl_append]
      exact step t ht _ (ih (by omega))
  exact inv n le_rfl

namespace Mersenne
variable {n k j p : Nat} {x : Bus} {a b : Z k}

theorem raw_in {xs : List Nat} (hx : ∀ u ∈ xs, u < 2^k) (tail : Bus) (hj : j < n) :
    Raw (portIn n k xs tail) (j*k) (xs.getD j 0 : Z k) := by
  refine ⟨xs.getD j 0,?_,fun _ hi => portIn_at xs tail hj hi,rfl⟩
  by_cases h : j < xs.length
  · simpa [List.getD,h] using hx _ (List.getElem_mem h)
  · simp [List.getD,List.getElem?_eq_none (Nat.le_of_not_lt h)]

theorem canonical_word (h : Raw x p a) : At ((canon k).run (Pin.read x ∘ pins p)) 0 a := by
  apply canon_at
  exact h.map (by intro i hi;rw [pin_read,Nat.zero_add])

theorem canonical_at (h : Raw x (j*k) a) (hj : j < n) :
    At ((batch n k (fun l => pins (l*k)) (canon k)).run x) (j*k) a := by
  intro i hi
  rw [batch_at _ _ _ _ hj _ hi,(canonical_word h).bit i hi]

theorem ringAdd_at (sub : Bool) (hj : j < n) (ha : Raw x (j*k) a)
    (hb : Raw x ((n+j)*k) b) :
    At ((ringAdd n k sub).run x) (j*k) (if sub then a-b else a+b) := by
  let y := Pin.read x ∘ append k (pins (j*k)) (pins ((n+j)*k))
  have h0 : Raw y (0*k) a := ha.map (by
    intro i hi
    simp only [y,Function.comp_apply,Nat.zero_mul,Nat.zero_add,append_left hi,pins,Pin.read])
  have h1 : Raw y (1*k) b := hb.map (by
    intro i hi
    simp only [y,Function.comp_apply,Nat.one_mul,append_right,pins,Pin.read])
  have ca := canonical_at h0 (by decide : 0 < 2)
  have cb := canonical_at h1 (by decide : 1 < 2)
  rw [Nat.zero_mul] at ca
  rw [Nat.one_mul] at cb
  intro i hi
  rw [ringAdd,batch_at _ _ _ _ hj _ hi,seq_run]
  cases sub
  · exact (plus_at ca cb).bit i hi
  · exact (minus_at ca cb).bit i hi

theorem sum_at (n k : Nat) (x : Bus) (r : Nat → Route) (term : Block) (f : Nat → Z k)
    (step : ∀ j < n, ∀ y : Bus, At (term.run (append k y (Pin.read x ∘ r j))) 0 (f j)) :
    At ((fold n k (constant 0) r (binary k (plusQ k) (wire 0) term)).run x) 0
      (∑ j ∈ Finset.range n, f j) := by
  apply fold_invariant n k (constant 0) r _ x
    (fun t y => At y 0 (∑ j ∈ Finset.range t, f j))
  · simp [At,Holds,constant_run]
  intro j hj y h
  rw [Finset.sum_range_succ,binary_run,wire_id]
  apply plus_at
  · exact h.map (by intro i hi;rw [Nat.zero_add,append_left hi,append_left hi])
  · exact (step j hj y).map (by intro i hi;rw [append_right,Nat.zero_add])

end Mersenne
end SigabaNeo.Circuit.Direct

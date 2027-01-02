import SigabaNeoStd.Lattices.GPU.Runtime.GaussianCircuit.Machine

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample.Nand
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

open Sample
local notation "B" => (2^64 : ℕ)
local notation "D" => (B*B)


variable {v : Input} {i k n a f : ℕ} {c : Cursor} {m : Mode} {s t u : State}

theorem ask_fits (h : Valid v) (ok : c.Valid v.words) (l : n < B) (b : k < D) :
    (ask n k c).Fits v := ⟨ok,l,b,h.denom.1⟩

theorem retry_path (h : Valid v) (ok : c.Valid v.words) (pos : 2 ≤ n) (l : n < B)
    (b : k < D) (fuel : v.budget c < f) :
    Path v i m (ask n k c) (afterBelow m n k (v.retry i n c f)) 1 1 := by
  induction f generalizing c with
  | zero => omega
  | succ f ih =>
    have w := length_width pos l
    have u := read_spent v i ok w.1 w.2
    have hs := ask_fits h ok l b
    have e := tick_ask (v:=v) (m:=m) (i:=i) (c:=c) (k:=k) (show 0 < n by omega)
    rw [trial,ite_eq_right (show n ≠ 1 by omega)] at e
    rw [Input.retry]
    split
    · rename_i back
      rw [ite_eq_left back] at e
      have dec := u.strict (Bool.and_eq_true_iff.mp back).1
      have one := Path.once hs e u.le 0
      exact (one.absorb dec).append (ih u.valid (by omega))
    · rename_i last
      rw [ite_eq_right last] at e
      apply Path.once hs e
      rw [afterBelow_cur]
      exact u.le

theorem below_path (h : Valid v) (ok : c.Valid v.words) (pos : 0 < n) (l : n < B)
    (b : k < D) :
    Path v i m (ask n k c) (afterBelow m n k (v.below i n c)) 1 1 := by
  rw [Input.below]
  split
  · rename_i one
    apply Path.once (ask_fits h ok l b)
    · rw [tick_ask pos,trial,ite_eq_left one]
    · rw [afterBelow_cur]; exact le_rfl
  · exact retry_path h ok (by omega) l b (by omega)

theorem unitFrom_path (h : Valid v) (ok : c.Valid v.words) (pos : 2 ≤ n)
    (l : n+v.budget c < B) (b : k < D) (fuel : v.budget c < f)
    (mode : m = .count ∨ m = .tests) :
    Path v i m (ask n k c) (afterUnit m k (v.unitFrom i n c f)) 2 1 := by
  induction f generalizing c n with
  | zero => omega
  | succ f ih =>
    have p := below_path (i:=i) (m:=m) h ok (show 0 < n by omega) (by omega) b
    have r := (below_ok i ok pos (by omega)).1
    have e : ∀ z, afterBelow m n k z =
        if z.value ≠ 0 then afterUnit m k ⟨n%2,z.cur,z.ok⟩
        else if z.ok then ask (n+1) k z.cur else afterUnit m k ⟨0,z.cur,false⟩ := by
      rcases mode with rfl|rfl <;> intro z <;> rfl
    rw [e] at p
    rw [Input.unitFrom]
    split
    · rw [ite_eq_left ‹_›] at p; exact p.promote
    · rw [ite_eq_right ‹_›] at p
      split
      · rename_i yes
        rw [ite_eq_left yes] at p
        have dec := r.strict yes
        exact (p.absorb dec).append (ih r.valid (by omega) (by omega) (by omega))
      · rw [ite_eq_right ‹_›] at p; exact p.promote

theorem unit_path (h : Valid v) (ok : c.Valid v.words) (b : k < D)
    (mode : m = .count ∨ m = .tests) :
    Path v i m (ask 2 k c) (afterUnit m k (v.unit i c)) 2 1 :=
  unitFrom_path h ok le_rfl (by have := h.budget ok;omega) b (by omega) mode

theorem geometric_path (h : Valid v) (i : ℕ) (ok : c.Valid v.words)
    (b : k+v.budget c < B) (fuel : v.budget c < f) :
    Path v i .count (ask 2 k c) (stop (v.geometric i k c f)) 3 1 := by
  induction f generalizing c k with
  | zero => omega
  | succ f ih =>
    have p := unit_path (m:=.count) (i:=i) (k:=k) h ok (by omega) (.inl rfl)
    simp only [afterUnit] at p
    rw [Input.geometric]
    split
    · rw [ite_eq_left ‹_›] at p; exact p.promote
    · rename_i nonzero
      rw [ite_eq_right nonzero] at p
      have z := (unit_ok h i ok).1
      have dec := z.strict (by by_contra! e; exact nonzero (z.failed (by simpa using e)))
      exact (p.absorb dec).append (ih z.valid (by omega) (by omega))

theorem units_path (h : Valid v) (i : ℕ) (ok : c.Valid v.words) (b : k+1 < D) :
    Path v i .tests (ask 2 (k+1) c) (stop (v.units i c (k+1))) 3 1 := by
  induction k generalizing c with
  | zero =>
    have p := unit_path (m:=.tests) (i:=i) (k:=1) h ok b (.inr rfl)
    simp only [afterUnit] at p
    rw [Input.units]
    split
    · rw [ite_eq_left ‹_›] at p; exact p.promote
    · rw [ite_eq_right ‹_›,ite_true] at p
      rw [Input.units]; exact p.promote
  | succ k ih =>
    have p := unit_path (m:=.tests) (i:=i) (k:=k+1+1) h ok b (.inr rfl)
    simp only [afterUnit] at p
    rw [Input.units]
    split
    · rw [ite_eq_left ‹_›] at p; exact p.promote
    · rename_i nonzero
      rw [ite_eq_right nonzero,ite_eq_right (by omega),Nat.add_sub_cancel] at p
      have z := (unit_ok h i ok).1
      have dec := z.strict (by by_contra! e; exact nonzero (z.failed (by simpa using e)))
      exact (p.absorb dec).append (ih z.valid (by omega))

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample.Nand

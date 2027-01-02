import SigabaNeoStd.Lattices.GPU.Runtime.GaussianCircuit.Uniform
import SigabaNeoStd.Lattices.GPU.Runtime.GaussianExp

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample.Nand
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
set_option autoImplicit false
set_option maxRecDepth 18000
set_option maxHeartbeats 2200000

open Sample
local notation "B" => (2^64 : ℕ)
local notation "D" => (B*B)


variable {v : Input} {i k n a f : ℕ} {c : Cursor} {m : Mode} {s t u : State}

theorem next_rem (b : a < v.denom) :
    (if decide (v.denom ≤ 2*a) then 2*a-v.denom else 2*a) < v.denom := by
  simp only [decide_eq_true_eq]
  split <;> omega

theorem fraction_path (ok : c.Valid v.words) (pos : 0 < n) (l : n < B)
    (b : k < D) (lt : a < v.denom) (flag : Bool) (fuel : v.budget c + 1 < f) :
    Path v i .fraction (compareAt n k a c flag)
      (afterFraction n k (v.fraction i a c flag f)) 1 2 := by
  induction f generalizing a c flag with
  | zero => omega
  | succ f ih =>
    have hs : (compareAt n k a c flag).Fits v := ⟨ok,l,b,lt⟩
    have e := tick_compare (v:=v) (m:=.fraction) (i:=i) (a:=a) (k:=k) (c:=c) pos flag
    rw [fractional] at e
    rw [Input.fraction]
    split
    · rw [ite_eq_left ‹_›] at e
      apply Path.more _ (by decide : 1 ≤ 2)
      apply Path.once hs e
      rw [afterFraction_cur]; exact le_rfl
    · rw [ite_eq_right ‹_›] at e
      have z := read_spent v i ok (by decide : 0 < 1) (by decide)
      have y := next_rem lt
      dsimp only at e ⊢
      split
      · rename_i same
        rw [ite_eq_left same] at e
        by_cases alive : (v.read i c 1).ok = true
        · have dec := z.strict alive
          exact ((Path.once hs e z.le 0).absorb dec).append
            (ih z.valid y _ (by omega))
        · have dead := Bool.eq_false_iff.mpr alive
          cases f with
          | zero => omega
          | succ f =>
            rw [dead,Input.fraction,ite_eq_left (by simp)]
            rw [dead] at e
            refine (Path.once hs e z.le 1).append (p:=1) ?_
            apply Path.once ⟨z.valid,l,b,y⟩
            · rw [tick_compare pos,fractional,ite_eq_left (by simp)]
            · rw [afterFraction_cur]; exact le_rfl
      · rw [ite_eq_right ‹_›] at e
        apply Path.more _ (by decide : 1 ≤ 2)
        apply Path.once hs e
        rw [afterFraction_cur]; exact z.le

theorem exp_path (h : Valid v) (ok : c.Valid v.words)
    (pos : 0 < n) (l : n+v.budget c < B) (b : a < v.denom) (fuel : v.budget c < f) :
    Path v i .fraction (ask n a c) (stop (v.expFrom i a n c f)) 4 3 := by
  have bound : a < D := by have := h.denom.2; omega
  induction f generalizing c n with
  | zero => omega
  | succ f ih =>
    have p := below_path (i:=i) (m:=.fraction) h ok pos (by omega) bound
    obtain ⟨cu,noninc,_⟩ := belowLimit i ok pos (by omega : n < B)
    rw [afterBelow] at p
    rw [Input.expFrom]
    split
    · rw [ite_eq_left ‹_›] at p
      exact p.promote.promote.promote.more (by decide)
    · rw [ite_eq_right ‹_›] at p
      let r := v.below i n c
      have t := p.append (fraction_path (i:=i) cu pos (by omega) bound b r.ok
        (by omega : v.budget r.cur+1 < v.budget r.cur+2))
      obtain ⟨cv,le,_,dec⟩ := fraction_ok h i cu a (v.budget r.cur+2) r.ok
      rw [afterFraction] at t
      dsimp only [r] at t cv le dec ⊢
      split
      · rw [ite_eq_left ‹_›] at t
        exact t.promote.promote.promote
      · rename_i nz
        rw [ite_eq_right nz] at t
        split
        · rename_i good
          rw [ite_eq_left good] at t
          have d := (dec nz good).trans_le noninc
          exact (t.absorb d).append (ih cv (by omega) (by omega) (by omega))
        · rw [ite_eq_right ‹_›] at t
          exact t.promote.promote.promote

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample.Nand

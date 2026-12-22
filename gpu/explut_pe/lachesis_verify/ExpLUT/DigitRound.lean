import ExpLUT.DigitMath

/-! The unrolled production branches for one, two and three balanced
digits. State below register 64 is framed for the conditional modulus loads. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
namespace Digit
open Switch (Tower unroll Gives)

def pick (x : Int) (j : Nat) :=
  if j = 0 then balanced x else
  if j = 1 then balanced (quotient x) else balanced (quotient (quotient x))

def Preserves (s t : S) := ∀ i : Nat, i < 64 → t.regs i = s.regs i

private theorem flag {x y : Nat} (hx : x < 4) (hy : y < 4) :
    AluOp.apply (.setp .eq 32 true) [x,y] = if x = y then 1 else 0 := by
  simp [AluOp.apply,Cmp.on,Cmp.test,toInt]
  split_ifs <;> omega

end Digit
open Digit

theorem digit_pick_bound {x : Int} (small : InRange x) (j : Nat) :
    -512 ≤ pick x j ∧ pick x j ≤ 512 := by
  obtain ⟨lo,hi,h⟩ := digit_bounds x small
  obtain ⟨lo',hi',h'⟩ := digit_bounds _ h
  obtain ⟨l,u,_⟩ := digit_bounds _ h'
  unfold pick
  split_ifs <;> omega

theorem digit_round {s : S} {e : E} {x : Int} {j : Nat} {tail tr}
    (jump : e.code.drop 208 = tail) (small : InRange x) (hj : j < 3)
    (a : s.regs 62 = some (ofInt 64 x)) (n : s.regs 47 = some (j+1))
    (cont : ∀ t, Preserves s t → t.regs 64 = some (ofInt 64 (pick x j)) →
        Cert e (fun _ => False) t tail tr) :
    Cert e (fun _ => False) s (rounding ++ tail) tr := by
  simp only [rounding,List.append_assoc,List.cons_append,List.nil_append]
  lowerALU
  rw [Digit.flag (x := j+1) (by omega) (by decide),ite_eq_right (by omega)]
  apply Cert.skip rfl
  lowerALU
  rw [Digit.flag (x := j+1) (by omega) (by decide)]
  refine digit_step small (by decide) (by decide) ?_ ?_
  · exact a
  intro t keep first
  have low : Preserves s t := by
    intro i hi
    rw [keep i (by omega) (by omega)]
    simp [TState.adv,TState.set,show i ≠ 143 by omega,show i ≠ 142 by omega]
  have branch : t.regs 143 = some (if j+1 = 1 then 1 else 0) := keep 143 (by decide) (by decide)
  have prev := (low 62 (by decide)).trans a
  clear keep
  lowerALU
  by_cases z : j = 0
  · subst j
    apply Cert.take
    · exact branch
    rw [jump]
    apply cont
    · intro i hi
      simp [TState.adv,TState.set,show i ≠ 157 by omega,low i hi]
    · exact first
  rw [ite_eq_right (show j+1 ≠ 1 by omega)] at branch
  apply Cert.skip
  · exact branch
  refine digit_next small rfl ?_
  intro v save q
  have low' : Preserves s v := by
    intro i hi
    rw [save i (by omega)]
    simp [TState.adv,TState.set,show i ≠ 157 by omega,low i hi]
  have count := (low' 47 (by decide)).trans n
  clear save
  lowerALU
  rw [Digit.flag (x := j+1) (by omega) (by decide)]
  have sm := (digit_bounds x small).2.2
  refine digit_step sm (by decide) (by decide) ?_ ?_
  · exact q
  intro w keep' second
  have low'' : Preserves s w := by
    intro i hi
    rw [keep' i (by omega) (by omega)]
    simp [TState.adv,TState.set,show i ≠ 162 by omega,low' i hi]
  have branch' : w.regs 162 = some (if j+1 = 2 then 1 else 0) := keep' 162 (by decide) (by decide)
  have prev' : w.regs 161 = some (ofInt 64 (quotient x)) := (keep' 161 (by decide) (by decide)).trans q
  clear keep'
  lowerALU
  by_cases one : j = 1
  · subst j
    apply Cert.take
    · exact branch'
    rw [jump]
    apply cont
    · intro i hi
      simp [TState.adv,TState.set,show i ≠ 176 by omega,low'' i hi]
    · exact second
  rw [ite_eq_right (show j+1 ≠ 2 by omega)] at branch'
  apply Cert.skip
  · exact branch'
  refine digit_next sm rfl ?_
  intro r save' q'
  have sm' := (digit_bounds _ sm).2.2
  apply digit_step sm' (by decide) (by decide) q'
  intro u keep'' last
  apply cont
  · intro i hi
    rw [keep'' i (by omega) (by omega),save' i (by omega)]
    simp [TState.adv,TState.set,show i ≠ 176 by omega,low'' i hi]
  · simpa [pick,z,one] using last

#print axioms digit_pick_bound
#print axioms digit_round
end ExpLUT

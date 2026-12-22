import ExpLUT.DigitEmit
import ExpLUT.DigitEntry

/-! Sixteen iterations of digit extraction and conversion to all low towers.
The guard at PC 69 always jumps to 150, for any instruction at PC 149. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
namespace Digit
open Switch (Tower unroll Gives)

private theorem peek {s : S} {d x y : Nat} (ne : y ≠ d) :
    (s.set d x).regs y = s.regs y := by simp [TState.set,ne]
private theorem nextReg (s : S) (d : Nat) : s.adv.regs d = s.regs d := rfl
private theorem atReg (s : S) (d x : Nat) : (s.set d x).regs d = some x := by simp [TState.set]

private theorem centerEq {x q : Nat} (hx : x < q) (hq : q < 2^31) :
    AluOp.apply (.sub 64) [x,AluOp.apply .selp [q,0,
      AluOp.apply (.setp .gt 64 true) [x,AluOp.apply (.shr 64 false) [q,1]]]] =
      ofInt 64 (centered x q) := by
  simp [AluOp.apply,Nat.shiftRight_eq_div_pow,Cmp.on,Cmp.test,toInt,ofInt,centered]
  split_ifs <;> omega

private theorem one {p : Lane} {e : E} {s : S} {mark i tr}
    (ok : p.Ready) (tgt : Targets p.L mark e.code) (hi : i < 16) (st : p.AtCoeff i s)
    (again : ∀ t, i+1 < 16 → p.AtCoeff (i+1) t → Cert e (fun _ => False) t (coeffTail p.L mark) tr)
    (done : ∀ t, i+1 = 16 → p.Fixed t → Cert e (fun _ => False) t (rest p.L) tr) :
    Cert e (fun _ => False) s (coeffTail p.L mark) (p.coeffAt i ++ tr) := by
  obtain ⟨fixed,digit,q,steps,idx,src⟩ := st
  have small := (digit_sizes ok).2.2.2.2.1
  have bound := ok.src
  unfold B at bound
  simp only [coeffTail,coeff,startX,List.append_assoc,List.cons_append,List.nil_append,Lane.coeffAt]
  lowerALU
  rw [show AluOp.apply (.cvt 64 32 true) [i] = i by
    simp [AluOp.apply,toInt,ofInt]; split_ifs <;> omega]
  lowerALU
  rw [show AluOp.apply (.mulWide 32 true) [i,8] = 8*i by
    change ofInt 64 (toInt 32 i * 8) = _
    unfold ofInt toInt; split <;> omega]
  iterate 2 lowerALU
  apply Cert.load
  · simp [TState.val,TState.adv,TState.set,AluOp.apply,ofInt]
    omega
  iterate 4 lowerALU
  rw [centerEq (ok.canonical i hi) (ok.modulus _ (digit_sizes ok).2.2.2.1).2]
  lowerALU
  rw [show AluOp.apply (.setp .lt 32 true) [p.countAt,0] = 0 by
    simp [AluOp.apply,Cmp.on,Cmp.test,toInt]; split_ifs <;> omega]
  lowerALU
  apply Cert.skip rfl
  lowerALU
  rw [show AluOp.apply (.setp .lt 32 false) [p.countAt,3] = 1 by
    simp [AluOp.apply,Cmp.on,Cmp.test]; omega]
  apply Cert.take rfl
  rw [tgt.rounding]
  refine digit_round tgt.emit (digit_small ok hi) small rfl ?_ ?_
  · exact steps
  intro u keep val
  rw [outputs]
  refine digit_emit ok hi ?_ tgt.emit ?_
  · refine ⟨?_,?_,?_,?_,val⟩
    · exact (keep 8 (by decide)).trans fixed.2.2.2.2.2.1
    · exact (keep 16 (by decide)).trans fixed.2.2.2.2.2.2.2
    · exact keep 54 (by decide)
    · exact keep 59 (by decide)
  intro v saved
  have low (r : Nat) (hr : r < 54) : v.regs r = s.regs r := by
    rw [saved r (by omega),keep r (by omega)]
    simp (disch := omega) only [nextReg,peek]
  have copy : p.Fixed v := by
    unfold Lane.Fixed
    simp only [low 0 (by decide),low 1 (by decide),low 2 (by decide),low 3 (by decide),
      low 7 (by decide),low 8 (by decide),low 9 (by decide),low 16 (by decide)]
    exact fixed
  have h54 : v.regs 54 = some i := (saved 54 (by decide)).trans (keep 54 (by decide))
  have big : 206 ≤ copyReg p.L := by unfold copyReg; split <;> decide
  simp only [back,List.cons_append,List.nil_append]
  lowerALU
  rw [show AluOp.apply (.cvt 32 64 false) [i] = i by
    simp [AluOp.apply]; omega]
  lowerALU
  rw [show AluOp.apply (.add 32) [i,1] = i+1 by change (i+1)%2^32 = _; omega]
  lowerALU
  by_cases more : i+1 < 16
  · apply Cert.take
    · simp [TState.adv,TState.set,AluOp.apply,Cmp.on,Cmp.test]; omega
    rw [tgt.coeff]
    apply again _ more
    refine ⟨?_,?_,?_,?_,?_,?_⟩
    · unfold Lane.Fixed
      simp (disch := omega) only [nextReg,peek]
      exact copy
    all_goals simp (disch := omega) only [nextReg,peek,atReg,low,digit,q,steps,src]
  · apply Cert.skip
    · simp [TState.adv,TState.set,AluOp.apply,Cmp.on,Cmp.test]; omega
    apply done _ (by omega)
    unfold Lane.Fixed
    simp (disch := omega) only [nextReg,peek]
    exact copy

end Digit
open Digit

theorem digit_coefficients {p : Lane} {e : E} {s : S} {mark i k tr}
    (ok : p.Ready) (tgt : Targets p.L mark e.code) (len : i+k+1 = 16) (st : p.AtCoeff i s)
    (cont : ∀ t, p.Fixed t → Cert e (fun _ => False) t (Digit.rest p.L) tr) :
    Cert e (fun _ => False) s (coeffTail p.L mark) (Switch.unroll p.coeffAt i (k+1) ++ tr) := by
  induction k generalizing i s with
  | zero =>
    rw [Switch.unroll,Switch.unroll,List.append_nil]
    exact Digit.one ok tgt (by omega) st (fun _ h => by omega) (fun _ _ h => cont _ h)
  | succ k ih =>
    rw [Switch.unroll,List.append_assoc]
    exact Digit.one ok tgt (by omega) st (fun _ _ h => ih (by omega) h) (fun _ h => by omega)

#print axioms digit_coefficients
end ExpLUT

import ExpLUT.DigitLane

/-! Signed-to-residue conversion. Only a negative digit issues modulus loads,
in increasing tower order. Both paths store exactly one word per tower. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000
namespace Digit
open Switch (Tower unroll Gives)

private theorem sign {z : Int} (range : -512 ≤ z ∧ z ≤ 512) :
    AluOp.apply (.setp .gt 64 true) [ofInt 64 z,18446744073709551615] =
      if z < 0 then 0 else 1 := by
  simp [AluOp.apply,Cmp.on,Cmp.test,ofInt,toInt]
  split_ifs <;> omega

private theorem convert {z : Int} {q : Nat} (range : -512 ≤ z ∧ z ≤ 512)
    (modulus : 512 < q ∧ q < 2^31) :
    add (if z < 0 then q else 0) (ofInt 64 z) % B = (z%(q : Int)).toNat := by
  by_cases neg : z < 0
  · rw [← Int.add_emod_right,Int.emod_eq_of_lt (by omega) (by omega),ite_eq_left neg]
    simp only [add,AluOp.apply,ofInt,B]
    omega
  · rw [Int.emod_eq_of_lt (by omega) (by omega),ite_eq_right neg]
    simp only [add,AluOp.apply,ofInt,B]
    omega

private theorem shiftLow {i : Nat} (hi : i < 16) : add depot (shl i 3) = depot+8*i := by
  change (depot+((i <<< 3)%B))%B = _
  rw [Nat.shiftLeft_eq]
  unfold B depot Switch.depot
  omega

private theorem emitStore {e : E} {s : S} {tail rest} {p : Lane} {i j v : Nat}
    (ok : p.Ready) (hi : i < 16) (hj : j < p.L)
    (addr : s.regs 196 = some (depot+8*i))
    (value : s.regs v = some (add (if p.bal i < 0 then p.q j else 0) (ofInt 64 (p.bal i))))
    (cont : Cert e (fun _ => False) s.adv tail rest) :
    Cert e (fun _ => False) s ((none,.st .weak (.sp .local) 8 (.disp 196 64 (128*j)) [.reg v]) :: tail)
      (.localWord (depot+8*(16*j+i)) (p.val j i)::rest) := by
  have eq : add (if p.bal i < 0 then p.q j else 0) (ofInt 64 (p.bal i)) % B = p.val j i :=
    convert (digit_pick_bound (digit_small ok hi) _) (ok.modulus j hj)
  rw [← eq]
  refine Cert.localWord _ ?_ value cont
  simp [TState.val,addr,ofInt,depot,Switch.depot]
  rcases ok.shape with h|h <;> omega

private theorem loadAddr {e : E} {s : S} {p : Lane} {j : Nat} (ok : p.Ready) (hj : j < p.L)
    (ring : s.regs 16 = some p.ring) :
    s.val e (.disp 16 64 (8*j)) = some (p.ring+8*j) := by
  have h := ok.ring
  unfold B at h
  simp [TState.val,ring,ofInt]
  omega

def EmitReady (p : Lane) (i : Nat) (s : S) :=
  s.regs 8 = some depot ∧ s.regs 16 = some p.ring ∧ s.regs 54 = some i ∧
    s.regs 59 = some 0 ∧ s.regs 64 = some (ofInt 64 (p.bal i))

def Saved (s t : S) := ∀ i : Nat, i < 55 → t.regs i = s.regs i

private theorem peek {s : S} {d x y : Nat} (ne : y ≠ d) :
    (s.set d x).regs y = s.regs y := by simp [TState.set,ne]
private theorem nextReg (s : S) (d : Nat) : s.adv.regs d = s.regs d := rfl

private theorem emit4Neg {p : Lane} {s : S} {e : E} {tail tr i}
    (ok : p.Ready) (shape : p.L = 4) (hi : i < 16) (ready : EmitReady p i s)
    (_jump : e.code.drop 208 = emit4 ++ tail) (sgn : p.bal i < 0)
    (cont : ∀ t, Saved s t → Cert e (fun _ => False) t tail tr) :
    Cert e (fun _ => False) s (emit4 ++ tail) (unroll (p.writeDigit i) 0 4 ++ tr) := by
  obtain ⟨lower,ring,idx,zero,num⟩ := ready
  simp only [emit4,unroll,Lane.writeDigit,sgn,ite_true,List.cons_append,List.nil_append]
  lowerALU
  rw [sign (z := p.bal i) (digit_pick_bound (digit_small ok hi) p.countAt),ite_eq_left sgn]
  apply Cert.skip rfl
  apply Cert.load
  · exact loadAddr (j := 0) ok (by omega) ring
  iterate 2 lowerALU
  rw [show AluOp.apply (.add 64) [depot,AluOp.apply (.shl 64) [i,3]] = depot+8*i from shiftLow hi]
  iterate 2 lowerALU
  refine emitStore (j := 0) ok hi (by omega) rfl ?_ ?_
  · rw [ite_eq_left sgn]
    rfl
  lowerALU
  apply Cert.skip rfl
  apply Cert.load
  · exact loadAddr (j := 1) ok (by omega) ring
  iterate 1 lowerALU
  refine emitStore (j := 1) ok hi (by omega) rfl ?_ ?_
  · rw [ite_eq_left sgn]
    rfl
  apply Cert.skip rfl
  apply Cert.load
  · exact loadAddr (j := 2) ok (by omega) ring
  iterate 2 lowerALU
  refine emitStore (j := 2) ok hi (by omega) rfl ?_ ?_
  · rw [ite_eq_left sgn]
    rfl
  apply Cert.skip rfl
  apply Cert.load
  · exact loadAddr (j := 3) ok (by omega) ring
  iterate 1 lowerALU
  refine emitStore (j := 3) ok hi (by omega) rfl ?_ ?_
  · rw [ite_eq_left sgn]
    rfl
  apply cont
  intro r hr
  simp (disch := omega) only [nextReg,peek]

private theorem emit4Pos {p : Lane} {s : S} {e : E} {tail tr i}
    (ok : p.Ready) (shape : p.L = 4) (hi : i < 16) (ready : EmitReady p i s)
    (jump : e.code.drop 208 = emit4 ++ tail) (sgn : ¬p.bal i < 0)
    (cont : ∀ t, Saved s t → Cert e (fun _ => False) t tail tr) :
    Cert e (fun _ => False) s (emit4 ++ tail) (unroll (p.writeDigit i) 0 4 ++ tr) := by
  obtain ⟨lower,ring,idx,zero,num⟩ := ready
  simp only [emit4,unroll,Lane.writeDigit,sgn,ite_false,List.cons_append,List.nil_append]
  lowerALU
  rw [sign (z := p.bal i) (digit_pick_bound (digit_small ok hi) p.countAt),ite_eq_right sgn]
  apply Cert.take rfl
  rw [show e.code.drop 211 = emit4.drop 3 ++ tail by
    rw [show 211 = 208+3 by decide,← List.drop_drop,jump]; rfl]
  simp only [emit4,List.drop_succ_cons,List.drop_zero,List.cons_append,List.nil_append]
  iterate 2 lowerALU
  rw [show AluOp.apply (.add 64) [depot,AluOp.apply (.shl 64) [i,3]] = depot+8*i from shiftLow hi]
  iterate 2 lowerALU
  refine emitStore (j := 0) ok hi (by omega) rfl ?_ ?_
  · rw [ite_eq_right sgn]
    simp [TState.adv,TState.set,add]
  lowerALU
  apply Cert.take rfl
  rw [show e.code.drop 219 = emit4.drop 11 ++ tail by
    rw [show 219 = 208+11 by decide,← List.drop_drop,jump]; rfl]
  simp only [emit4,List.drop_succ_cons,List.drop_zero,List.cons_append,List.nil_append]
  iterate 1 lowerALU
  refine emitStore (j := 1) ok hi (by omega) rfl ?_ ?_
  · rw [ite_eq_right sgn]
    rfl
  apply Cert.take rfl
  rw [show e.code.drop 223 = emit4.drop 15 ++ tail by
    rw [show 223 = 208+15 by decide,← List.drop_drop,jump]; rfl]
  simp only [emit4,List.drop_succ_cons,List.drop_zero,List.cons_append,List.nil_append]
  iterate 2 lowerALU
  refine emitStore (j := 2) ok hi (by omega) rfl ?_ ?_
  · rw [ite_eq_right sgn]
    rfl
  apply Cert.take rfl
  rw [show e.code.drop 228 = emit4.drop 20 ++ tail by
    rw [show 228 = 208+20 by decide,← List.drop_drop,jump]; rfl]
  simp only [emit4,List.drop_succ_cons,List.drop_zero,List.cons_append,List.nil_append]
  iterate 1 lowerALU
  refine emitStore (j := 3) ok hi (by omega) rfl ?_ ?_
  · rw [ite_eq_right sgn]
    rfl
  apply cont
  intro r hr
  simp (disch := omega) only [nextReg,peek]

private theorem emit7Neg {p : Lane} {s : S} {e : E} {tail tr i}
    (ok : p.Ready) (shape : p.L = 7) (hi : i < 16) (ready : EmitReady p i s)
    (_jump : e.code.drop 208 = emit7 ++ tail) (sgn : p.bal i < 0)
    (cont : ∀ t, Saved s t → Cert e (fun _ => False) t tail tr) :
    Cert e (fun _ => False) s (emit7 ++ tail) (unroll (p.writeDigit i) 0 7 ++ tr) := by
  obtain ⟨lower,ring,idx,zero,num⟩ := ready
  simp only [emit7,unroll,Lane.writeDigit,sgn,ite_true,List.cons_append,List.nil_append]
  lowerALU
  rw [sign (z := p.bal i) (digit_pick_bound (digit_small ok hi) p.countAt),ite_eq_left sgn]
  apply Cert.skip rfl
  apply Cert.load
  · exact loadAddr (j := 0) ok (by omega) ring
  iterate 2 lowerALU
  rw [show AluOp.apply (.add 64) [depot,AluOp.apply (.shl 64) [i,3]] = depot+8*i from shiftLow hi]
  iterate 2 lowerALU
  refine emitStore (j := 0) ok hi (by omega) rfl ?_ ?_
  · rw [ite_eq_left sgn]
    rfl
  lowerALU
  apply Cert.skip rfl
  apply Cert.load
  · exact loadAddr (j := 1) ok (by omega) ring
  iterate 1 lowerALU
  refine emitStore (j := 1) ok hi (by omega) rfl ?_ ?_
  · rw [ite_eq_left sgn]
    rfl
  apply Cert.skip rfl
  apply Cert.load
  · exact loadAddr (j := 2) ok (by omega) ring
  iterate 2 lowerALU
  refine emitStore (j := 2) ok hi (by omega) rfl ?_ ?_
  · rw [ite_eq_left sgn]
    rfl
  lowerALU
  apply Cert.skip rfl
  apply Cert.load
  · exact loadAddr (j := 3) ok (by omega) ring
  iterate 1 lowerALU
  refine emitStore (j := 3) ok hi (by omega) rfl ?_ ?_
  · rw [ite_eq_left sgn]
    rfl
  apply Cert.skip rfl
  apply Cert.load
  · exact loadAddr (j := 4) ok (by omega) ring
  iterate 2 lowerALU
  refine emitStore (j := 4) ok hi (by omega) rfl ?_ ?_
  · rw [ite_eq_left sgn]
    rfl
  lowerALU
  apply Cert.skip rfl
  apply Cert.load
  · exact loadAddr (j := 5) ok (by omega) ring
  iterate 1 lowerALU
  refine emitStore (j := 5) ok hi (by omega) rfl ?_ ?_
  · rw [ite_eq_left sgn]
    rfl
  apply Cert.skip rfl
  apply Cert.load
  · exact loadAddr (j := 6) ok (by omega) ring
  iterate 1 lowerALU
  refine emitStore (j := 6) ok hi (by omega) rfl ?_ ?_
  · rw [ite_eq_left sgn]
    rfl
  apply cont
  intro r hr
  simp (disch := omega) only [nextReg,peek]

private theorem emit7Pos {p : Lane} {s : S} {e : E} {tail tr i}
    (ok : p.Ready) (shape : p.L = 7) (hi : i < 16) (ready : EmitReady p i s)
    (jump : e.code.drop 208 = emit7 ++ tail) (sgn : ¬p.bal i < 0)
    (cont : ∀ t, Saved s t → Cert e (fun _ => False) t tail tr) :
    Cert e (fun _ => False) s (emit7 ++ tail) (unroll (p.writeDigit i) 0 7 ++ tr) := by
  obtain ⟨lower,ring,idx,zero,num⟩ := ready
  simp only [emit7,unroll,Lane.writeDigit,sgn,ite_false,List.cons_append,List.nil_append]
  lowerALU
  rw [sign (z := p.bal i) (digit_pick_bound (digit_small ok hi) p.countAt),ite_eq_right sgn]
  apply Cert.take rfl
  rw [show e.code.drop 211 = emit7.drop 3 ++ tail by
    rw [show 211 = 208+3 by decide,← List.drop_drop,jump]; rfl]
  simp only [emit7,List.drop_succ_cons,List.drop_zero,List.cons_append,List.nil_append]
  iterate 2 lowerALU
  rw [show AluOp.apply (.add 64) [depot,AluOp.apply (.shl 64) [i,3]] = depot+8*i from shiftLow hi]
  iterate 2 lowerALU
  refine emitStore (j := 0) ok hi (by omega) rfl ?_ ?_
  · rw [ite_eq_right sgn]
    simp [TState.adv,TState.set,add]
  lowerALU
  apply Cert.take rfl
  rw [show e.code.drop 219 = emit7.drop 11 ++ tail by
    rw [show 219 = 208+11 by decide,← List.drop_drop,jump]; rfl]
  simp only [emit7,List.drop_succ_cons,List.drop_zero,List.cons_append,List.nil_append]
  iterate 1 lowerALU
  refine emitStore (j := 1) ok hi (by omega) rfl ?_ ?_
  · rw [ite_eq_right sgn]
    rfl
  apply Cert.take rfl
  rw [show e.code.drop 223 = emit7.drop 15 ++ tail by
    rw [show 223 = 208+15 by decide,← List.drop_drop,jump]; rfl]
  simp only [emit7,List.drop_succ_cons,List.drop_zero,List.cons_append,List.nil_append]
  iterate 2 lowerALU
  refine emitStore (j := 2) ok hi (by omega) rfl ?_ ?_
  · rw [ite_eq_right sgn]
    rfl
  lowerALU
  apply Cert.take rfl
  rw [show e.code.drop 229 = emit7.drop 21 ++ tail by
    rw [show 229 = 208+21 by decide,← List.drop_drop,jump]; rfl]
  simp only [emit7,List.drop_succ_cons,List.drop_zero,List.cons_append,List.nil_append]
  iterate 1 lowerALU
  refine emitStore (j := 3) ok hi (by omega) rfl ?_ ?_
  · rw [ite_eq_right sgn]
    rfl
  apply Cert.take rfl
  rw [show e.code.drop 233 = emit7.drop 25 ++ tail by
    rw [show 233 = 208+25 by decide,← List.drop_drop,jump]; rfl]
  simp only [emit7,List.drop_succ_cons,List.drop_zero,List.cons_append,List.nil_append]
  iterate 2 lowerALU
  refine emitStore (j := 4) ok hi (by omega) rfl ?_ ?_
  · rw [ite_eq_right sgn]
    rfl
  lowerALU
  apply Cert.take rfl
  rw [show e.code.drop 239 = emit7.drop 31 ++ tail by
    rw [show 239 = 208+31 by decide,← List.drop_drop,jump]; rfl]
  simp only [emit7,List.drop_succ_cons,List.drop_zero,List.cons_append,List.nil_append]
  iterate 1 lowerALU
  refine emitStore (j := 5) ok hi (by omega) rfl ?_ ?_
  · rw [ite_eq_right sgn]
    rfl
  apply Cert.take rfl
  rw [show e.code.drop 243 = emit7.drop 35 ++ tail by
    rw [show 243 = 208+35 by decide,← List.drop_drop,jump]; rfl]
  simp only [emit7,List.drop_succ_cons,List.drop_zero,List.cons_append,List.nil_append]
  iterate 1 lowerALU
  refine emitStore (j := 6) ok hi (by omega) rfl ?_ ?_
  · rw [ite_eq_right sgn]
    rfl
  apply cont
  intro r hr
  simp (disch := omega) only [nextReg,peek]

end Digit
open Digit

theorem digit_emit {p : Lane} {s : S} {e : E} {tail tr i}
    (ok : p.Ready) (hi : i < 16) (ready : EmitReady p i s)
    (jump : e.code.drop 208 = Digit.emit p.L ++ tail)
    (cont : ∀ t, Saved s t → Cert e (fun _ => False) t tail tr) :
    Cert e (fun _ => False) s (Digit.emit p.L ++ tail) (Switch.unroll (p.writeDigit i) 0 p.L ++ tr) := by
  rcases ok.shape with shape|shape <;> rw [shape] at jump ⊢
  · by_cases sgn : p.bal i < 0
    · exact emit4Neg ok shape hi ready jump sgn cont
    · exact emit4Pos ok shape hi ready jump sgn cont
  · by_cases sgn : p.bal i < 0
    · exact emit7Neg ok shape hi ready jump sgn cont
    · exact emit7Pos ok shape hi ready jump sgn cont

#print axioms digit_emit
end ExpLUT

import ExpLUT.HelperEntry

/-! The initial private array clear, both backward branches, and the main loop setup. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 550000
namespace Helper
open Switch (Tower unroll Gives)

private theorem peek {s : S} {d x y : Nat} (ne : y ≠ d) :
    (s.set d x).regs y = s.regs y := by simp [TState.set,ne]
private theorem nextReg (s : S) (d : Nat) : s.adv.regs d = s.regs d := rfl
private theorem atReg (s : S) (d x : Nat) : (s.set d x).regs d = some x := by simp [TState.set]


private theorem preserve {s t : S} {p : Lane} (h : p.Begins s)
    (same : ∀ i : Nat, i < 30 → t.regs i = s.regs i) : p.Begins t := by
  by_cases sm : p.L = 4 <;>
    simp [Lane.Begins,Lane.Pre,Lane.Start,ringReg,sm] at h ⊢ <;>
    simp (disch := decide) only [same] <;> exact h

private theorem clearStep {p : Lane} {s : S} {e : E} {rest cut} {i n : Nat}
    (ok : p.Ready) (tgt : Targets p.L e.code) (left : i + n + 1 = words p.L)
    (state : p.Clearing i s)
    (cont : ∀ t, p.Begins t → Cert e cut t (beginLoop p.L ++ outer p.L) rest) :
    Cert e cut s (clearTail p.L) (unroll p.zero i (n+1) ++ rest) := by
  have code : clear p.L =
      [(none,.st .weak (.sp .local) 4 (.disp 30 64 0) [.reg (zreg p.L),.reg (zreg p.L)]),
       (none,.alu (.add 64) 30 [.reg 30,.imm 8]),
       (none,.alu (.add 32) (creg p.L) [.reg (creg p.L),.imm 1]),
       (none,.alu (.setp .lt 32 false) (creg p.L+1) [.reg (creg p.L),.imm (words p.L)]),
       (some (creg p.L+1,true),.bra (clearPC p.L))] := by
    rcases ok.shape with h|h <;> rw [h] <;> rfl
  have sizes : 30 < creg p.L ∧ zreg p.L ≠ 30 ∧ zreg p.L < creg p.L ∧
      words p.L ≤ 224 ∧ depot+bytes p.L < 800000 := by
    rcases ok.shape with h|h <;> rw [h] <;> decide
  induction n generalizing i s
  all_goals
    obtain ⟨basic,zero,addr,index⟩ := state
    rw [unroll]
    simp only [clearTail,code,Lane.zero,List.cons_append,List.nil_append]
    clear code
    apply Cert.localPair 0 0
    · simp [TState.val,addr,ofInt]; omega
    · exact zero
    · exact zero
    lowerALU
    rw [show AluOp.apply (.add 64) [depot+bytes p.L+8*i,8] = depot+bytes p.L+8*(i+1) by
      change (depot+bytes p.L+8*i+8)%2^64 = _; omega]
    lowerALU
    rw [show AluOp.apply (.add 32) [i,1] = i+1 by change (i+1)%2^32 = _; omega]
    lowerALU
  case zero =>
      apply Cert.skip
      · simp only [nextReg,atReg]
        simp [AluOp.apply,Cmp.on,Cmp.test]
      · simp only [unroll,List.nil_append]
        apply cont
        apply preserve basic
        intro r hr; simp (disch := omega) only [nextReg,peek]
  case succ n ih =>
      apply Cert.take
      · simp only [nextReg,atReg]
        simp [AluOp.apply,Cmp.on,Cmp.test]; omega
      · rw [tgt.clear]
        refine ih (i := i+1) (by omega) ?_
        refine ⟨preserve basic ?_,?_,?_,?_⟩
        · intro r hr; simp (disch := omega) only [nextReg,peek]
        · simp (disch := omega) only [nextReg,peek,zero]
        · simp (disch := omega) only [nextReg,peek,atReg]
        · simp (disch := omega) only [nextReg,peek,atReg]

private theorem firstK {p : Lane} {s : S} {e : E} {tr cut tail}
    (ok : p.Ready) (pre : p.Begins s)
    (cont : ∀ t, p.Indexed 0 t → Cert e cut t tail tr) :
    Cert e cut s (beginLoop p.L ++ tail) tr := by
  obtain ⟨⟨⟨a,b,c,d,flag,g⟩,ring,localBase,idx⟩,which,mat,src⟩ := pre
  obtain ⟨small,col,_⟩ := helper_sizes ok (k := 0) (by rcases ok.shape with h|h <;> omega)
  have low : AluOp.apply (.sub 32) [p.i,p.col] = p.off := by
    have le : p.col ≤ p.i := Nat.mod_le _ _
    simp [AluOp.apply,ofInt,Lane.off]; omega
  have lt : p.col < 42 := by rcases ok.shape with h|h <;> omega
  have wide : AluOp.apply (.cvt 64 32 true) [p.col] = p.col := by
    change ofInt 64 (toInt 32 p.col) = _
    unfold ofInt toInt; split <;> omega
  rcases ok.shape with h|h
  · rw [h]
    simp [h,ringReg] at idx which mat src ring flag
    simp [beginLoop,beginLoop4]
    lowerALU
    rw [low]
    lowerALU
    rw [wide]
    iterate 2 lowerALU
    apply cont
    simp [Lane.Indexed,Lane.Frame,h,kReg,ringReg] at g ⊢
    exact ⟨⟨a,b,c,d,flag,ring,mat,src,rfl,rfl,g⟩,rfl,rfl⟩
  · rw [h]
    simp [h,ringReg] at idx which mat src ring flag
    simp [beginLoop,beginLoop7]
    lowerALU
    rw [low]
    lowerALU
    rw [wide]
    iterate 2 lowerALU
    apply cont
    simp [Lane.Indexed,Lane.Frame,h,kReg,ringReg] at localBase ⊢
    exact ⟨⟨a,b,c,d,flag,ring,mat,src,rfl,rfl,localBase⟩,rfl,rfl⟩

end Helper
open Helper
open Switch (unroll)

theorem helper_prepare {p : Lane} {s : S} {e : E}
    (ok : p.Ready) (tgt : Targets p.L e.code) (start : p.Start s)
    (cont : ∀ t, p.Frame t → p.Loaded (6*p.L) t → Cert e (fun _ => False) t (finish p.L) p.final) :
    Cert e (fun _ => False) s (e.code.drop (entry p.L)) p.trace := by
  have hi := ok.active
  have hn := ok.size
  have bound : p.L ≤ 7 := by rcases ok.shape with h|h <;> omega
  rw [tgt.start]
  simp only [Lane.trace,List.append_assoc]
  refine Helper.checkGuard (p := p) (by omega) (by omega) tgt ok.shape start ?_ (fun h => by omega)
  intro t _ pre mat src
  refine Helper.prepare ok pre mat src ?_
  intro u setup
  have len : Helper.words p.L-1+1 = Helper.words p.L := by rcases ok.shape with h|h <;> rw [h] <;> decide
  rw [show unroll p.zero 0 (Helper.words p.L) = unroll p.zero 0 (Helper.words p.L-1+1) by rw [len]]
  refine Helper.clearStep (n := Helper.words p.L-1) ok tgt (by omega) setup ?_
  intro v state
  refine Helper.firstK ok state ?_
  intro w indexed
  have len' : 6*p.L-1+1 = 6*p.L := by rcases ok.shape with h|h <;> omega
  rw [show unroll p.iter 0 (6*p.L) = unroll p.iter 0 (6*p.L-1+1) by rw [len']]
  exact helper_loop (n := 6*p.L-1) ok tgt (by omega) indexed cont

theorem helper_inactive {p : Lane} {s : S} {e : E} (hi : p.i < 2^31)
    (inactive : p.count ≤ p.i) (shape : p.L = 4 ∨ p.L = 7) (tgt : Targets p.L e.code)
    (start : p.Start s) : Cert e (fun _ => False) s (e.code.drop (entry p.L)) p.args := by
  rw [tgt.start,← List.append_nil p.args]
  exact Helper.checkGuard (p := p) hi (by omega) tgt shape start (fun _ h => by omega) (fun _ => rfl)

#print axioms helper_prepare
#print axioms helper_inactive
end ExpLUT

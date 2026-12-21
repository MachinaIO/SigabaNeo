import ExpLUT.MulLane

/-! Register spill on four limbs and private zero-initialization on both paths. The last loop iteration sets the inverse tower counter to zero. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace MulTail
open ProductNTT
open Switch (Tower unroll Gives)

private theorem peek {s : S} {d x y : Nat} (ne : y ≠ d) :
    (s.set d x).regs y = s.regs y := by simp [TState.set,ne]
private theorem nextReg (s : S) (d : Nat) : s.adv.regs d = s.regs d := rfl
private theorem atReg (s : S) (d x : Nat) : (s.set d x).regs d = some x := by simp [TState.set]


open Switch (depot words)
variable {s : S} {e : E} {cut tr} {p : Lane} {i n : Nat}

private theorem spillAll (ok : p.Ready) (small : p.L=4) (len : i+n=128)
    (data : ∀ z : Nat, z < 64 → s.regs (42+z) = some (p.input z))
    (ptr : s.regs 2876 = some (depot+1024)) (zero : s.regs 2877 = some 0)
    (st : p.Wiping 0 s)
    (endSpill : ∀ t, p.Wiping 0 t → Cert e cut t (wipeTail p.L) tr) :
    Cert e cut s (unroll spill i n ++ wipeTail p.L) (unroll p.spillAt i n ++ tr) := by
  induction n generalizing i s with
  | zero => exact endSpill s st
  | succ n ih =>
    rw [unroll,unroll]
    simp only [spill,Lane.spillAt,List.cons_append,List.nil_append]
    rw [← Nat.mod_eq_of_lt (mul_bound ok i).1]
    apply Cert.localWord (p.input i)
    · simp [TState.val,ptr,ofInt,depot]; omega
    · split
      next h => exact data _ h
      next => rw [Lane.input,ite_eq_right (by omega)]; exact zero
    · exact ih (s := s.adv) (by omega) data ptr zero ⟨mul_base st.1 (fun _ _ => rfl),st.2⟩

local macro "mulALU" r:ident : tactic => `(tactic| (
  apply Cert.alu
  · simp (disch := omega) only [TState.val,List.mapM_cons,List.mapM_nil,nextReg,atReg,peek,($r:ident)]
    rfl
  · rfl
  · rfl))

private theorem initRegs (ok : p.Ready) (st : p.Start s)
    (cont : ∀ t, p.Wiping 0 t → Cert e cut t (wipeTail p.L) tr) :
    Cert e cut s (program p.L) (p.initAt ++ tr) := by
  have dep := st.1.1.dep
  simp only [program,lead,Lane.initAt,List.append_assoc]
  rcases ok.shape with h|h
  · simp only [ite_eq_left h,List.cons_append,List.nil_append]
    have sz : 111 < temp p.L := by rw [h]; decide
    iterate 3 mulALU dep
    refine spillAll ok h (by decide) ?_ ?_ ?_ ?_ cont
    · intro z hz
      simp (disch := omega) only [temp,count,h,ite_true,peek,nextReg]
      exact st.2 h z hz
    · simp (disch := omega) only [nextReg,count,h,ite_true,peek,atReg]; rfl
    · simp only [nextReg,count,h,ite_true,atReg]; rfl
    · refine ⟨mul_base st.1 ?_,?_,?_⟩
      · intro i hi; simp (disch := omega) only [temp,count,h,ite_true,nextReg,peek]
      · simp (disch := omega) only [temp,count,h,ite_true,nextReg,peek,atReg]; rfl
      · simp only [nextReg,atReg]; rfl
  · simp only [ite_eq_right (by omega : ¬p.L=4),List.cons_append,List.nil_append]
    iterate 2 lowerALU
    apply cont
    refine ⟨mul_base st.1 ?_,?_,?_⟩
    · intro i hi; simp (disch := omega) only [temp,count,h,ite_eq_right (by decide : ¬(7:Nat)=4),nextReg,peek]
    · simp (disch := omega) only [temp,count,h,ite_eq_right (by decide : ¬(7:Nat)=4),nextReg,peek,atReg]; rfl
    · simp only [nextReg,atReg]; rfl

private theorem wipeOnce (ok : p.Ready) (tgt : Targets p.L e.code) (hi : i < words p.L)
    (st : p.Wiping i s)
    (more : ∀ t, i+1 < words p.L → p.Wiping (i+1) t → Cert e cut t (wipeTail p.L) tr)
    (done : ∀ t, i+1 = words p.L → p.Base t → t.regs (ctr p.L) = some 0 →
      Cert e cut t (setup p.L ++ invTail p.L) tr) :
    Cert e cut s (wipeTail p.L) (Switch.clearAt i ++ tr) := by
  obtain ⟨base,ptr,cnt⟩ := st
  have sz : 111 < temp p.L ∧ temp p.L < count p.L ∧ count p.L < ctr p.L ∧
      words p.L ≤ 224 := by rcases ok.shape with h|h <;> rw [h] <;> decide
  simp only [wipeTail,wipe,Switch.clearAt,List.cons_append,List.nil_append]
  lowerALU
  apply Cert.localPair 0 0
  · simp (disch := omega) only [TState.val,nextReg,peek,ptr]
    simp [ofInt,depot]; omega
  · simp only [TState.val,nextReg,atReg]; rfl
  · simp only [TState.val,nextReg,atReg]; rfl
  iterate 2 lowerALU
  rw [show AluOp.apply (.add 64) [i,1] = i+1 by change (i+1)%2^64 = _; omega]
  lowerALU
  by_cases again : i+1 < words p.L
  · apply Cert.take
    · simp only [nextReg,atReg]; simp [AluOp.apply,Cmp.on,Cmp.test]; omega
    rw [tgt.wipe]
    apply more _ again
    refine ⟨mul_base base ?_,?_,?_⟩
    · intro z hz; simp (disch := omega) only [nextReg,peek]
    · simp (disch := omega) only [nextReg,peek,atReg]
      simp [AluOp.apply,depot]; omega
    · simp (disch := omega) only [nextReg,peek,atReg]
  · apply Cert.skip
    · simp only [nextReg,atReg]; simp [AluOp.apply,Cmp.on,Cmp.test]; omega
    apply done _ (by omega)
    · apply mul_base base
      intro z hz; simp (disch := omega) only [nextReg,peek]
    · simp (disch := omega) only [nextReg,peek,atReg]; rfl

private theorem clearAll (ok : p.Ready) (len : i+n+1=words p.L) (tgt : Targets p.L e.code)
    (st : p.Wiping i s)
    (cont : ∀ t, p.Base t → t.regs (ctr p.L) = some 0 → Cert e cut t (setup p.L ++ invTail p.L) tr) :
    Cert e cut s (wipeTail p.L) (unroll Switch.clearAt i (n+1) ++ tr) := by
  induction n generalizing i s with
  | zero =>
    rw [unroll,unroll,List.append_nil]
    exact wipeOnce ok tgt (by omega) st (fun _ a => by omega) (fun t _ => cont t)
  | succ n ih =>
    rw [unroll,List.append_assoc]
    exact wipeOnce ok tgt (by omega) st (fun _ _ h => ih (by omega) h) (fun _ a => by omega)

private theorem launch (ok : p.Ready) (base : p.Base s) (zero : s.regs (ctr p.L) = some 0)
    (cont : ∀ t, p.Inverting 0 t → Cert e cut t (invTail p.L) tr) :
    Cert e cut s (setup p.L ++ invTail p.L) tr := by
  obtain ⟨fixed,ring,big⟩ := base
  have dep := fixed.dep
  simp only [setup,List.append_assoc]
  rcases ok.shape with h|h
  · have sz : 111 < ctr p.L ∧ ctr p.L < dst p.L ∧ dst p.L < norm p.L ∧
        norm p.L < qreg p.L ∧ root p.L < 111 ∧ dst p.L < src p.L ∧ src p.L < norm p.L := by rw [h]; decide
    simp only [ite_eq_left h,List.cons_append,List.nil_append]
    iterate 2 mulALU dep
    iterate 2 mulALU ring
    apply cont
    refine ⟨mul_frame fixed ?_,?_,?_,?_,?_,?_,?_⟩
    · intro z hz _ _; simp (disch := omega) only [nextReg,peek]
    · simp (disch := omega) only [nextReg,peek,zero]
    · simp (disch := omega) only [nextReg,peek,atReg]
      rw [h]
      rfl
    · simp (disch := omega) only [nextReg,peek,atReg]; rfl
    · simp (disch := omega) only [nextReg,peek,ring]; rfl
    · simp only [nextReg,atReg]; rfl
    · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  · have sz : 111 < ctr p.L ∧ ctr p.L < dst p.L ∧ dst p.L < norm p.L ∧
        norm p.L < qreg p.L ∧ root p.L < 111 ∧ src p.L = 12 := by rw [h]; decide
    simp only [ite_eq_right (by omega : ¬p.L=4),List.cons_append,List.nil_append]
    mulALU dep
    iterate 2 mulALU ring
    apply cont
    refine ⟨mul_frame fixed ?_,?_,?_,?_,?_,?_,?_⟩
    · intro z hz _ _; simp (disch := omega) only [nextReg,peek]
    · simp (disch := omega) only [nextReg,peek,zero]
    · simp (disch := omega) only [nextReg,peek]
      rw [h]
      exact big h
    · simp (disch := omega) only [nextReg,peek,atReg]; rfl
    · simp (disch := omega) only [nextReg,peek,ring]; rfl
    · simp only [nextReg,atReg]; rfl
    · simp (disch := omega) only [nextReg,peek,atReg]; rfl

end MulTail
open MulTail
open Switch (words unroll)

theorem mul_initialize {s : S} {e : E} {p : Lane} {tr cut}
    (ok : p.Ready) (tgt : Targets p.L e.code) (st : p.Start s)
    (cont : ∀ t, p.Inverting 0 t → Cert e cut t (invTail p.L) tr) :
    Cert e cut s (e.code.drop (beginPC p.L)) (p.initAt ++ (unroll Switch.clearAt 0 (words p.L) ++ tr)) := by
  rw [tgt.lead]
  apply MulTail.initRegs ok st
  intro t regs
  have len : words p.L-1+1 = words p.L := by rcases ok.shape with h|h <;> rw [h] <;> decide
  rw [← len]
  refine MulTail.clearAll ok (by omega) tgt regs ?_
  exact fun _ a b => MulTail.launch ok a b cont

#print axioms mul_initialize
end ExpLUT
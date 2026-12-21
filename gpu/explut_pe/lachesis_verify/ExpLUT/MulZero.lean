import ExpLUT.MulWork

/-! Loop invariants for both repeated private clears in the forward stage. The final zero is reused as the tower index. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace MulStage
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)

private theorem peek {s : S} {d x y : Nat} (ne : y ≠ d) :
    (s.set d x).regs y = s.regs y := by simp [TState.set,ne]
private theorem nextReg (s : S) (d : Nat) : s.adv.regs d = s.regs d := rfl
private theorem atReg (s : S) (d x : Nat) : (s.set d x).regs d = some x := by simp [TState.set]


variable {e : E} {cut tr tail} {s : S} {pc d r i n N : Nat}

private theorem next (pos : 113 < r) (lt : r < d) (size : N ≤ 224)
    (dest : e.code.drop pc = MulStage.clear r d N pc ++ tail) (hi : i<N)
    (base : s.regs 10 = some depot) (cnt : s.regs r = some i)
    (again : ∀ t : S, i+1<N → (∀ z : Nat, z < d → z ≠ r → t.regs z = s.regs z) →
      t.regs r = some (i+1) → Cert e cut t (MulStage.clear r d N pc ++ tail) tr)
    (done : ∀ t : S, i+1=N → (∀ z : Nat, z < d → z ≠ r → t.regs z = s.regs z) →
      t.regs (d+2) = some 0 → Cert e cut t tail tr) :
    Cert e cut s (MulStage.clear r d N pc ++ tail) (Switch.clearAt i ++ tr) := by
  simp only [MulStage.clear,Switch.clearAt,List.cons_append,List.nil_append]
  iterate 3 lowerALU
  apply Cert.localPair 0 0
  · simp (disch := omega) only [nextReg,peek,atReg,TState.val]
    simp [AluOp.apply,Nat.shiftLeft_eq,depot,ofInt]; omega
  · simp only [TState.val,nextReg,atReg]; rfl
  · simp only [TState.val,nextReg,atReg]; rfl
  lowerALU
  rw [show AluOp.apply (.add 64) [i,1] = i+1 by change (i+1)%2^64 = _; omega]
  lowerALU
  by_cases more : i+1<N
  · apply Cert.take
    · simp only [nextReg,atReg]; simp [AluOp.apply,Cmp.on,Cmp.test]; omega
    rw [dest]
    apply again _ more
    · intro z hz ne; simp (disch := omega) only [nextReg,peek]
    · simp (disch := omega) only [nextReg,peek,atReg]
  · apply Cert.skip
    · simp only [nextReg,atReg]; simp [AluOp.apply,Cmp.on,Cmp.test]; omega
    apply done _ (by omega)
    · intro z hz ne; simp (disch := omega) only [nextReg,peek]
    · simp (disch := omega) only [nextReg,peek,atReg]; rfl

end MulStage
open MulStage
open Switch (unroll depot)

theorem stage_clear {e : E} {cut tr tail} {s : S} {pc d r i n N : Nat}
    (pos : 113 < r) (lt : r < d) (size : N ≤ 224)
    (dest : e.code.drop pc = MulStage.clear r d N pc ++ tail) (len : i+n+1=N)
    (base : s.regs 10 = some depot) (cnt : s.regs r = some i)
    (cont : ∀ t : S, (∀ z : Nat, z < d → z ≠ r → t.regs z = s.regs z) →
      t.regs (d+2) = some 0 → Cert e cut t tail tr) :
    Cert e cut s (MulStage.clear r d N pc ++ tail) (unroll Switch.clearAt i (n+1) ++ tr) := by
  induction n generalizing i s with
  | zero =>
    rw [unroll,unroll,List.append_nil]
    exact MulStage.next pos lt size dest (by omega) base cnt (fun _ a => by omega) (fun t _ => cont t)
  | succ n ih =>
    rw [unroll,List.append_assoc]
    refine MulStage.next pos lt size dest (by omega) base cnt ?_ (fun _ a => by omega)
    intro t _ keep index
    refine ih (by omega) ((keep 10 (by omega) (by omega)).trans base) index ?_
    exact fun u low => cont u (fun z hz ne => (low z hz ne).trans (keep z hz ne))

#print axioms stage_clear
end ExpLUT

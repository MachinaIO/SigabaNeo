import ExpLUT.ProjectCode

/-! Two nonzero remainders followed by centered subtraction and a Shoup product. These operations implement a modular nearest division. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Projection
open MulStage (MulUpdate)
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)

private theorem peek {s : S} {d x y : Nat} (ne : y ≠ d) :
    (s.set d x).regs y = s.regs y := by simp [TState.set,ne]
private theorem nextReg (s : S) (d : Nat) : s.adv.regs d = s.regs d := rfl
private theorem atReg (s : S) (d x : Nat) : (s.set d x).regs d = some x := by simp [TState.set]


end Projection
open Projection
open Switch (Gives)

theorem projection_sub {s : S} {d x t r q a X T R Q W P : Nat}
    (bound : 19 < d ∧ x < d ∧ t < d ∧ r < d ∧ q < d)
    (room : P+a+8 < B) (pos : 0 < Q) (small : Q < B)
    (ring : s.regs 19 = some P) (hx : s.regs x = some X)
    (ht : s.regs t = some T) (hr : s.regs r = some R) (hq : s.regs q = some Q) :
    Gives s d (minusCode d x t r q a) [Projection.load (P+a) W,Projection.load (P+a+8) (W*B/Q)]
      (fun u => u.regs d = some W ∧ u.regs (d+1) = some (W*B/Q) ∧
       u.regs (d+3) = some (rem64 T Q) ∧ u.regs (d+8) = some (diff X (rem64 R Q) Q)) := by
  intro e cut tail rest cont
  have nonzero : Q%2^64 ≠ 0 := by rw [Nat.mod_eq_of_lt small]; omega
  unfold B at room
  simp only [minusCode,Projection.read,Projection.load,List.cons_append,List.nil_append]
  apply Cert.load
  · simp [TState.val,ring,ofInt]; omega
  apply Cert.load
  · simp (disch := omega) only [TState.val,nextReg,peek,ring]
    simp [ofInt]; omega
  refine Cert.alu [R,Q] ?_ rfl (by simpa [AluOp.unspec] using nonzero) ?_
  · simp (disch := omega) only [TState.val,List.mapM_cons,List.mapM_nil,nextReg,peek,hr,hq]; rfl
  refine Cert.alu [T,Q] ?_ rfl (by simpa [AluOp.unspec] using nonzero) ?_
  · simp (disch := omega) only [TState.val,List.mapM_cons,List.mapM_nil,nextReg,peek,ht,hq]; rfl
  iterate 5 lowerALU
  refine cont _ rfl ?_ ⟨?_,?_,?_,?_⟩
  · intro z hz; simp (disch := omega) only [nextReg,peek]
  all_goals simp (disch := omega) only [nextReg,peek,atReg]
  all_goals rfl

theorem projection_close {s : S} {b d q c X R T Q W : Nat}
    (bound : d+8 < b ∧ q < d ∧ c < b)
    (hx : X<Q) (hr : R<T) (hd : T<B) (hq : 2*Q<B) (hw : W<Q)
    (a : s.regs d = some W) (v : s.regs (d+1) = some (W*B/Q))
    (y : s.regs (d+3) = some (rem64 T Q))
    (z : s.regs (d+8) = some (diff X (rem64 R Q) Q))
    (modulus : s.regs q = some Q) (flag : s.regs c = some (lt (shr T 1) R)) :
    Gives s b (closing b d q c) [] (fun t => t.regs (b+11) = some (lower X R T Q W)) := by
  intro e cut tail rest cont
  simp only [closing,Switch.mulCode,List.cons_append,List.nil_append]
  iterate 12 lowerALU
  refine cont _ rfl ?_ ?_
  · intro i hi; simp (disch := omega) only [nextReg,peek]
  · simp only [nextReg,atReg]
    rw [← projection_lower hx hr hd hq hw]
    rfl

#print axioms projection_sub
#print axioms projection_close
end ExpLUT

import ExpLUT.MulWork

/-! The full forward loop of peMul. The compiled register base, per-tower pointers and exact branch destination are retained at every iteration. -/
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


variable {s : S} {e : E} {cut tr} {p : MulUpdate} {j n : Nat}

private theorem sizes (ok : p.Good) :
    113 < ctr p.L ∧ ctr p.L < (setup p.L).first-3 ∧ 113 < (setup p.L).first ∧
    (setup p.L).first < predR p.L ∧ (dcCopy p.L).dest < 113 ∧
    fwdBase p.L ≤ 3696 ∧ p.L ≤ 7 := by
  rcases ok.ready.shape with h|h <;> rw [h] <;> decide

private theorem advance (ok : p.Good) (hj : j < p.L) (tg : Targets p.L e.code)
    (st : p.Start s) (counter : s.regs (ctr p.L) = some j)
    (again : ∀ t, j+1 < p.L → p.Start t → t.regs (ctr p.L) = some (j+1) → Cert e cut t (fwdTail p.L) tr)
    (done : ∀ t, j+1 = p.L → p.Start t → Cert e cut t (pointTail p.L) tr) :
    Cert e cut s (fwdNext p.L ++ pointTail p.L) tr := by
  have sz := sizes ok
  simp only [fwdNext,List.cons_append,List.nil_append]
  lowerALU
  rw [show AluOp.apply (.add 32) [j,1] = j+1 by change (j+1)%2^32 = _; omega]
  lowerALU
  by_cases more : j+1 < p.L
  · apply Cert.take
    · simp only [nextReg,atReg]; simp [AluOp.apply,Cmp.on,Cmp.test]; omega
    rw [tg.fwd]
    refine again _ more (stage_frame st ?_) ?_
    · intro z hz; simp (disch := omega) only [nextReg,peek]
    · simp (disch := omega) only [nextReg,peek,atReg]
  · apply Cert.skip
    · simp only [nextReg,atReg]; simp [AluOp.apply,Cmp.on,Cmp.test]; omega
    apply done _ (by omega)
    apply stage_frame st
    intro z hz; simp (disch := omega) only [nextReg,peek]

private theorem one (ok : p.Good) (hj : j < p.L) (tg : Targets p.L e.code)
    (st : p.Start s) (counter : s.regs (ctr p.L) = some j)
    (again : ∀ t, j+1 < p.L → p.Start t → t.regs (ctr p.L) = some (j+1) → Cert e cut t (fwdTail p.L) tr)
    (done : ∀ t, j+1 = p.L → p.Start t → Cert e cut t (pointTail p.L) tr) :
    Cert e cut s (fwdTail p.L) (p.stageF j ++ tr) := by
  have sz := sizes ok
  have dep := st.1.2.1
  have base := st.1.2.2.1
  have ring : s.regs ((setup p.L).reg .ring) = some p.ring := st.1.1.2.1
  have small : (setup p.L).reg .ring < 113 := by rcases ok.ready.shape with h|h <;> rw [h] <;> decide
  simp only [fwdTail,forward,fwdStart,List.append_assoc,List.cons_append,List.nil_append]
  lowerALU
  rw [show AluOp.apply (.mulWide 32 true) [j,128] = 128*j by
    change ofInt 64 (toInt 32 j * 128) = _; unfold ofInt toInt; split <;> omega]
  iterate 2 lowerALU
  refine product_ntt (c := setup p.L) (p := p.params j) ok.ready.shape (stage_line ok hj).left
    (by change j < 7; omega) ok.ready.table ?_ ?_
  · simp only [ProductNTT.Known,ProductNTT.initial,show (setup p.L).back = false by rfl,
      Bool.false_eq_true,ite_false,List.map_cons,List.map_nil,List.forall_mem_cons]
    have eq : (setup p.L).reg .src = (setup p.L).first-3+1 ∧
        (setup p.L).reg .dst = (setup p.L).first-3+2 := by
      rcases ok.ready.shape with h|h <;> rw [h] <;> decide
    refine ⟨?_,?_,?_,?_,by simp⟩
    · rw [eq.1]
      simp (disch := omega) only [nextReg,peek,atReg]
      change some ((depot+fwdBase p.L+128*j)%2^64) = some (depot+fwdBase p.L+128*j)
      congr 1; unfold depot; omega
    · rw [eq.2]
      simp only [nextReg,atReg]
      change some ((depot+128*j)%2^64) = some (depot+128*j)
      congr 1; unfold depot; omega
    · simp (disch := omega) only [nextReg,peek,ring]; rfl
    · change _ = some j
      simp (disch := omega) only [show (setup p.L).reg .j = ctr p.L by rfl,nextReg,peek,counter]
  intro t _ keep _
  refine advance ok hj tg (stage_frame st ?_) ?_ again done
  · intro z hz; rw [keep z (by omega)]; simp (disch := omega) only [nextReg,peek]
  · rw [keep _ (by omega)]; simp (disch := omega) only [nextReg,peek,counter]

end MulStage
open MulStage
open Switch (unroll)

theorem stage_forward {s : S} {e : E} {cut tr} {p : MulUpdate} {j n : Nat}
    (ok : p.Good) (len : j+n+1=p.L) (tg : Targets p.L e.code)
    (st : p.Start s) (counter : s.regs (ctr p.L) = some j)
    (cont : ∀ t, p.Start t → Cert e cut t (pointTail p.L) tr) :
    Cert e cut s (fwdTail p.L) (unroll p.stageF j (n+1) ++ tr) := by
  induction n generalizing j s with
  | zero =>
    rw [unroll,unroll,List.append_nil]
    exact MulStage.one ok (by omega) tg st counter (fun _ a => by omega) (fun t _ => cont t)
  | succ n ih =>
    rw [unroll,List.append_assoc]
    exact MulStage.one ok (by omega) tg st counter (fun _ _ h => ih (by omega) h) (fun _ a => by omega)

#print axioms stage_forward
end ExpLUT

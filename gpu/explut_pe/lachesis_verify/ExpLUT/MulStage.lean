import ExpLUT.MulForward
import ExpLUT.MulFour
import ExpLUT.MulSeven

/-! Compose the forward and multiply-accumulate operations at any reduction index. The final iteration falls through to the verified inverse and global stores. -/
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


variable {p : MulUpdate} {e : E} {s : S} {tr cut}

private theorem forwardStage (ok : p.Good) (tg : Targets p.L e.code)
    (st : p.Start s) (cont : ∀ t, p.Start t → Cert e cut t (pointTail p.L) tr) :
    Cert e cut s (startTail p.L)
      (MulStage.copy p.converted (fwdBase p.L) (words p.L) ++
        (unroll Switch.clearAt 0 (words p.L) ++ (unroll p.stageF 0 p.L ++ tr))) := by
  have sz : 113 < (dcCopy p.L).start ∧ (dcCopy p.L).dest < 113 ∧ 0 < words p.L ∧
      words p.L ≤ 224 ∧ fwdBase p.L ≤ 5488 ∧ (dcCopy p.L).reset ∧
      (dcCopy p.L).start+1 < ctr p.L-2 ∧ 0 < p.L :=
    by rcases ok.ready.shape with h|h <;> rw [h] <;> decide
  refine stage_copy sz.1 sz.2.1 sz.2.2.1 sz.2.2.2.1 sz.2.2.2.2.1 (fun i => (stage_bounds ok i).1)
    st.1.2.1 st.1.2.2.1 ?_
  intro t keep zero
  have state := stage_frame (t := t) st (fun i hi => keep _ (by omega))
  have len : words p.L-1+1 = words p.L := by omega
  rw [← len]
  refine stage_clear (r := (dcCopy p.L).start+1) (d := ctr p.L-2) (pc := zeroPC p.L)
    (N := words p.L) (by omega) (by omega) (by omega) tg.zero (by omega)
    state.1.2.1 (zero sz.2.2.2.2.2.1) ?_
  intro u low index
  rw [Nat.sub_add_cancel (by omega : 2 ≤ ctr p.L)] at index
  have out := stage_forward (tr := tr) (j := 0) (n := p.L-1) ok (by omega) tg
    (stage_frame (t := u) state (fun z hz => low z (by omega) (by omega))) index cont
  rw [Nat.sub_add_cancel (by omega : 1 ≤ p.L)] at out
  exact out

private theorem finishRegs {t : S} (ok : p.Good) (st : p.End s)
    (keep : ∀ i : Nat, i < 111 → i ≠ kreg p.L → t.regs i = s.regs i) : p.next.Start t := by
  obtain ⟨⟨⟨f,r,b⟩,_⟩,_,acc⟩ := st
  refine ⟨⟨?_,?_,?_⟩,?_⟩
  · refine ⟨(keep 0 (by decide) ?_).trans f.width,(keep 1 (by decide) ?_).trans f.block,
      (keep 2 (by decide) ?_).trans f.thread,(keep 3 (by decide) ?_).trans f.dep,
      (keep (MulTail.work p.L) ?_ ?_).trans f.work,(keep (MulTail.rowR p.L) ?_ ?_).trans f.row,
      (keep (MulTail.digitR p.L) ?_ ?_).trans f.digit⟩
    all_goals rcases ok.ready.shape with h|h <;> rw [h] <;> decide
  · change t.regs (MulTail.root p.L) = some p.ring
    rw [keep,r] <;> (rcases ok.ready.shape with h|h <;> rw [h] <;> decide)
  · intro h
    exact (keep 12 (by decide) (by unfold kreg; split <;> decide)).trans (b h)
  · intro h z hz
    change p.L=4 at h
    exact (keep _ (by omega) (by rw [h]; change 42+z ≠ 112; omega)).trans (acc h z hz)

end MulStage
open MulStage

theorem stage_update {p : MulUpdate} {s : S} {e : E} {tr cut}
    (ok : p.Good) (tg : Targets p.L e.code) (st : p.Start s)
    (cont : ∀ t, p.End t → Cert e cut t (after p.L) tr) :
    Cert e cut s (e.code.drop (startPC p.L)) (p.events ++ tr) := by
  rw [tg.begin,MulUpdate.events]
  simp only [List.append_assoc]
  apply MulStage.forwardStage ok tg st
  intro t start
  unfold pointTail MulStage.point MulUpdate.point
  rcases ok.ready.shape with h|h
  · rw [ite_eq_left h,ite_eq_left h]
    exact stage_four ok h start cont
  · simp only [ite_eq_right (by omega : ¬p.L=4)]
    exact stage_seven ok h tg start cont

theorem stage_branch {p : MulUpdate} {s : S} {e : E} {tr cut}
    (ok : p.Good) (st : p.End s)
    (again : ∀ t : S, p.k+1 < 6*p.L → p.next.Start t → t.regs (kreg p.L) = some (p.k+1) →
      (∀ z : Nat, z < 112 → z ≠ kreg p.L → t.regs z = s.regs z) →
      Cert e cut t (e.code.drop (repeatPC p.L)) tr)
    (done : ∀ t : S, p.k+1 = 6*p.L → p.next.Start t → Cert e cut t (MulTail.program p.L) tr) :
    Cert e cut s (after p.L) tr := by
  have index := st.1.2.2.2.2.1
  have size : kreg p.L < 113 ∧ 113 < kflag p.L ∧ p.L ≤ 7 := by
    rcases ok.ready.shape with h|h <;> rw [h] <;> decide
  have hk := ok.k
  simp only [after,repeatK,List.cons_append,List.nil_append]
  lowerALU
  rw [show AluOp.apply (.add 32) [p.k,1] = p.k+1 by change (p.k+1)%2^32 = _; omega]
  lowerALU
  by_cases more : p.k+1 < 6*p.L
  · apply Cert.take
    · simp only [MulStage.nextReg,MulStage.atReg]; simp [AluOp.apply,Cmp.on,Cmp.test]; omega
    refine again _ more (MulStage.finishRegs ok st ?_) ?_ ?_
    · intro i hi ne; simp (disch := omega) only [MulStage.nextReg,MulStage.peek]
    · simp (disch := omega) only [MulStage.nextReg,MulStage.peek,MulStage.atReg]
    · intro i hi ne; simp (disch := omega) only [MulStage.nextReg,MulStage.peek]
  · apply Cert.skip
    · simp only [MulStage.nextReg,MulStage.atReg]; simp [AluOp.apply,Cmp.on,Cmp.test]; omega
    refine done _ (by omega) (MulStage.finishRegs ok st ?_)
    intro i hi ne; simp (disch := omega) only [MulStage.nextReg,MulStage.peek]

theorem stage_final {p : MulUpdate} {s : S} {e : E}
    (ok : p.Good) (last : p.k+1=6*p.L) (tg : Targets p.L e.code)
    (tail : MulTail.Targets p.L e.code) (st : p.Start s) :
    Cert e (fun _ => False) s (e.code.drop (startPC p.L)) (p.events ++ p.next.trace) := by
  refine stage_update ok tg st ?_
  intro t regs
  refine stage_branch ok regs (fun _ a => by omega) ?_
  intro u _ start
  have cert := mul_suffix (stage_ready ok) tail start
  rw [show p.next.L=p.L by rfl,tail.lead] at cert
  exact cert

#print axioms stage_update
#print axioms stage_branch
#print axioms stage_final
end ExpLUT

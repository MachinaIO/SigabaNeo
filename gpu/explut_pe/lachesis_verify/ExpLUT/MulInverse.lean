import ExpLUT.MulLane

/-! The peMul inverse loop, including the SSA pointer increments, induction over the runtime modulus index and the branch back to the decoded entry. -/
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


open Switch (depot)
private theorem layout {L : Nat} (shape : L=4 ∨ L=7) :
    root L < 111 ∧ 111 < ctr L ∧ ctr L < dst L ∧ dst L < norm L ∧ norm L < qreg L ∧
    qreg L < (c L).first ∧ (c L).first < (c L).next ∧ (c L).next < flag L ∧
    (src L = 12 ∨ (dst L < src L ∧ src L < norm L)) ∧ root L ≠ 12 ∧ source L ≤ 1904 := by
  rcases shape with rfl|rfl <;> decide

private theorem increment {s : S} {p : Lane} {j : Nat} {e : E} {cut tr}
    (ok : p.Ready) (hj : j < p.L) (tg : Targets p.L e.code) (st : p.Inverting j s)
    (nx : s.regs (c p.L).next = some (p.ring+512*(j+1)))
    (again : ∀ t, j+1 < p.L → p.Inverting (j+1) t → Cert e cut t (invTail p.L) tr)
    (done : ∀ t, j+1 = p.L → p.Fixed t → Cert e cut t (finish p.L) tr) :
    Cert e cut s (advance p.L ++ finish p.L) tr := by
  obtain ⟨fixed,a,b,d,_,q,n⟩ := st
  have sz := layout ok.shape
  have len : p.L ≤ 7 := by rcases ok.shape with h|h <;> omega
  have room := ok.table
  unfold B at room
  simp only [advance,List.cons_append,List.nil_append]
  iterate 5 lowerALU
  rw [show AluOp.apply (.add 32) [j,1] = j+1 by change (j+1)%2^32 = _; omega]
  iterate 2 lowerALU
  by_cases more : j+1 < p.L
  · apply Cert.take
    · simp (disch := omega) only [nextReg,peek,atReg]
      simp [AluOp.apply,Cmp.on,Cmp.test]; omega
    rw [tg.tower]
    apply again _ more
    refine ⟨mul_frame fixed ?_,?_,?_,?_,?_,?_,?_⟩
    · intro i hi h12 hr; simp (disch := omega) only [peek,nextReg]
    all_goals simp (disch := omega) only [nextReg,peek,atReg]
    all_goals simp [AluOp.apply,depot]
    all_goals omega
  · apply Cert.skip
    · simp (disch := omega) only [nextReg,peek,atReg]
      simp [AluOp.apply,Cmp.on,Cmp.test]; omega
    apply done _ (by omega)
    apply mul_frame fixed
    intro i hi h12 hr; simp (disch := omega) only [nextReg,peek]

private theorem one {s : S} {p : Lane} {j : Nat} {e : E} {cut tr}
    (ok : p.Ready) (hj : j < p.L) (tg : Targets p.L e.code) (st : p.Inverting j s)
    (again : ∀ t, j+1 < p.L → p.Inverting (j+1) t → Cert e cut t (invTail p.L) tr)
    (done : ∀ t, j+1 = p.L → p.Fixed t → Cert e cut t (finish p.L) tr) :
    Cert e cut s (invTail p.L) (p.round j ++ tr) := by
  obtain ⟨fixed,a,b,d,r,q,n⟩ := st
  have known : Known (p.params j) (p.tower j) s (initial (c p.L)) := by
    simp only [Known,initial,show (c p.L).back = true by rfl,ite_true,List.map_cons,List.map_nil,
      List.forall_mem_cons]
    exact ⟨b,d,r,q,n,by simp⟩
  have sz := layout ok.shape
  have small : j < 7 := by rcases ok.shape with h|h <;> omega
  apply product_ntt (c := c p.L) ok.shape (ok.good j hj) small ok.table known
  intro t _ keep res
  refine increment ok hj tg ?_ ?_ again done
  · refine ⟨mul_frame fixed (fun i hi _ _ => keep i (by omega)),?_,?_,?_,?_,?_,?_⟩
    all_goals rw [keep _ (by omega)]; assumption
  · rw [res rfl]
    have bound := ok.table
    unfold B at bound
    change some ((p.ring+512*j+512)%2^64) = _
    congr 1; omega

end MulTail
open MulTail
open Switch (unroll)

theorem mul_towers {s : S} {p : Lane} {j n : Nat} {e : E} {cut tr}
    (ok : p.Ready) (len : j+n+1 = p.L) (tg : Targets p.L e.code) (st : p.Inverting j s)
    (cont : ∀ t, p.Fixed t → Cert e cut t (finish p.L) tr) :
    Cert e cut s (invTail p.L) (unroll p.round j (n+1) ++ tr) := by
  induction n generalizing j s with
  | zero =>
    rw [unroll,unroll,List.append_nil]
    exact MulTail.one ok (by omega) tg st (fun _ a => by omega) (fun t _ h => cont t h)
  | succ n ih =>
    rw [unroll,List.append_assoc]
    exact MulTail.one ok (by omega) tg st (fun _ _ h => ih (by omega) h) (fun _ a => by omega)

#print axioms mul_towers
end ExpLUT

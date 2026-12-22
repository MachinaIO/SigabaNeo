import ExpLUT.ProjectRow

/-! The complete projection loop. Every iteration writes the four residues to the local polynomial. -/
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


variable {p : Column} {s : S} {e : E} {cut tr} {i n : Nat}

private theorem store (ok : p.Good) (hi : i<16) (st : p.State s i 4)
    (again : ∀ t : S, i+1<16 → p.At t (i+1) → Cert e cut t (e.code.drop 147) tr)
    (done : ∀ t : S, i+1=16 → p.work.Start t → Cert e cut t (MulStage.startTail 4) tr) :
    Cert e cut s (finish ++ MulStage.startTail 4) (unroll (p.writeAt i) 0 4 ++ tr) := by
  obtain ⟨⟨⟨fixed,index⟩,offset,_⟩,_,values⟩ := st
  have dep := fixed.1.1.2.1
  have width (j : Nat) (hj : j < 4) : p.value i 4 j < 2^64 :=
    (projection_value ok i 4 (by omega)).trans ((ok.q j (by omega)).2.trans (by decide))
  simp only [finish,unroll,Column.writeAt,List.cons_append,List.nil_append]
  lowerALU
  rw [← Nat.mod_eq_of_lt (width 0 (by decide))]
  apply Cert.localWord (p.value i 4 0)
  · simp only [TState.val,nextReg,atReg]; simp [AluOp.apply,ofInt,depot]; omega
  · simp (disch := omega) only [TState.val,nextReg,peek]; exact values 0 (by decide)
  rw [← Nat.mod_eq_of_lt (width 1 (by decide))]
  apply Cert.localWord (p.value i 4 1)
  · simp only [TState.val,nextReg,atReg]; simp [AluOp.apply,ofInt,depot]; omega
  · simp (disch := omega) only [TState.val,nextReg,peek]; exact values 1 (by decide)
  rw [← Nat.mod_eq_of_lt (width 2 (by decide))]
  apply Cert.localWord (p.value i 4 2)
  · simp only [TState.val,nextReg,atReg]; simp [AluOp.apply,ofInt,depot]; omega
  · simp (disch := omega) only [TState.val,nextReg,peek]; exact values 2 (by decide)
  rw [← Nat.mod_eq_of_lt (width 3 (by decide))]
  apply Cert.localWord (p.value i 4 3)
  · simp only [TState.val,nextReg,atReg]; simp [AluOp.apply,ofInt,depot]; omega
  · simp (disch := omega) only [TState.val,nextReg,peek]; exact values 3 (by decide)
  lowerALU
  rw [show AluOp.apply (.add 32) [i,1] = i+1 by change (i+1)%2^32 = _; omega]
  lowerALU
  by_cases more : i+1<16
  · apply Cert.take
    · simp only [nextReg,atReg]; simp [AluOp.apply,Cmp.on,Cmp.test,toInt]; split_ifs <;> omega
    refine again _ more ⟨projection_frame fixed ?_,?_⟩
    · intro z hz ne; simp (disch := omega) only [nextReg,peek]
    · simp (disch := omega) only [nextReg,peek,atReg]
  · apply Cert.skip
    · simp only [nextReg,atReg]; simp [AluOp.apply,Cmp.on,Cmp.test,toInt]; split_ifs <;> omega
    refine done _ (by omega) (stage_frame fixed.1 ?_)
    intro z hz; simp (disch := omega) only [nextReg,peek]

private theorem columns (ok : p.Good) (tg : e.code.drop 147 = program)
    (len : i+n+1=16) (st : p.At s i)
    (done : ∀ t : S, p.work.Start t → Cert e cut t (MulStage.startTail 4) tr) :
    Cert e cut s (e.code.drop 147) (unroll p.iter i (n+1) ++ tr) := by
  induction n generalizing i s with
  | zero =>
    rw [tg,program,body]
    simp only [unroll,Column.iter,List.append_assoc,List.nil_append]
    exact projection_row ok (by omega) st (fun _ h =>
      store ok (by omega) h (fun _ h => by omega) (fun t _ => done t))
  | succ n ih =>
    rw [tg,program,body]
    simp only [unroll,Column.iter,List.append_assoc]
    exact projection_row ok (by omega) st (fun _ h =>
      store ok (by omega) h (fun _ _ next => ih (by omega) next) (fun _ h => by omega))

end Projection
open Projection

theorem projection_loop {p : Column} {s : S} {e : E} {cut tr}
    (ok : p.Good) (tg : e.code.drop 147 = program) (st : p.At s 0)
    (done : ∀ t : S, p.work.Start t → Cert e cut t (MulStage.startTail 4) tr) :
    Cert e cut s (e.code.drop 147) (p.trace ++ tr) :=
  Projection.columns (n := 15) ok tg rfl st done

theorem projection_final {p : Column} {s : S} {e : E}
    (ok : p.Good) (last : p.k=23) (tg : e.code.drop 147 = program)
    (step : MulStage.Targets 4 e.code) (tail : MulTail.Targets 4 e.code) (st : p.At s 0) :
    Cert e (fun _ => False) s (e.code.drop 147)
      (p.trace ++ (p.work.events ++ p.work.next.trace)) := by
  refine projection_loop ok tg st ?_
  intro t regs
  have h : p.work.L=4 := ok.shape
  have cert := stage_final (e := e) (projection_good ok)
    (by rw [h]; change p.k+1=24; omega) (by rw [h]; exact step) (by rw [h]; exact tail) regs
  rw [h,step.begin] at cert
  exact cert

#print axioms projection_loop
#print axioms projection_final
end ExpLUT

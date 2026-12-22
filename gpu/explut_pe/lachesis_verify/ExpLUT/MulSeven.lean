import ExpLUT.MulCopy
import ExpLUT.MulZero

/-! All seven dynamic pointwise towers, including address construction, the loop branch and both private copy passes. -/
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


variable {s : S} {p : MulUpdate} {e : E} {cut tr tail} {j n : Nat}

def State7 (p : MulUpdate) (s : S) (j : Nat) :=
  p.Fixed s ∧ s.regs 1685 = some p.k ∧ s.regs 1688 = some j

private theorem enter (ok : p.Good) (h7 : p.L=7) (hj : j<7) (st : State7 p s j)
    (cont : ∀ t, State7 p t j → Cert e cut t tail tr) :
    Cert e cut s ((row7 ++ Point.tower7) ++ tail) (p.point7 j ++ tr) := by
  obtain ⟨fixed,k,index⟩ := st
  have ring := fixed.1.2.1
  have digit := fixed.1.1.digit
  have scratch := fixed.1.1.work
  have dest := fixed.1.2.2 h7
  have source := fixed.2.2.2.1 h7
  have dep := fixed.2.1
  rw [h7] at ring digit scratch
  change s.regs 21 = _ at ring
  change s.regs 50 = _ at digit
  change s.regs 15 = _ at scratch
  have room := stage_digits ok
  have wide : AluOp.apply (.mulWide 32 true) [j,128] = 128*j := by
    change ofInt 64 (toInt 32 j*128) = _; unfold ofInt toInt; split <;> omega
  have off : AluOp.apply (.mulWide 32 true) [j,8] = 8*j := by
    change ofInt 64 (toInt 32 j*8) = _; unfold ofInt toInt; split <;> omega
  have eq : add (add (add p.scratch (lo p.digit 75264)) (lo p.k 1792)) (128*j) =
      p.digits+128*j := by
    unfold MulUpdate.digits at room ⊢
    rw [h7] at room ⊢
    change (((p.scratch+p.digit*75264%B)%B+p.k*1792%B)%B+128*j)%B =
      p.scratch+(p.digit*42+p.k)*1792+128*j
    simp only [Nat.add_mod_mod,Nat.mod_add_mod]
    unfold bytes at room
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  have er : AluOp.apply (.add 64) [p.ring,8*j] = p.ring+8*j := by
    have room := ok.ready.table
    change (p.ring+8*j)%B = _
    exact Nat.mod_eq_of_lt (by omega)
  simp only [row7,MulUpdate.point7,List.cons_append,List.nil_append]
  lowerALU
  rw [off]
  lowerALU
  rw [er]
  lowerALU
  rw [wide]
  lowerALU
  rw [show AluOp.apply (.add 64) [depot+1904,128*j] = Point.old7 j by
    change (786432+1904+128*j)%2^64 = 786432+1904+128*j; omega]
  apply Cert.load
  · simp only [TState.val,nextReg,atReg]; rfl
  lowerALU
  rw [show AluOp.apply (.add 64) [depot+5488,128*j] = Point.source7 j by
    change (786432+5488+128*j)%2^64 = 786432+5488+128*j; omega]
  iterate 5 lowerALU
  refine point_seven hj (stage_line ok (by omega)) ⟨?_,?_⟩ ?_ ?_ ?_ ?_ ?_ ?_
  · change _ = some (p.ring+8*j)
    simp (disch := omega) only [Point.layout7,nextReg,peek,atReg]
  · simp only [Point.layout7,nextReg,atReg]; exact congrArg some eq
  · simp (disch := omega) only [nextReg,peek,atReg]
  · simp (disch := omega) only [nextReg,peek,atReg]
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl
  · simp (disch := omega) only [nextReg,peek,dep]
  · simp (disch := omega) only [nextReg,peek,atReg]
  intro t keep
  refine cont _ ⟨stage_fixed fixed ?_,?_,?_⟩
  · intro z hz _ _; rw [keep z (by omega)]; simp (disch := omega) only [nextReg,peek]
  · rw [keep _ (by decide)]; simp (disch := omega) only [nextReg,peek,k]
  · rw [keep _ (by decide)]; simp (disch := omega) only [nextReg,peek,index]

private theorem one (ok : p.Good) (h7 : p.L=7) (hj : j<7) (tg : Targets p.L e.code)
    (st : State7 p s j)
    (again : ∀ t, j+1<7 → State7 p t (j+1) → Cert e cut t macTail tr)
    (done : ∀ t, j+1=7 → p.Fixed t → Cert e cut t (accCopy.code 224 ++ after 7) tr) :
    Cert e cut s macTail (p.point7 j ++ tr) := by
  rw [macTail,pointLoop,List.append_assoc (row7 ++ Point.tower7)]
  apply enter ok h7 hj st
  intro t regs
  obtain ⟨fixed,k,index⟩ := regs
  simp only [pointNext,List.cons_append,List.nil_append]
  lowerALU
  rw [show AluOp.apply (.add 32) [j,1] = j+1 by change (j+1)%2^32 = _; omega]
  lowerALU
  by_cases more : j+1<7
  · apply Cert.take
    · simp only [nextReg,atReg]; simp [AluOp.apply,Cmp.on,Cmp.test,toInt]; split_ifs <;> omega
    rw [tg.mac h7]
    refine again _ more ⟨stage_fixed fixed ?_,?_,?_⟩
    · intro z hz _ _; simp (disch := omega) only [nextReg,peek]
    · simp (disch := omega) only [nextReg,peek,k]
    · simp (disch := omega) only [nextReg,peek,atReg]
  · apply Cert.skip
    · simp only [nextReg,atReg]; simp [AluOp.apply,Cmp.on,Cmp.test,toInt]; split_ifs <;> omega
    refine done _ (by omega) (stage_fixed fixed ?_)
    intro z hz _ _; simp (disch := omega) only [nextReg,peek]

private theorem towers (ok : p.Good) (h7 : p.L=7) (len : j+n+1=7) (tg : Targets p.L e.code)
    (st : State7 p s j)
    (done : ∀ t, p.Fixed t → Cert e cut t (accCopy.code 224 ++ after 7) tr) :
    Cert e cut s macTail (unroll p.point7 j (n+1) ++ tr) := by
  induction n generalizing s j with
  | zero =>
    rw [unroll,unroll,List.append_nil]
    exact one ok h7 (by omega) tg st (fun _ a => by omega) (fun t _ => done t)
  | succ n ih =>
    rw [unroll,List.append_assoc]
    exact one ok h7 (by omega) tg st (fun _ _ h => ih (by omega) h) (fun _ a => by omega)

end MulStage
open MulStage

theorem stage_seven {s : S} {p : MulUpdate} {e : E} {cut tr}
    (ok : p.Good) (h7 : p.L=7) (tg : Targets p.L e.code) (st : p.Start s)
    (cont : ∀ t, p.End t → Cert e cut t (after p.L) tr) :
    Cert e cut s (large ++ after p.L) (p.large ++ tr) := by
  have eq : large ++ after p.L = largeStart ++ clearTail := by
    rw [h7]; simp only [large,clearTail,macTail,List.append_assoc]
  rw [eq,largeStart,List.append_assoc,MulUpdate.large]
  rw [List.append_assoc (MulStage.copy _ _ _),List.append_assoc (Switch.unroll Switch.clearAt _ _),
    List.append_assoc (Switch.unroll p.point7 _ _)]
  refine stage_copy (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun i => (stage_bounds ok i).2) st.1.2.1 (st.1.2.2.2.1 h7) ?_
  intro t low zero
  have fixed := stage_fixed (t := t) st.1 (fun i hi _ _ => low i (by change i<1460; omega))
  have k := fixed.2.2.2.2.1
  rw [h7] at k
  change t.regs 51 = some p.k at k
  have less := ok.k
  rw [h7] at less
  simp only [List.cons_append,List.nil_append]
  lowerALU
  rw [show AluOp.apply (.cvt 64 32 true) [p.k] = p.k by
    simp [AluOp.apply,toInt,ofInt]; split_ifs <;> omega]
  refine stage_clear (r := 1461) (d := 1686) (N := 224) (pc := clearPC) (i := 0) (n := 223)
    (by decide) (by decide) (by decide) (tg.clear h7) rfl ?_ ?_ ?_
  · simp (disch := omega) only [nextReg,peek]; exact fixed.2.1
  · simp (disch := omega) only [nextReg,peek]; exact zero rfl
  intro u keep index
  refine MulStage.towers (j := 0) (n := 6) ok h7 rfl tg ⟨stage_fixed fixed ?_,?_,index⟩ ?_
  · intro z hz _ _; rw [keep z (by omega) (by omega)]; simp (disch := omega) only [nextReg,peek]
  · rw [keep _ (by decide) (by decide)]; simp only [nextReg,atReg]
  intro v base
  refine stage_copy (by decide) (by decide) (by decide) (by decide) (by decide)
    (fun i => (mul_bound (stage_ready ok) i).1) base.2.1 (base.1.2.2 h7) ?_
  intro w frame _
  rw [← h7]
  refine cont _ ⟨stage_fixed base ?_,fun a => by omega,fun a => by omega⟩
  intro z hz _ _; exact frame z (by change z<2073; omega)

#print axioms stage_seven
end ExpLUT

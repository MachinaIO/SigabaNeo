import ExpLUT.ReduceMath

/-! The compact address calculation and the local zeroing loop preceding each projection. -/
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


variable {p : Column} {s : S} {e : E} {cut tr tail}

def Prepared (p : Column) (s : S) := p.Initial s ∧ s.regs 128 = some p.poly ∧ s.regs 132 = some (p.k%12)

private theorem choose (valid : p.Valid) (st : p.Initial s)
    (cont : ∀ t, Prepared p t → t.regs 127 = some 0 → Cert e cut t tail tr) :
    Cert e cut s (selectCode ++ tail) tr := by
  have h4 : p.work.L=4 := valid.1.shape
  have hk := st.1.1.2.2.2.2.1
  have hr := st.1.1.1.1.row
  rw [h4] at hk hr
  change s.regs 112 = some p.k at hk
  change s.regs 109 = some p.row at hr
  obtain ⟨ct,ptr,pk,index⟩ := st.1.1.2.2.2.2.2 rfl
  change s.regs 7 = some p.ct at ct
  change s.regs 36 = some p.ct at ptr
  change s.regs 37 = some p.pk at pk
  simp only [selectCode,List.cons_append,List.nil_append]
  iterate 20 lowerALU
  refine cont _ ⟨⟨stage_frame st.1 ?_,?_⟩,?_,?_⟩ ?_
  · intro z hz; simp (disch := omega) only [nextReg,peek]
  · simp (disch := omega) only [nextReg,peek]; exact st.2
  · simp (disch := omega) only [nextReg,peek,atReg]
    exact congrArg some (reduction_source valid)
  · simp only [nextReg,atReg]; exact congrArg some (reduction_index _ valid.1.k).2
  · simp (disch := omega) only [nextReg,peek,atReg]; rfl

private theorem preload (ok : p.Good) (st : Prepared p s) (zero : s.regs 135 = some 0)
    (cont : ∀ t, p.At t 0 → Cert e cut t tail tr) :
    Cert e cut s (factors ++ tail) (p.leading ++ tr) := by
  have ring := st.1.1.1.1.2.1
  change s.regs (MulTail.root p.L) = some p.ring at ring
  rw [ok.shape] at ring
  change s.regs 19 = _ at ring
  have idx := st.2.2
  have room := ok.ready.table
  unfold B at room
  simp only [factors,Column.leading,load,read,List.cons_append,List.nil_append]
  iterate 3 lowerALU
  apply Cert.load
  · simp (disch := omega) only [nextReg,peek,atReg,TState.val]
    simp [Column.factors,AluOp.apply,Nat.shiftLeft_eq,ofInt]; omega
  apply Cert.load
  · simp (disch := omega) only [nextReg,peek,atReg,TState.val]
    simp [Column.factors,AluOp.apply,Nat.shiftLeft_eq,ofInt]; omega
  refine cont _ ⟨⟨stage_frame st.1.1 ?_,?_,?_,?_,?_,?_⟩,?_⟩
  · intro z hz; simp (disch := omega) only [nextReg,peek]
  · simp (disch := omega) only [nextReg,peek]; exact st.1.2
  · simp (disch := omega) only [nextReg,peek]; exact st.2.1
  · simp (disch := omega) only [nextReg,peek,atReg]
    simp [Column.factors,AluOp.apply,Nat.shiftLeft_eq]; omega
  · simp (disch := omega) only [nextReg,peek,atReg]
  · simp only [nextReg,atReg]
  · simp (disch := omega) only [nextReg,peek,zero]

end Projection
open Projection

theorem reduction_prepare {p : Column} {s : S} {e : E} {cut tr}
    (valid : p.Valid) (tg : Projection.Targets e.code) (st : p.Initial s)
    (cont : ∀ t, p.At t 0 → Cert e cut t (e.code.drop 147) tr) :
    Cert e cut s (e.code.drop 115) (p.before ++ tr) := by
  rw [tg.outer,reduction,Column.before,List.append_assoc]
  apply Projection.choose valid st
  intro t prepared index
  refine stage_clear (n := 127) (i := 0) (r := 127) (d := 133) (N := 128)
    (pc := 135) (tail := factors ++ program) (by decide) (by decide) (by decide) tg.clear
    rfl prepared.1.1.1.2.1 index ?_
  intro u keep zero
  refine Projection.preload valid.1 ⟨⟨stage_frame prepared.1.1 (fun z hz => keep z (by omega) (by omega)),
    (keep 111 (by decide) (by decide)).trans prepared.1.2⟩,
    (keep 128 (by decide) (by decide)).trans prepared.2.1,
    (keep 132 (by decide) (by decide)).trans prepared.2.2⟩ zero ?_
  intro v start
  rw [← tg.col]; exact cont _ start

#print axioms reduction_prepare
end ExpLUT

import ExpLUT.SeedLoop
import ExpLUT.ReduceLoop

/-! Registers for the first summand after the clear and packed index calculation. -/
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


variable {p : Column} {s : S} {e : E} {tr}

private theorem index {x c d : Nat} (limit : ((x*24+c)*12+d)*2 < 2^30) :
    AluOp.apply (.shl 32) [AluOp.apply (.madLo 32) [AluOp.apply (.madLo 32) [x,24,c],12,d],1]
      = ((x*24+c)*12+d)*2 := by
  simp [AluOp.apply,Nat.shiftLeft_eq]
  omega

private theorem extend {z : Nat} (sz : z < 576) :
    AluOp.apply (.cvt 64 32 true) [z] = z := by
  simp [AluOp.apply,ofInt,toInt]; split_ifs <;> omega

private theorem setup (valid : p.Valid) (ind : p.k=0) (old : p.acc = fun _ _ => 0)
    (st : p.Split s) (zero : ∀ z : Nat, z < 64 → s.regs (42+z) = some 0)
    (cont : ∀ t, p.Initial t → Cert e (fun _ => False) t reduction tr) :
    Cert e (fun _ => False) s (addressing ++ reduction) ([load p.ring (p.q 0)] ++ tr) := by
  have h := valid.1.shape
  have room := valid.1.ready.table
  have lim := valid.2.2.2
  change ((p.pkg*24+p.col)*12+p.digit)*2 < 2^30 at lim
  have bound := valid.1.ready.active
  have count := valid.1.ready.count
  rw [h] at count
  have rowSmall : p.row < 576 := by unfold MulTail.Lane.row; rw [h]; omega
  have digSmall : p.digit < 576 := by unfold MulTail.Lane.digit; rw [h]; omega
  have pkg := st.pkg
  have col := st.col
  have digit := st.digit
  have row := st.row
  simp only [addressing,read,load,List.cons_append,List.nil_append]
  iterate 3 lowerALU
  rw [index lim]
  lowerALU
  rw [extend rowSmall]
  lowerALU
  rw [extend digSmall]
  apply Cert.load
  · simp (disch := omega) only [TState.val,nextReg,peek,st.ring]
    unfold B at room; simp [ofInt]; omega
  lowerALU
  change ∀ z : Nat, z<64 → s.regs (42+z)=some 0 at zero
  refine cont _ ⟨⟨⟨⟨?_,?_,?_⟩,?_,?_,?_,?_,?_⟩,?_⟩,?_⟩
  · have hw : p.work.L = 4 := h
    constructor <;> simp (disch := omega) only [hw,MulTail.work,MulTail.rowR,MulTail.digitR,ite_true,
      nextReg,peek,atReg,st.width,st.block,st.thread,st.dep,st.work] <;> rfl
  · rw [show MulTail.root p.work.L = 19 by rw [show p.work.L=4 from h]; rfl]
    simp (disch := omega) only [nextReg,peek,st.ring]; rfl
  · intro eq; exact absurd (show p.L=7 from eq) (by omega)
  · simp (disch := omega) only [nextReg,peek,st.localPtr]
  · rw [show p.work.L=4 from h]
    change _ = some (depot+2048)
    simp (disch := omega) only [MulStage.dcCopy,ite_true,nextReg,peek,st.dst]
  · intro eq; exact absurd (show p.L=7 from eq) (by omega)
  · rw [show p.work.L=4 from h,show p.work.k = 0 from ind]
    simp only [MulStage.kreg,ite_true,nextReg,atReg]; rfl
  · intro _
    simp (disch := omega) only [nextReg,peek,atReg,st.ct,st.copy,st.pk]
    exact ⟨rfl,rfl,rfl,rfl⟩
  · intro _ z hz
    simp (disch := omega) only [nextReg,peek,zero z hz]
    change some 0 = some (p.input z)
    simp [MulTail.Lane.input,old]
  · simp (disch := omega) only [nextReg,peek,atReg]

end Projection
open Projection

theorem seed_loop {a : Nat → Column} {s : S} {e : E}
    (seq : Sequence a) (old : (a 0).acc = fun _ _ => 0)
    (dest : e.code.drop 39=start4) (tg : Projection.Targets e.code) (st : (a 0).Entry s) :
    Cert e (fun _ => False) s (e.code.drop 39) ((a 0).seed ++ rounds4 a 0 23) := by
  apply seed_zero dest st
  intro t split zero
  apply Projection.setup (seq.valid 0 (by decide)) (seq.index 0 (by decide)) old split zero
  intro u start
  rw [← tg.outer]
  exact reduction_loop seq tg rfl start

#print axioms seed_loop
end ExpLUT

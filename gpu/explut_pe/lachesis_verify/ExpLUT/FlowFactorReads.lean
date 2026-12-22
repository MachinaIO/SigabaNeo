import ExpLUT.FlowFactorZones
import ExpLUT.FlowFactorBlocks

/-! The control projection suffices to supply actual checked reads, including vector loads. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

open LachesisReplayLink

variable {s : FactorJob} {i a k n w w' : Nat} {m : Bytes}

def FactorJob.Load (s : FactorJob) (i : Nat) (m : Bytes) (sp : Win) (k n a : Nat) :=
  ∃ ls, (s.env i).elems sp k n a = some ls ∧ Backed s.init m ls ∧
    ∀ cs, ls.mapM (pull s.init m) = some cs → Accepts (s.accept i) (readLog ls cs)

theorem factor_reads {L : s.Layout} {hi : i < 16} {sp : Win}
    (ok : s.At i w m) (req : (s.Lane L i hi).port.read w sp k n a) :
    s.Load i m sp k n a := by
  obtain ⟨dv,al,h⟩ := req
  cases sp with
  | generic | cluster => contradiction
  | sp sp =>
    cases sp with
    | shared | param | tmem | res => contradiction
    | global =>
      obtain ⟨region,allowed⟩ := factor_readable (L := L) (hi := hi) h
      have cov := region.covers L
      refine ⟨_,factor_heap i cov dv al,?_,fun cs got => accept_reads ?_ got⟩
      · intro l hl x hx
        obtain ⟨d,hd,rfl⟩ := blocks_inside hl hx
        exact region.resident ok.toMemory d hd
      · intro l hl x hx
        exact Bool.or_eq_true_iff.mpr (Or.inr (checked_block cov
            (fun _ _ => allowed _) hl hx))
    | «local» =>
      obtain ⟨lo,ub,res⟩ := h
      refine ⟨_,factor_stack s i dv al lo ub,?_,fun cs got => accept_reads ?_ got⟩
      · intro l hl x hx
        obtain ⟨d,hd,rfl⟩ := blocks_inside hl hx
        exact ok.locals _ (res _ (by omega) (by omega))
      · intro l hl x hx
        obtain ⟨d,_,rfl⟩ := blocks_inside hl hx
        simp [FactorJob.localAt,Dense.checkLoad,Dense.checkByte]

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_reads
end ExpLUT

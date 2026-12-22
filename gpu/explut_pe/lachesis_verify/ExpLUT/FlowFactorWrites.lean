import ExpLUT.FlowFactorZones
import ExpLUT.FlowFactorBlocks

/-! Publish concrete vector stores while preserving parameters, resident bytes and lane boundaries. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

open LachesisReplayLink

variable {s : FactorJob} {i a k n w w' : Nat} {m : Bytes}

def FactorJob.Store (s : FactorJob) (i : Nat) (m : Bytes) (sp : Win) (k n a w' : Nat) :=
  ∃ ls, (s.env i).elems sp k n a = some ls ∧ ∀ vs : List Nat, vs.length = n →
    Accepts (s.accept i) (putLog k ls vs) ∧ s.At i w' (push m ls vs k)

theorem factor_writes {L : s.Layout} {hi : i < 16} {sp : Win}
    (ok : s.At i w m) (req : (s.Lane L i hi).port.write w sp k n a w') :
    s.Store i m sp k n a w' := by
  obtain ⟨dv,al,h⟩ := req
  cases sp with
  | generic | cluster => contradiction
  | sp sp =>
    cases sp with
    | shared | param | tmem | res => contradiction
    | global =>
      obtain ⟨own,rfl⟩ := h
      obtain ⟨region,allowed⟩ := factor_owned (L := L) (hi := hi) own
      have cov := region.covers L
      refine ⟨_,factor_heap i cov dv al,?_⟩
      intro vs _
      have pass : Accepts (s.accept i)
          (putLog k (blocks (fun d => cell s.heap (a+d)) k n) vs) :=
        accept_stores k vs fun _ hl _ hx =>
          checked_block cov (fun _ _ => allowed _) hl hx
      have grow := preserves_log pass (publish_store s.init m _ _ _)
      exact ⟨pass,ok.toMemory.next grow,fun j pop => grow.keeps _ _ (ok.locals j pop)⟩
    | «local» =>
      obtain ⟨lo,ub,res⟩ := h
      refine ⟨_,factor_stack s i dv al lo ub,?_⟩
      intro vs len
      have pass : Accepts (s.accept i)
          (putLog k (blocks (fun d => s.localAt i (a+d-stack)) k n) vs) := by
        apply accept_stores
        intro l hl x hx
        obtain ⟨d,_,rfl⟩ := blocks_inside hl hx
        simp [FactorJob.localAt,Dense.checkByte]
      have grow := preserves_log pass (publish_store s.init m _ _ _)
      refine ⟨pass,ok.toMemory.next grow,?_⟩
      intro j pop
      rcases res j pop with old|⟨lower,upper⟩
      · exact grow.keeps _ _ (ok.locals j old)
      · refine pushed k _ _ _ (by simp [blocks,len]) (Or.inr ?_)
        have hv := blocks_present (k := k) (n := n)
          (fun d => s.localAt i (a+d-stack)) (d := stack+j-a) (by omega)
        rw [show a+(stack+j-a)-stack = j by omega] at hv
        exact hv

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_writes
end ExpLUT

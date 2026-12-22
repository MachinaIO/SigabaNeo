import ExpLUT.FlowFactorRunner

/-! Total byte execution and preservation for every active and inactive factor lane. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

open LachesisReplayLink

variable {s : FactorJob} {i a k n w w' : Nat} {m : Bytes}

def FactorJob.cert (s : FactorJob) := factorCert s.wide s.batch.kernel

theorem factor_lane (L : s.Layout) (ok : s.Memory m) (cert : s.cert)
    (hi : i < 32) (hb : 2400000011 ≤ s.fuel) :
    ∃ res, Checked.drive (s.accept i) (s.env i) s.init (s.env i).code.toArray
      s.fuel {pc := (s.env i).entry} m = some res ∧ s.Memory res.bytes := by
  obtain ⟨p,hp,hc,hs,hg⟩ := factorLink cert
  let r := s.runner L i p hp hc hg
  let f : Replay.Frame := {pc := (s.env i).entry}
  have ready : Situated r (laneFile i) 0 f m :=
    ⟨factor_first s hp hs i,factor_registers s hi,ok,
      fun j h => False.elim (Nat.not_lt_zero _ h.1)⟩
  have link : (factorGraph s.wide).atPC f.pc = ⟨0,0⟩ := by
    change factorAt 0 = _
    rfl
  obtain ⟨res,run⟩ := factor_safe L hi hb r s.fuel f m (by rw [link]) (by rw [link]; simp) ready
  exact ⟨res,run,ok.next (preserves_drive (h := s.heap) (e := s.env i)
    (allow := s.writes i) (read := s.reads i) (i := i) (d := 32) run)⟩

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_lane
end ExpLUT

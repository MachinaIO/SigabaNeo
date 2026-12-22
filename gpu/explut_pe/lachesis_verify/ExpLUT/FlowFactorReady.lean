import ExpLUT.FlowFactorABI
import ExpLUT.InitShape

/-! One static predicate binds the factor control certificate to the fully decoded kernel ABI. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

open LachesisReplayLink

/-- This bit depends only on decoded code, with no access to memory,
arguments, launch results or a reference evaluator. -/
def factorReady (u : Bool) (d : KDecoded) : Bool :=
  decide (d = factorKernel u d.body) && factorCert u d

def factorInstance (u : Bool) (p : Dense.Plan) : FactorJob :=
  ⟨u,p.sample,(p.kernel .factor).body,p.heap,p.fuel⟩

theorem factor_kernel {u : Bool} {d : KDecoded} (ok : factorReady u d) :
    d = factorKernel u d.body ∧ factorCert u (factorKernel u d.body) := by
  obtain ⟨eq,cert⟩ := Bool.and_eq_true_iff.mp ok
  have he := of_decide_eq_true eq
  exact ⟨he,he ▸ cert⟩

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_kernel
end ExpLUT

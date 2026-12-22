import PE.ExpLUT.Practical.CircuitUniformRecord
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j m n a b z u v t r : ℕ} {s : Mem}

open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.DecNet
open Compact SigabaNeo.Lattices
variable {p : Params} {S : Type} {G H : Ctx S} {α β : Type}
variable (h : FinitePE.Fits p)

namespace View
variable (V : View p α)
def budget := V.parseFee+verifyCost (fieldsCode h V).bits+callFee p+1
def engine : Build (EncNet.initial 0 (fieldsCode h V).bits) (budget h V) (Encoded (regCode h))
    (fun t => ((fieldsCode h V).get t.2.val).bind (call h V)) := by
  apply Build.bind (EncNet.parse (fieldsParser h V)) (se _)
  intro D e x w
  exact callNet h V w

def seed := (regCode h).code.enc (initialReg p)

def scan : Scan :=
  ⟨V.code.bits,p.ell+1,((field p.w).vec p.W).bits,seed h,Kernel.of (emit (engine h V))⟩

theorem q_len : (scan h V).q = (regCode h).bits := (regCode h).code.length _

private theorem lengthKernel {n : ℕ} (b : Recipe.Body n) :
    (Kernel.of b).out.length = b.outputs.length := List.length_map _

set_option maxHeartbeats 290000 in
theorem scan_valid : (scan h V).Valid (pass h V) := by
  refine ⟨?_,?_,rfl,?_,end_correct (S := pass h V) (engine h V) (fun _ => rfl)⟩
  · rw [q_len]
    exact Nat.add_pos_left Nat.zero_lt_one _
  · rw [q_len]
    exact (lengthKernel (emit (engine h V))).trans (emit_valid (s := pass h V) (engine h V) rfl (fun _ => rfl)).outputs
  · unfold Scan.width
    rw [q_len]
    change V.code.bits+(1+(1+((p.ell+1+((field p.w).vec p.W).bits)+(regCode h).bits))) =
      V.code.bits+(2+(p.ell+1+((field p.w).vec p.W).bits+(regCode h).bits))
    omega

end View
end ExpLUTSaved.Uniform.Depth

import PE.ExpLUT.Practical.CircuitUniformBook
/-! The book corresponding to one public configuration is independent
of the number of retries. Instantiation fixes all tape offsets. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Batch
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
open ExpLUTSaved.Recipe (Body Table Source Step)
set_option maxHeartbeats 900000
set_option maxRecDepth 6000

open Cslib.Probability FinitePE BlockSampler PreimageSampling Compact
open ExpLUTSaved.Uniform.KeyNet (InputData)
open ExpLUTSaved.KeyNet (input)

variable {p : Params} {J : InputData p} {f : BlockSampler.Factors}
  (h : FinitePE.Fits p) (a : Extension.Profile) (z : Initialized J.profile f)
open Macro

namespace Indexed

def coeffs (p : Params) (i : Fin (size p)) : Addr :=
  if i.val < front p then (i.val,0,front p,Extension.gap p) else (i.val,0,0,0)

theorem placements (r : ℕ) : places (coeffs p) r = loc p := by
  funext j i
  unfold places loc coeffs
  split
  · cases j <;> simp [addr,Nat.mul_comm (front p),Nat.add_comm i.val]
  · simp [addr]

theorem total (r : ℕ) : size p + front p*r = Extension.allocated p r := by
  rw [size_eq]
  change _ = (r+1)*front p + Extension.gap p
  ring

def program : Book :=
  book (size p) (front p) (probes h a (input h).bits).test (tail h a z) (coeffs p)

theorem compiled (r : ℕ) :
    gen (program h a z) r = (kernel h a z r).packet (Extension.allocated p r) (input h).bits := by
  rw [program,gen_eq,placements,total]
  rfl

end Indexed

namespace Rows
open Indexed (front)

def coeffs (p : Params) (i : Fin (size p)) : Addr :=
  if i.val < front p then (i.val,0,0,0) else
  if i.val < front p+gap p then (i.val,row p i.val*columnBits p,columnBits p,0)
  else (i.val,gap p,0,0)

theorem placements (r : ℕ) : places (coeffs p) r = loc p r := by
  funext j i
  unfold places loc coeffs
  split
  · simp [addr]
  split
  · simp [addr]; ring
  · simp [addr]

theorem total (r : ℕ) : size p + gap p*r = ColumnRetry.allocation p (r+1) := by
  rw [size_eq,alloc_eq]
  ring

def program : Book :=
  book (size p) (gap p) (tester h a z) (tail h a z 1) (coeffs p)

theorem compiled (r : ℕ) :
    gen (program h a z) r = (kernel h a z (r+1)).packet
      (ColumnRetry.allocation p (r+1)) (input h).bits := by
  rw [program,gen_eq,placements,total]
  rfl

end Rows
end ExpLUTSaved.Uniform.Batch

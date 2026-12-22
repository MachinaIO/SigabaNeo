import PE.ExpLUT.Practical.IR.Shared

/-! One shared LDL preparation per key. An anchor redraw changes only the corresponding online tape. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Sampler
open ExpLUTIR.Micro

open SpectralSampler

def plan (P : Profile p) : Sampling → Plan P
  | .radix _ d _ _ => fastPlan P d
  | _ => directPlan P

def retry (s : Sampling) (f : List Bool → Option (Column p)) (w : List Bool) :=
  let again := fun r => Extension.layer (fun x : BitString (columnBits p) =>
    ColumnRetry.check (f (List.ofFn x))) r (BitString.ofList (r * columnBits p) w)
  match s with
  | .plain | .indexed .. => f w
  | .retry _ r | .radix _ _ r _ => again r

def reader (c : Config p) (b : Prepared (plan c.profile c.sampling)) (I : Input p) :=
  retry c.sampling (online (plan c.profile c.sampling) c.tables b I)

theorem reader_exact (c : Config p) (I : Input p) :
    reader c (cache (plan c.profile c.sampling) I.T) I = columnRead c I := by
  have h (P : Profile p) (a : Plan P) (D : Tables p) :
      online a D (cache a I.T) I = execute a.toArithmetic D I := funext (share a D I)
  rw [reader,h]
  obtain ⟨f,P,D,s,g⟩ := c
  have hd := funext (execute_dense P D I)
  have hf := fun d => funext (execute_fast P D I d)
  cases s <;> simp only [plan,directPlan,fastPlan,hd,hf] <;> rfl

def family (c : Config p) (w : List Bool) (A : Fin p.W → Input p) :=
  let memo := cache (plan c.profile c.sampling)
  (FiniteSampler.Draw.rows (finCongr (Fintype.card_fin p.W).symm) (c.sampling.block p)
    fun i => reader c (memo (A i).T) (A i)).read (banks p c.sampling w).2

theorem family_eq (c : Config p) (w : List Bool) (A : Fin p.W → Input p) :
    family c w A = sampleFamily c w A := by
  simp only [family,sampleFamily,reader_exact]

/-- Emit one preparation outside both bounded loops. -/
def shared (c : Config p) (w : List Bool) (T : Trap p) (A : Fin p.W → Input p) :=
  let b := cache (plan c.profile c.sampling) T
  (FiniteSampler.Draw.rows (finCongr (Fintype.card_fin p.W).symm) (c.sampling.block p)
    fun i => reader c b (A i)).read (banks p c.sampling w).2

theorem one_preparation (c : Config p) (w : List Bool) (K : PK p) (T : Trap p)
    (Y : Mat p) (v : Key p) :
    shared c w T (residuals K T Y v) = sampleFamily c w (residuals K T Y v) := by
  rw [← family_eq]
  rfl
end Sampler

end
end AdvancedEncryption.ExpLUT.Practical.IR

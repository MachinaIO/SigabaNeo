import PE.ExpLUT.Practical.Reliability.CalendarSingleRefinement
import PE.ExpLUT.Practical.Reliability.CalendarQueued
import PE.ExpLUT.Practical.Reliability.CalendarShape

/-! The ordinary callback implements both rejection jobs and generated-table Gaussian jobs, with the cutoff after the first accepted draw. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Bus.Scalar
open IntegerTable Call LoopSpec
set_option maxRecDepth 2800
variable {α β : Type}

/-- Every ordinary job owns one contiguous group of 128 trials. -/
def ordinary (s : Domain) (base width jobs : ℕ) : LoopSpec := ⟨s,base,width,jobs,1,fun _ => 0⟩

def response (accept : α → Option β) : Option α → Status β
  | none => .next
  | some x => match accept x with
    | none => .cutoff
    | some b => .ok b

theorem response_ok (accept : α → Option β) (x : Option α) : response accept x ≠ .fault := by
  cases x with
  | none => simp [response]
  | some x => cases hx : accept x <;> simp [response,hx]

theorem control_eq (s : Domain) (base width jobs : ℕ) (accept : α → Option β)
    (draw : ℕ → Option α) :
    (ordinary s base width jobs).control (response accept ∘ draw) =
      Batch.commit accept (Batch.scalar draw) := by
  funext t
  simp only [LoopSpec.control,ordinary,Function.comp_apply,Nat.mul_one,Batch.commit,Batch.scalar]
  by_cases h : t ≥ 128
  · rw [ite_eq_left h,ite_eq_left h]
  rw [ite_eq_right h,ite_eq_right h]
  cases draw t with
  | none => rfl
  | some a => cases he : accept a <;> simp [response,he,transition]

variable {s : Domain} {base jobs idx : ℕ} {l : List Packet}

def readOne (f : UInt64 → Option α) (accept : α → Option β) (h : Heap) (lane : ℕ) :=
  match readyWord h lane with
  | some x => response accept (f x)
  | none => .fault

theorem uniform_job (f : UInt64 → Option α) (accept : α → Option β) :
    (ordinary s base 1 jobs).Implements l idx (readOne f accept)
      (response accept ∘ fun t => f (Uniform.atWord l (base+idx*128) t)) := by
  intro h lane t ht rep
  change t < 128 at ht
  change (Region.unit base jobs).represents l h lane idx (fun _ => (0,t%128)) at rep
  rw [Nat.mod_eq_of_lt ht] at rep
  rw [readOne,Region.payload_unit rep]
  exact ⟨rfl,response_ok _ _⟩

def readGaussian (A : Parameters) (accept : ℤ → Option β) (h : Heap) (lane : ℕ) :=
  match readThree h (lane*3) A with
  | some (some z) => response accept z
  | _ => .fault

theorem gaussian_job (A : Parameters) (hA : Lookup.Sized A) (hf : A.factors = factors)
    (accept : ℤ → Option β) :
    (ordinary s base 3 jobs).Implements l idx (readGaussian A accept)
      (response accept ∘ fun t => (Lookup.probe A l (base+idx*384+3*t)).join) := by
  intro h lane t ht rep
  change t < 128 at ht
  change (Region.triple base jobs).represents l h lane idx (fun _ => (0,t%128)) at rep
  rw [Nat.mod_eq_of_lt ht] at rep
  rw [readGaussian,Region.payload_scalar A rep,Function.comp_apply]
  rw [Lookup.probe,Lookup.attempt_eq A hA (validTable A hf hA.lower)]
  exact ⟨rfl,response_ok _ _⟩

theorem ordinary_fits {r width : ℕ}
    (h : base+jobs*(128*width) ≤ limit r s) (hw : 0 < width) :
    (ordinary s base width jobs).Fits r := by
  refine ⟨Nat.zero_lt_one,rfl,fun _ _ => ?_⟩
  exact ⟨hw,Nat.zero_lt_one,by simpa [ordinary,Region.Fits,Region.shifted,area,Region.stride] using h⟩

#print axioms uniform_job
#print axioms gaussian_job
#print axioms control_eq
end Bus.Scalar

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

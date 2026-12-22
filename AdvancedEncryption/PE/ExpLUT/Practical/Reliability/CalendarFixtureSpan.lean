import PE.ExpLUT.Practical.Reliability.CalendarFixtureDraw

/-! The two noncontiguous companion launches read exactly the same Setup and Enc words as the scalar replay. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
set_option autoImplicit false
namespace Fixture
open Bus Bus.Scalar IntegerTable
set_option maxRecDepth 3200

/-- For the fixed companion k, choose the kth column of each
60-column section without reading the intermediate columns. -/
def slots (span : ℕ) := span*((60-1)*60+1)
def sparse (span i : ℕ) := i + (i/span)*(60-1)*span

def offset (span : ℕ) (j : Fin 60) (i : Fin span) : Fin (slots span) :=
  ⟨sparse span (j.val*span+i.val),by
    have hf : (j.val*span+i.val)/span = j.val := by
      rw [Nat.mul_comm j.val,Nat.mul_add_div (Nat.zero_lt_of_lt i.isLt),Nat.div_eq_of_lt i.isLt,add_zero]
    rw [sparse,hf,slots]
    have h : j.val*span ≤ 59*span := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_right_comm j.val 59 span,Nat.mul_comm span]
    omega⟩

def pub (side : Fin 2) (pkg : Fin 32) (j k : ℕ) :=
  compact+2*(side.val*blocks+wideIndex pkg j k)*narrowWords
def err (pkg : Fin 32) (j k : ℕ) :=
  encCompact+wideIndex pkg j k*noise

theorem public_fits (r : ℕ) (side : Fin 2) (pkg : Fin 32) (k : Fin 60) :
    (Region.unit (pub side pkg 0 k) (slots 983040)).Fits (limit r .setup) := by
  rw [Region.unit_fits,limit,setupWords,pub]
  unfold wideIndex slots blocks narrowWords uniformWords
  omega

theorem error_fits (r : ℕ) (pkg : Fin 32) (k : Fin 60) :
    (Region.triple (err pkg 0 k) (slots 32768)).Fits (limit r .enc) := by
  rw [Region.triple_fits,limit,encWords,err]
  unfold wideIndex slots blocks noise gaussianWords
  omega

theorem public_position (side : Fin 2) (pkg : Fin 32) (k j : Fin 60) (i : Fin 983040) :
    pub side pkg 0 k+(offset _ j i).val*128 =
      pub side pkg j k+i.val*128 := by
  have he := companion_slice pkg k j i.val _ i.isLt
  dsimp only [pub,offset,sparse,narrowWords,uniformWords]
  omega

theorem error_position (pkg : Fin 32) (k j : Fin 60) (i : Fin 32768) :
    err pkg 0 k+(offset _ j i).val*384 =
      err pkg j k+i.val*384 := by
  have he := companion_slice pkg k j i.val _ i.isLt
  dsimp only [err,offset,sparse,noise,gaussianWords]
  omega

variable (r : ℕ) (ids : Ids) (pkg : Fin 32) (k j : Fin 60)
theorem public_read {α β : Type} (side : Fin 2)
    (i : Fin 983040) (f : UInt64 → Option α) (accept : α → Option β) :
    jobs r ids (ordinary .setup (pub side pkg 0 k) 1 (slots 983040))
      (offset _ j i) (readOne f accept) 128 0 0 =
      some (((List.range 128).findSome? fun t =>
        f (Uniform.atWord (Bus.stage (service r ids).view .setup)
          (pub side pkg j k+i.val*128) t)).bind accept) := by
  rw [once ids (public_fits r side pkg k),public_position]

theorem error_read {β : Type} (i : Fin 32768)
    (A : Parameters) (hA : Lookup.Sized A) (hf : A.factors = factors)
    (accept : ℤ → Option β) :
    jobs r ids (ordinary .enc (err pkg 0 k) 3 (slots 32768))
      (offset _ j i) (readGaussian A accept) 128 0 0 =
      some ((Lookup.read A (Bus.stage (service r ids).view .enc)
        (err pkg j k+i.val*384) 128).bind accept) := by
  rw [cdt ids (error_fits r pkg k) _ _ hA hf,error_position]

#print axioms public_read
#print axioms error_read

end Fixture

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

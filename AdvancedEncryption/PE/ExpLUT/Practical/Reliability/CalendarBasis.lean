import PE.ExpLUT.Practical.Reliability.CalendarSignedLift

/-! Canonical packed buffers, two-pass transforms and inverse readback at active addresses. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Block
open PackedRing
set_option maxRecDepth 2300

variable {big : Bool} {X : Memory} {p c : ℕ} {A : Model big}

/-- Canonical coefficient buffer and inverse used to communicate
with a ring-level caller. No word outside the active width is read. -/
def coeff (big : Bool) (A : Model big) : Buffer := fun m i =>
  if h : i < N then (A ⟨i,h⟩).val%m else 0

theorem coeff_eq (big : Bool) (A : Model big) : Enc big (coeff big A) A := by
  intro m hm i
  let : NeZero (modulus big) := ⟨(positive big).ne'⟩
  simp only [coeff,dite_eq_left i.isLt,Fin.eta,Function.comp_apply]
  refine ⟨Nat.mod_lt _ (pos (valid hm)),?_⟩
  rw [ZMod.natCast_mod]
  exact (map_natCast (PackedRing.cast big hm) (A i).val).symm.trans
    (congrArg _ (ZMod.natCast_zmod_val _))

def recover (big : Bool) (x : Buffer) : Model big := fun i =>
  (reconstruct big (fun m => x m i) : ZMod (modulus big))

theorem recover_eq {x : Buffer} (h : Enc big x A) : recover big x = A := by
  let : NeZero (modulus big) := ⟨(positive big).ne'⟩
  funext i
  rw [recover,← ZMod.natCast_zmod_val (A i),ZMod.natCast_eq_natCast_iff]
  have eq (u v : ℕ) (hv : ∀ j, u ≡ v [MOD (towers big).get j]) : u ≡ v [MOD modulus big] := by
    rw [← prod_eq,Nat.modEq_list_prod_iff (pairwise big)]
    exact hv
  apply eq
  intro j
  have hm := (towers big).get_mem j
  rw [← ZMod.natCast_eq_natCast_iff,reconstruct_eq hm]
  exact (h _ hm i).eq.trans ((congrArg (PackedRing.cast big hm)
    (ZMod.natCast_zmod_val (A i))).symm.trans (map_natCast _ _))

theorem unique {x : Buffer} {B : Model big} (h : Enc big x A) (g : Enc big x B) : A = B :=
  (recover_eq h).symm.trans (recover_eq g)

def allocated (big : Bool) (b : Fin c → Buffer) :=
  store big fun i => if h : i < c then b ⟨i,h⟩ else PackedRing.zero

theorem allocated_eq {b : Fin c → Buffer} {i : Fin c} (h : Enc big (b i) A) :
    Enc big (PackedRing.read big (allocated big b) i.val) A := by
  apply Enc.store
  rw [dite_eq_left i.isLt]
  exact h

def raw (big : Bool) (A : Fin c → Model big) :=
  allocated big fun p => coeff big (A p)

theorem raw_eq (big : Bool) (A : Fin c → Model big) (i : Fin c) :
    Enc big (PackedRing.read big (raw big A) i) (A i) :=
  allocated_eq (b := fun p => coeff big (A p)) (i := i) (coeff_eq big (A i))

def slots (big : Bool) (A : Fin c → Model big) := twoPass big false (raw big A)

theorem slots_eq (big : Bool) (A : Fin c → Model big) (i : Fin c) :
    Spectrum big (PackedRing.read big (slots big A) i) (A i) :=
  (raw_eq big A i).launch

def single (big : Bool) (A : Model big) := slots big (fun _ : Fin 1 => A)

theorem single_eq (big : Bool) (A : Model big) :
    Spectrum big (PackedRing.read big (single big A) 0) A :=
  slots_eq big (fun _ : Fin 1 => A) 0

def download (big : Bool) (X : Memory) (p : ℕ := 0) :=
  recover big (PackedRing.read big (twoPass big true X) p)

theorem download_eq (h : Spectrum big (PackedRing.read big X p) A) :
    download big X p = A := recover_eq h.launch

#print axioms recover_eq
#print axioms download_eq
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

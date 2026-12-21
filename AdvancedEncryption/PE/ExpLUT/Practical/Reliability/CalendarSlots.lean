import PE.ExpLUT.Practical.Reliability.CalendarBasis

/-! Slot kernels with the production dot-product strides, primary projection and signed upload. -/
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
set_option maxRecDepth 4800

def Spec (X : Memory) (A : Model false) := Spectrum false (PackedRing.read false X 0) A
def Family {k : ℕ} (X : Memory) (A : Fin k → Model false) :=
  ∀ j, Spectrum false (PackedRing.read false X j.val) (A j)
def clear : Memory := fun _ => 0
def op (reset neg : Bool) (e : ℕ) (old x : Memory) := unaryWord false reset neg e old x
def mac (reset neg : Bool) (e k : ℕ) (old x y : Memory) :=
  kernelWord false reset neg e k 0 0 old x y

variable {X Y Z : Memory} {k : ℕ} {A B : Fin k → Model false} {u v : Model false}

theorem clear_eq : Spec clear 0 := spectrum_zero false

theorem op_eq (r n : Bool) (e : ℕ) (hv : r = false → Spec Z v) (hx : Spec X u) :
    Spec (op r n e Z X) (updateRef false r n v (autoRef false e u)) := by
  unfold Spec op
  rw [← unary_eq]
  exact op_slots r n e hv hx

theorem copy_eq (e : ℕ) (hx : Spec X u) :
    Spec (op true false e clear X) (autoRef false e u) := by
  simpa [updateRef] using
    op_eq (Z := clear) (v := 0) true false e (by simp) hx

theorem minus_eq (hz : Spec Z v) (hx : Spec X u) :
    Spec (op false true 0 Z X) (v-u) := by
  simpa [updateRef,autoRef] using
    op_eq false true 0 (fun _ => hz) hx

theorem mac_eq (r n : Bool) (e : ℕ) (hk : k ≤ 295)
    (hv : r = false → Spec Z v) (hx : Family X A) (hy : Family Y B) :
    Spec (mac r n e k Z X Y) (updateRef false r n v
      (∑ j, negacyclicMul (autoRef false e (A j)) (B j))) := by
  unfold Spec mac
  rw [← kernel_eq]
  exact mul_slots (p := 0) (big := false) (x := X) (y := Y) (old := Z) (C := v) (sx := 0) (sy := 0) (A := A) (B := B) r n e hk hv
    (fun j => by simpa only [operand,Nat.zero_mul,zero_add] using hx j)
    (fun j => by simpa only [operand,Nat.zero_mul,zero_add] using hy j)

theorem product (hk : k ≤ 295) (hx : Family X A) (hy : Family Y B) :
    Spec (mac true false 0 k clear X Y) (∑ j, negacyclicMul (A j) (B j)) := by
  simpa [updateRef,autoRef] using
    mac_eq (Z := clear) (v := 0) true false 0 hk (by simp) hx hy

theorem subtract (hk : k ≤ 295) (hv : Spec Z v) (hx : Family X A) (hy : Family Y B) :
    Spec (mac false true 0 k Z X Y) (v - ∑ j, negacyclicMul (A j) (B j)) := by
  simpa [updateRef,autoRef] using
    mac_eq false true 0 hk (fun _ => hv) hx hy

def allZero (m n : ℕ) (f : Fin m → Fin n → ℕ) : Bool :=
  decide (∀ t i, f t i = 0)

theorem allZero_eq {m n : ℕ} (f : Fin m → Fin n → ℕ) :
    allZero m n f = true ↔ ∀ t i, f t i = 0 := decide_eq_true_iff

def empty (X : Memory) : Bool := allZero 15 N fun t i => X (offset false 0 t i)

theorem empty_of_zero (hx : Spec X 0) : empty X = true := by
  rw [empty,allZero_eq]
  intro t i
  exact Spectrum.atWord (big := false) (p := 0) (A := 0) (X := X) (Y := clear)
    hx clear_eq (t := t.val) (i := i.val) t.isLt i.isLt

def projected (K : PK calendar) :=
  twoPass false false (projectTile none 1 (raw true (K.1 0)))

theorem projected_eq (K : PK calendar) :
    Family (projected K) (fun j => down calendar (K.1 0 j)) :=
  fun j => (raw_eq true (K.1 0) j).downBatch.launch

def combine (x : Column calendar) : Fin calendar.mB → Compact.R calendar :=
  Fin.addCases x.1 x.2

def signedRow (x : AnchorInt) (r : Fin calendar.mB) : Fin calendar.n → ℤ :=
  Fin.addCases (motive := fun _ : Fin (calendar.mBar+calendar.tau) => Fin calendar.n → ℤ)
    (fun i k => x (.inl i,k)) (fun i k => x (.inr i,k)) r

def encoded (x : AnchorInt) :=
  twoPass false false (allocated false (fun j : Fin calendar.mB => fun m => smallSigned m (signedRow x j)))

theorem signedRow_eq (x : AnchorInt) (r : Fin calendar.mB) (i : Fin calendar.n) :
    combine (encodeAnchor x) r i = (signedRow x r i : ZMod calendar.q) := by
  refine Fin.addCases (motive := fun r : Fin (calendar.mBar+calendar.tau) =>
    combine (encodeAnchor x) r i = (signedRow x r i : ZMod calendar.q)) ?_ ?_ r
  · intro j
    simp only [combine,signedRow,Fin.addCases_left];rfl
  · intro j
    simp only [combine,signedRow,Fin.addCases_right];rfl

theorem encoded_eq {x : AnchorInt} (hx : ∀ i, |x i| < 2^63) :
    Family (encoded x) (combine (encodeAnchor x)) := by
  intro j
  apply Enc.launch
  apply allocated_eq (i := j) (b := fun j m => smallSigned m (signedRow x j))
  refine Fin.addCases (motive := fun j : Fin (calendar.mBar+calendar.tau) =>
    Enc false (fun m => smallSigned m (signedRow x j)) (combine (encodeAnchor x) j)) ?_ ?_ j
  · intro r
    simp only [signedRow,combine,Fin.addCases_left]
    exact signed_anchor hx (.inl r)
  · intro r
    simp only [signedRow,combine,Fin.addCases_right]
    exact signed_anchor hx (.inr r)

#print axioms mac_eq
#print axioms encoded_eq
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

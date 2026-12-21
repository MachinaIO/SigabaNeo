import PE.ExpLUT.Practical.Reliability.CalendarSlots

/-! Polynomial strides, signed batches and pointwise proofs for ordered kernel loops. -/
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
set_option maxRecDepth 3400

/-- Every update must preserve the relation at the current accumulator.
This covers the iterator in index order without assuming that word
addition is associative. -/
theorem accumulate {α β ι : Type} [AddCommMonoid β] (P : α → β → Prop)
    (step : α → ι → α) (term : ι → β)
    (next : ∀ z x, P z x → ∀ i, P (step z i) (x+term i))
    (l : List ι) (z : α) (x : β) (h : P z x) :
    P (l.foldl step z) (x+(l.map term).sum) := by
  induction l generalizing z x with
  | nil => simpa
  | cons i l ih =>
    rw [List.foldl_cons,List.map_cons,List.sum_cons,← add_assoc]
    exact ih _ _ (next z x h i)

theorem sequential {α β : Type} [AddCommMonoid β] {k : ℕ} (P : α → β → Prop)
    (step : α → Fin k → α) (term : Fin k → β)
    (next : ∀ z x, P z x → ∀ i, P (step z i) (x+term i))
    (z : α) (x : β) (h : P z x) :
    P ((List.finRange k).foldl step z) (x+∑ i, term i) := by
  rw [← List.sum_ofFn, List.ofFn_eq_map]
  exact accumulate P step term next _ z x h

def Given (big : Bool) (X : Memory) (a : ℕ) (v : Model big) :=
  Spectrum big (PackedRing.read big X a) v

/-- One polynomial repeated on the left, one right factor per output. -/
def encrypt (big neg : Bool) (old x y : Memory) :=
  kernelWord big false neg 0 1 0 1 old x y

theorem encrypt_eq {big : Bool} {p : ℕ} {Z X Y : Memory} {v x y : Model big}
    (neg : Bool) (hz : Given big Z p v) (hx : Given big X 0 x) (hy : Given big Y p y) :
    Given big (encrypt big neg Z X Y) p
      (if neg then v - negacyclicMul x y else v + negacyclicMul x y) := by
  have he := mul_slots (big := big) (p := p) (k := 1) (sx := 0) (sy := 1)
    (old := Z) (x := X) (y := Y) (A := fun _ => x) (B := fun _ => y) (C := v)
    false neg 0 (by decide) (fun _ => hz)
    (fun j => by simp only [operand,mul_zero,Fin.val_eq_zero,add_zero];exact hx)
    (fun j => by simp only [operand,mul_one,Fin.val_eq_zero,add_zero];exact hy)
  rw [kernel_eq] at he
  unfold Given encrypt
  simpa [updateRef,autoRef,Fin.sum_univ_one] using he

def signedBatch {k : ℕ} (big : Bool) (x : Fin k → IP) :=
  twoPass big false (allocated big (fun j m => smallSigned m (x j)))

theorem signedBatch_eq {k : ℕ} (big : Bool) (x : Fin k → IP) (i : Fin k)
    (hx : ∀ r, |x i r| < 2^63) :
    Given big (signedBatch big x) i (fun r => (x i r : ZMod (modulus big))) := by
  apply Enc.launch
  apply allocated_eq (i := i) (b := fun j m => smallSigned m (x j))
  intro m hm r
  have hb := abs_lt.mp (hx r)
  simp only [smallSigned,Function.comp_apply,dite_eq_left r.isLt,Fin.eta,map_intCast]
  exact signed_rep (valid hm) ⟨hb.1.le,hb.2⟩

def shift (big : Bool) (p : ℕ) (X : Memory) : Memory := fun a => X (p * span big + a)

theorem shift_eq {big : Bool} {X : Memory} {p : ℕ} {v : Model big} (h : Given big X p v) :
    Given big (shift big p X) 0 v := by
  intro m hm i
  have he := h m hm i
  have ha : p * span big + offset big 0 (PackedRing.index big m) i =
      offset big p (PackedRing.index big m) i := by unfold span PackedRing.offset;ring
  simp only [PackedRing.read,shift,ha]
  exact he

#print axioms sequential
#print axioms encrypt_eq
#print axioms signedBatch_eq
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

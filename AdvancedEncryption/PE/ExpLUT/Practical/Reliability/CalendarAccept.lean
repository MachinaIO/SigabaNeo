import PE.ExpLUT.Practical.Reliability.CalendarDistance

/-! Masked positions, envelope recovery and the multiply-high rejection predicate for an actual bin. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Lookup
open IntegerTable

theorem loop_congr (n : ℕ) {f g : ℕ → Pair} (he : ∀ i ≤ n, f i = g i)
    (r : Pair) (t a b : ℕ) : loop n f r t a b = loop n g r t a b := by
  induction t generalizing a b with
  | zero => rfl
  | succ t ih =>
    rw [loop,loop]
    dsimp only
    by_cases h : middle a b < n
    · rw [he _ h,ih,ih]
    · simp only [h,↓reduceIte]

def shiftMask (w v : UInt64) := v &&& (w-1)
def offset (w : UInt64) (k : ℕ) (v : UInt64) := advance w k + shiftMask w v

variable (A : Parameters)

abbrev width := UInt64.ofNat (2^shift A)

theorem asNat (h : Sized A) : (width A).toNat = 2^shift A :=
  Nat.mod_eq_of_lt (by have := width_bound A h; omega)

theorem unit_step (h : Sized A) : width A = 1 ↔ shift A = 0 := by
  rw [← UInt64.toNat_inj, asNat A h]
  change 2^shift A = 1 ↔ _
  simp

theorem masked (h : Sized A) (v : UInt64) :
    (shiftMask (width A) v).toNat = v.toNat % 2^shift A := by
  have hl : (1:UInt64) ≤ width A := by
    rw [UInt64.le_iff_toNat_le,asNat A h]
    change 1 ≤ _
    exact Nat.one_le_pow _ _ (by decide)
  rw [shiftMask,UInt64.toNat_and,UInt64.toNat_sub_of_le _ _ hl,asNat A h,
    UInt64.toNat_one,Nat.and_two_pow_sub_one_eq_mod]

theorem offset_eq (h : Sized A) (v : UInt64) {k : ℕ} (hk : k < count A) :
    (offset (width A) k v).toNat = k/2*2^shift A + v.toNat % 2^shift A ∧
    (offset (width A) k v).toNat < 2^61 := by
  have ht := offset_bound A h hk (Nat.mod_lt v.toNat (show 0 < 2^shift A by positivity))
  rw [offset,UInt64.toNat_add,masked A h,advance_eq A h hk,Nat.mod_eq_of_lt (by omega)]
  exact ⟨rfl,ht⟩

def gap (buf : ℕ → Pair) (k : ℕ) :=
  (buf (k+1)).lo - if k = 0 then 0 else (buf k).lo

def decidePoint (w : UInt64) (buf : ℕ → Pair) (k : ℕ) (v c : UInt64) : Option ℤ :=
  let off := (offset w k v).toNat
  let accept := w = 1 ∨ Uniform.high (gap buf k) c < mass A (distance A k off)
  if accept then some (point A k off) else none

theorem gap_eq (h : Sized A) (a : Valid A) {k : ℕ} (hk : k < count A) :
    (gap (generate A (width A)) k).toNat = bin A k := by
  rw [gap,generate_eq A h hk,generate_eq A h hk.le]
  exact envelope_eq A a hk

theorem decision (h : Sized A) (a : Valid A) {k : ℕ} (hk : k < count A) (v c : UInt64) :
    decidePoint A (width A) (generate A (width A)) k v c =
      let x := point A k (k/2*2^shift A + v.toNat % 2^shift A)
      if shift A = 0 ∨ bin A k * c.toNat / 2^64 < weight A x then some x else none := by
  simp only [decidePoint,unit_step A h,UInt64.lt_iff_toNat_lt,Uniform.high_eq,
    gap_eq A h a hk,(offset_eq A h v hk).1,distance_mass]

#print axioms decision
#print axioms offset_eq
end Lookup

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

import PE.ExpLUT.Practical.Reliability.CalendarMass
import PE.ExpLUT.Practical.Reliability.CalendarWidth
import PE.ExpLUT.Practical.Reliability.CalendarFind

/-! Integer scaling, bounded offsets, signed centers and prefix construction for CDT initialization. -/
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

variable (A : Parameters)

/-- Decode the signed integer part exactly as the sign-magnitude kernel. -/
def base : ℤ :=
  let a := A.center.natAbs
  if A.center < 0 then -↑(a/unit) - if a%unit = 0 then 0 else 1 else ↑(a/unit)

theorem base_eq : base A = A.center / unit := by
  unfold base unit
  dsimp only
  split_ifs <;> omega

def delta (k : ℕ) : ℕ :=
  let d := (A.center - base A * unit).toNat
  if k%2 = 0 then d else unit-d

def point (k off : ℕ) := base A + if k%2 = 0 then -(off:ℤ) else 1+(off:ℤ)

def numerator (k off : ℕ) := delta A k + off*unit
def distance (k off : ℕ) := numerator A k off * (unit^2/A.sigma) / unit

theorem numerator_eq (k off : ℕ) :
    numerator A k off = (point A k off * unit - A.center).natAbs := by
  simp only [numerator,delta,point,base_eq,unit]
  split <;> omega

theorem distance_mass (k off : ℕ) :
    (mass A (distance A k off)).toNat = weight A (point A k off) := by
  rw [distance,numerator_eq]
  exact pointMass_eq _ _

theorem position_bounds (h : Sized A) (k : ℕ) {off : ℕ} (ho : off < 2^61) :
    (base A).natAbs ≤ 2^60 ∧ (point A k off).natAbs < 2^62 ∧
    numerator A k off < 2^128 ∧ unit^2/A.sigma ≤ unit ∧ distance A k off < 2^128 := by
  have hc := h.center
  have hn : numerator A k off < 2^128 := by
    simp only [numerator,delta,base_eq,unit]
    split <;> omega
  have hi : unit^2/A.sigma ≤ unit := by
    refine Nat.div_le_of_le_mul ?_
    rw [pow_two]
    exact Nat.mul_le_mul_right _ h.lower
  refine ⟨?_,?_,hn,hi,?_⟩
  · rw [base_eq]; unfold unit at *; omega
  · rw [point,base_eq]; unfold unit at *; split <;> omega
  · rw [distance,Nat.div_lt_iff_lt_mul (show 0 < unit by decide)]
    exact lt_of_le_of_lt (Nat.mul_le_mul_left _ hi)
      (Nat.mul_lt_mul_of_pos_right hn (by decide))

def advance (w : UInt64) (k : ℕ) := UInt64.ofNat (k/2) * w

theorem offset_bound (h : Sized A) {k : ℕ} (hk : k < count A) {b : ℕ}
    (hb : b < 2^shift A) : k/2 * 2^shift A + b < 2^61 := by
  have hc := capacity A
  have hs := width_bound A h
  have ht := Nat.mul_le_mul_right (2^shift A) (show k/2 ≤ 95 by omega)
  omega

theorem advance_eq (h : Sized A) {k : ℕ} (hk : k < count A) :
    (advance (UInt64.ofNat (2^shift A)) k).toNat = k/2 * 2^shift A := by
  have hx := offset_bound A h hk (show 0 < 2^shift A by positivity)
  have hs := width_bound A h
  have hc := capacity A
  rw [advance, UInt64.toNat_mul,UInt64.toNat_ofNat',UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show k/2 < 2^64 by omega),
    Nat.mod_eq_of_lt (show 2^shift A < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]

def generate (w : UInt64) : ℕ → Pair
  | 0 => ⟨0,0⟩
  | i+1 => (generate w i).add ⟨0,mass A (distance A i (advance w i).toNat)⟩

theorem bin_eq {k : ℕ} (hk : k < count A) :
    bin A k = weight A (point A k (k/2*2^shift A)) := by
  have hh : (k:ℤ) ≠ 2 * (half A:ℤ) := by unfold count at hk; omega
  rw [bin]
  rw [ite_eq_right hh,point,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,
    show (↑(k/2:ℕ):ℤ) = (k:ℤ)/2 by omega]
  rw [base_eq]
  apply congrArg
  simp only [show ((k:ℤ)%2 = 0) ↔ (k%2 = 0) by omega]
  split <;> ring

theorem generate_eq (h : Sized A) {n : ℕ} (hn : n ≤ count A) :
    generate A (UInt64.ofNat (2^shift A)) n = scan A n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [generate,scan,ih (by omega),advance_eq A h hn]
    have he : mass A (distance A n (n/2 * 2^shift A)) = UInt64.ofNat (bin A n) := by
      rw [← UInt64.toNat_inj, distance_mass,UInt64.toNat_ofNat',Nat.mod_eq_of_lt (bin_lt _ _),bin_eq A hn]
    rw [he]

theorem init (h : Sized A) (v : Valid A) :
    ∃ w, blockWidth A = some w ∧ (physicalCount A w).toNat = count A ∧
      (∀ n ≤ count A, generate A w n = scan A n) ∧ 0 < (generate A w (count A)).value := by
  refine ⟨_,width_eq A h,count_eq A h,fun _ hn => generate_eq A h hn,?_⟩
  rw [generate_eq A h le_rfl]
  exact nonempty A v

#print axioms init
#print axioms position_bounds
end Lookup

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

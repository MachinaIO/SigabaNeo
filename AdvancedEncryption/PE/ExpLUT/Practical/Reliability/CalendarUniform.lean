import PE.ExpLUT.Practical.Reliability.CalendarStore

/-! Reduction with a high word and a single correction as used by IndexedUniform and IndexedSecret. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Uniform

/-- The supported moduli permit 32-bit output and a one-word rejection limit. -/
def Good (m : ℕ) := 0 < m ∧ m < 2^31 ∧ 2^64 % m ≠ 0
instance (m : ℕ) : Decidable (Good m) := by unfold Good; infer_instance

theorem calendar_moduli :
    ∀ m ∈ calendar.qPrimes ++ calendar.pPrimes, Good m := by decide +kernel

def top : UInt64 := ~~~(0 : UInt64)
def reciprocal (m : UInt64) := top / m
def rest (m : UInt64) := top % m + 1
def high (x y : UInt64) := UInt64.ofNat (x.toNat*y.toNat / 2^64)
def reduce (x m : UInt64) := if m ≤ x then x-m else x
def residue (x m : UInt64) := reduce (x - high x (reciprocal m)*m) m

def attempt (x m : UInt64) : Option UInt32 :=
  if x < rest m then none else some (residue x m).toUInt32

def secret (x : UInt64) : Option ℤ :=
  if x = 0 then none else some (((x%3).toNat : ℤ) - 1)

theorem top_value : top.toNat = 2^64-1 := by decide +kernel

theorem high_eq (x y : UInt64) : (high x y).toNat = x.toNat*y.toNat / 2^64 := by
  have h : x.toNat*y.toNat < 2^64 * 2^64 :=
    Nat.mul_lt_mul_of_lt_of_lt x.toNat_lt y.toNat_lt
  exact Nat.mod_eq_of_lt ((Nat.div_lt_iff_lt_mul (by decide : 0 < 2^64)).mpr h)

theorem constants {m : UInt64} (hm : Good m.toNat) :
    (reciprocal m).toNat = 2^64/m.toNat ∧
    (rest m).toNat = 2^64%m.toNat := by
  have hr := Nat.mod_lt (2^64-1) hm.1
  have he : 2^64 = (2^64-1)%m.toNat + 1 + m.toNat*((2^64-1)/m.toNat) := by
    have := Nat.mod_add_div (2^64-1) m.toNat
    omega
  have hlt : (2^64-1)%m.toNat + 1 < m.toNat := by
    by_contra hh
    have heq : (2^64-1)%m.toNat + 1 = m.toNat := by omega
    apply hm.2.2
    exact Nat.mod_eq_zero_of_dvd ⟨1+(2^64-1)/m.toNat, by rw [Nat.mul_add,Nat.mul_one]; omega⟩
  have ht := hm.2.1
  constructor
  · rw [reciprocal,UInt64.toNat_div,top_value]
    symm
    apply Nat.div_eq_of_lt_le
    · rw [Nat.mul_comm]
      omega
    · rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ m.toNat]
      omega
  · rw [rest,UInt64.toNat_add,UInt64.toNat_mod,top_value]
    rw [show (1:UInt64).toNat = 1 by rfl, Nat.mod_eq_of_lt (show (2^64-1)%m.toNat + 1 < 2^64 by omega)]
    conv => rhs; lhs; rw [he]
    rw [Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt hlt]

/-- One high multiplication cannot underestimate the quotient by two.
The product subtracted from the input fits without unsigned wrap. -/
theorem bounds {x m : ℕ} (hx : x < 2^64) (hm : 0 < m) :
    x*(2^64/m)/2^64*m ≤ x ∧ x < x*(2^64/m)/2^64*m + 2*m := by
  let g := 2^64/m
  let h := x*g/2^64
  have hmlo : m*g ≤ 2^64 := Nat.mul_div_le _ _
  have hmhi : 2^64 < m*g + m := by
    have := Nat.mod_add_div (2^64) m
    have := Nat.mod_lt (2^64) hm
    unfold g
    omega
  have hlo : 2^64*h ≤ x*g := Nat.mul_div_le _ _
  have hhi : x*g < 2^64*h + 2^64 := by
    have := Nat.mod_add_div (x*g) (2^64)
    have := Nat.mod_lt (x*g) (show 0 < 2^64 by decide)
    unfold h
    omega
  change h*m ≤ x ∧ x < h*m + 2*m
  constructor
  · have hl := Nat.mul_le_mul_right m hlo
    have hu := Nat.mul_le_mul_left x hmlo
    nlinarith only [hl, hu]
  · have hl := Nat.mul_le_mul_left x hmhi.le
    have hu := Nat.mul_lt_mul_of_pos_right hhi hm
    have ha := Nat.mul_lt_mul_of_pos_right hx hm
    nlinarith only [hl, hu, ha]

theorem residue_eq (x m : UInt64) (hm : Good m.toNat) :
    (residue x m).toNat = x.toNat % m.toNat := by
  let h := high x (reciprocal m)
  have hb : h.toNat*m.toNat ≤ x.toNat ∧ x.toNat < h.toNat*m.toNat + 2*m.toNat := by
    rw [show h.toNat = x.toNat*(2^64/m.toNat)/2^64 by rw [high_eq,(constants hm).1]]
    exact bounds x.toNat_lt hm.1
  have hp : (h*m).toNat = h.toNat*m.toNat := by
    rw [UInt64.toNat_mul, Nat.mod_eq_of_lt (lt_of_le_of_lt hb.1 x.toNat_lt)]
  have hs : (x-h*m).toNat = x.toNat-h.toNat*m.toNat := by
    rw [UInt64.toNat_sub_of_le _ _ (UInt64.le_iff_toNat_le.mpr (hp.trans_le hb.1)), hp]
  have he : x.toNat % m.toNat = (x-h*m).toNat % m.toNat := by
    conv => lhs; lhs; rw [show x.toNat = (x-h*m).toNat + h.toNat*m.toNat by omega]
    rw [Nat.add_mul_mod_self_right]
  change (reduce (x-h*m) m).toNat = _
  rw [he, reduce]
  split
  · rename_i hh
    rw [UInt64.toNat_sub_of_le _ _ hh, Nat.mod_eq_sub_mod (UInt64.le_iff_toNat_le.mp hh)]
    symm
    exact Nat.mod_eq_of_lt (by omega)
  · rename_i hh
    exact (Nat.mod_eq_of_lt (Nat.lt_of_not_le (mt UInt64.le_iff_toNat_le.mpr hh))).symm

theorem attempt_eq (x m : UInt64) (hm : Good m.toNat) :
    (attempt x m).map UInt32.toNat =
      if x.toNat < 2^64%m.toNat then none else some (x.toNat % m.toNat) := by
  simp only [attempt,UInt64.lt_iff_toNat_lt,(constants hm).2]
  split
  · rfl
  · simp only [Option.map_some, UInt64.toNat_toUInt32, residue_eq x m hm]
    have := Nat.mod_lt x.toNat hm.1
    have := hm.2.1
    rw [Nat.mod_eq_of_lt (show x.toNat % m.toNat < 2^32 by omega)]

def atWord (l : List Packet) (j i : ℕ) := assemble (List.ofFn (l[j+i]?.getD (fun _ => 0)))

theorem indexed (l : List Packet) (j : ℕ) (hj : j+128 ≤ l.length)
    (m : UInt64) (hm : Good m.toNat) :
    (List.range 128).findSome? (fun i => (attempt (atWord l j i) m).map UInt32.toNat) =
      bounded (tape l) (j*64) m.toNat := by
  rw [uniform_at _ _ _ hj]
  exact first_agree fun i _ => attempt_eq _ _ hm

theorem secret_eq (x : UInt64) : secret x =
    (if x.toNat < 2^64%3 then none else some (x.toNat%3)).map (fun a : ℕ => (a:ℤ)-1) := by
  have h : x = 0 ↔ x.toNat < 2^64%3 := by
    rw [← UInt64.toNat_inj]
    change x.toNat = 0 ↔ _
    omega
  simp only [secret,h]
  split
  · rfl
  · rw [UInt64.toNat_mod]; rfl

theorem map_first {α β γ : Type} (t : α → Option β) (f : β → γ) (l : List α) :
    l.findSome? (fun i => (t i).map f) = (l.findSome? t).map f := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    rw [List.findSome?_cons,List.findSome?_cons,ih]
    cases t a <;> rfl

theorem ternary (l : List Packet) (j : ℕ) (hj : j+128 ≤ l.length) :
    (List.range 128).findSome? (fun i => secret (atWord l j i)) =
      (bounded (tape l) (j*64) 3).map (fun a : ℕ => (a:ℤ)-1) := by
  rw [uniform_at _ _ _ hj]
  rw [← map_first]
  exact first_agree fun i _ => secret_eq _

#print axioms calendar_moduli
#print axioms indexed
#print axioms ternary
end Uniform

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

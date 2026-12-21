import PE.ExpLUT.Practical.Reliability.CalendarPrefix

/-! Derivation of dyadic width and physical count for all supported sigma words. -/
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

/-- Contract at entry of CDT::init for a pair of raw Q64.64 integers. -/
structure Sized (A : Parameters) : Prop where
  center : A.center.natAbs < 2^60*unit
  lower : unit ≤ A.sigma
  upper : A.sigma / unit < 2^54

variable (A : Parameters)

def twice (s : UInt64) := s*2

def grow (n : UInt64) : ℕ → UInt64 → Option UInt64
  | 0, s => if s ≤ n/2 then none else some s
  | t+1, s => if s ≤ n/2 then grow n t (twice s) else some s

theorem grow_eq {n : UInt64} (hp : 0 < n.toNat) (hb : n.toNat < 2^54)
    {u : UInt64} {k t : ℕ} (hs : u.toNat = 2^k) (hk : k ≤ Nat.log2 n.toNat)
    (ht : Nat.log2 n.toNat ≤ k+t) :
    grow n t u = some (UInt64.ofNat (2^Nat.log2 n.toNat)) := by
  have hn := Nat.log2_self_le hp.ne'
  have hx := Nat.lt_log2_self (n := n.toNat)
  have he {u : UInt64} {k : ℕ} (hs : u.toNat = 2^k) : u ≤ n/2 ↔ k < n.toNat.log2 := by
    rw [UInt64.le_iff_toNat_le,UInt64.toNat_div,hs]
    change 2^k ≤ n.toNat/2 ↔ _
    constructor
    · intro hl
      by_contra! h
      have hy := Nat.pow_le_pow_right (show 0 < 2 by decide) h
      rw [pow_succ] at hx
      omega
    · intro h
      have hy := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k+1 ≤ n.toNat.log2 from h)
      rw [pow_succ] at hy
      omega
  have exactLast {u : UInt64} {k : ℕ} (hs : u.toNat = 2^k) (hk : k ≤ n.toNat.log2)
      (h : ¬ u ≤ n/2) : u = UInt64.ofNat (2^n.toNat.log2) := by
    have hy := mt (he hs).mpr h
    rw [← UInt64.toNat_inj,hs,show k = n.toNat.log2 by omega,UInt64.toNat_ofNat']
    exact (Nat.mod_eq_of_lt (by omega)).symm
  induction t generalizing k u with
  | zero =>
    rw [grow]
    split
    · rename_i h; have := (he hs).mp h; omega
    · rename_i h; rw [exactLast hs hk h]
  | succ t ih =>
    rw [grow]
    split
    · rename_i h
      have hl := (he hs).mp h
      refine ih (k := k+1) ?_ hl (by omega)
      rw [twice,UInt64.toNat_mul,hs,pow_succ]
      change 2^k*2 % 2^64 = _
      have hz := Nat.pow_le_pow_right (show 0 < 2 by decide) (show k+1 ≤ n.toNat.log2 from hl)
      rw [pow_succ] at hz
      exact Nat.mod_eq_of_lt (by omega)
    · rename_i h; rw [exactLast hs hk h]

def blockWidth :=
  let n := UInt64.ofNat (A.sigma/unit)
  if 8 ≤ n then grow n 54 1 else some 1

theorem shift_le (h : Sized A) : shift A < 54 := by
  have := h.upper
  unfold shift
  split
  · decide
  · exact (Nat.log2_lt (by omega)).mpr this

theorem width_eq (h : Sized A) : blockWidth A = some (UInt64.ofNat (2^shift A)) := by
  let n := UInt64.ofNat (A.sigma/unit)
  have hh := h.upper
  have hn : n.toNat = A.sigma/unit := Nat.mod_eq_of_lt (by omega)
  unfold blockWidth shift
  dsimp only
  by_cases hx : A.sigma / unit < 8
  · have hl : ¬8 ≤ n := by rw [UInt64.le_iff_toNat_le,hn]; change ¬8 ≤ _; omega
    rw [ite_eq_right hl,ite_eq_left hx]; rfl
  · have hl : 8 ≤ n := by rw [UInt64.le_iff_toNat_le,hn]; change 8 ≤ _; omega
    rw [ite_eq_left hl,ite_eq_right hx]
    conv => rhs; rw [← hn]
    exact grow_eq (n := n) (u := 1) (t := 54) (by omega) (by omega) (k := 0) rfl (Nat.zero_le _)
      ((Nat.log2_lt (show n.toNat ≠ 0 by omega)).mpr (show n.toNat < 2^54 by omega)).le

theorem width_bound (h : Sized A) : 2^shift A < 2^54 :=
  Nat.pow_lt_pow_right (by decide) (shift_le A h)

def physicalCount (w : UInt64) :=
  if w = 1 then 24*(UInt64.ofNat (A.sigma/unit)+1) else 48

theorem count_eq (h : Sized A) :
    (physicalCount A (UInt64.ofNat (2^shift A))).toNat = count A := by
  have hn := h.upper
  have hb := width_bound A h
  simp only [physicalCount,← UInt64.toNat_inj,UInt64.toNat_ofNat',UInt64.toNat_one,
    Nat.mod_eq_of_lt (show 2^shift A < 2^64 by omega)]
  unfold count half shift
  by_cases hx : A.sigma / unit < 8
  · rw [ite_eq_left hx,ite_eq_left hx]
    norm_num [UInt64.toNat_mul,UInt64.toNat_add]
    omega
  · have hlog : 0 < Nat.log2 (A.sigma / unit) := by
      have hx' := Nat.lt_log2_self (n := A.sigma / unit)
      by_contra! he
      rw [show (A.sigma/unit).log2 = 0 by omega] at hx'
      omega
    simp [hx,hlog.ne']

#print axioms width_eq
#print axioms count_eq
end Lookup

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

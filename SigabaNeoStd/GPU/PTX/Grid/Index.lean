import SigabaNeoStd.GPU.PTX.Launch
import SigabaNeoStd.GPU.PTX.Instruction

namespace PtxSym.Grid
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T E : Type} {P : Prog T Nat Nat Loc Reg} {n : ℕ}

namespace Index

variable {Q : Prog Unit Nat Nat Loc Reg} {WL : Loc → Prop} {s : TState Reg}
  {C : List PInstr} {pc : ℕ} {ρ : SymRegs}

theorem wide (h : Abs s pc ρ) (hc : (Q.env default).code = C)
    {dst : Reg} {a b : Src Reg}
    (hi : C[pc]? = some (none, .alu (.mulWide 32 false) dst [a,b]))
    (x y : ℕ) (hx : x < 2^32) (hy : y < 2^32)
    (hxy : symSrcs ρ [a,b] = some [UInt64.ofNat x, UInt64.ofNat y]) :
    ∃ s', Reach Q WL s s' [] ∧ Abs s' (pc+1) ((dst,UInt64.ofNat (x*y))::ρ) := by
  refine h.op hc hi hxy rfl rfl _ ?_
  change ofInt 64 (product 32 false (UInt64.ofNat x).toNat (UInt64.ofNat y).toNat) = _
  rw [UInt64.toNat_ofNat', UInt64.toNat_ofNat', UInt64.toNat_ofNat',
    Nat.mod_eq_of_lt (show x < 2^64 by omega), Nat.mod_eq_of_lt (show y < 2^64 by omega)]
  unfold product
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy, ofInt]
  rw [show (2:ℤ)^64 = ((2^64 : ℕ) : ℤ) by norm_num, ← Int.natCast_mod, Int.toNat_natCast]

def quotOp (rem : Bool) (w : ℕ) : AluOp := if rem then .rem w false else .div w false
def quotient (rem : Bool) (x y : ℕ) := if rem then x % y else x / y

theorem divide (h : Abs s pc ρ) (hc : (Q.env default).code = C)
    (rem : Bool) (w : ℕ) {dst : Reg} {a b : Src Reg}
    (hi : C[pc]? = some (none, .alu (quotOp rem w) dst [a,b]))
    (x y : ℕ) (hw : w ≤ 64) (hx : x < 2^w) (hy : y < 2^w) (hp : 0 < y)
    (hxy : symSrcs ρ [a,b] = some [UInt64.ofNat x, UInt64.ofNat y]) :
    ∃ s', Reach Q WL s s' [] ∧ Abs s' (pc+1) ((dst,UInt64.ofNat (quotient rem x y))::ρ) := by
  have hw' := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have ex : (UInt64.ofNat x).toNat = x := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (hx.trans_le hw')]
  have ey : (UInt64.ofNat y).toNat = y := by rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (hy.trans_le hw')]
  refine h.op hc hi hxy (by cases rem <;> rfl) ?_ _ ?_
  · cases rem <;> simp [quotOp, AluOp.unspec, ey, Nat.mod_eq_of_lt hy, hp.ne']
  · have hq : quotient rem x y ≤ x := by
      cases rem
      · exact Nat.div_le_self x y
      · exact Nat.mod_le x y
    rw [UInt64.toNat_ofNat', Nat.mod_eq_of_lt (hq.trans_lt (hx.trans_le hw'))]
    cases rem <;> simp [quotOp, quotient, AluOp.apply, ex, ey, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]

/-- nvcc chooses its 32-bit shortcut precisely when both operands fit. -/
theorem high_mask (x y : UInt64) :
    ((x ||| y) &&& 18446744069414584320) = 0 ↔ x.toNat < 2^32 ∧ y.toNat < 2^32 := by
  rw [← UInt64.toNat_inj, UInt64.toNat_and, UInt64.toNat_or]
  set a := x.toNat ||| y.toNat
  have h64 : a < 2^64 := Nat.or_lt_two_pow x.toNat_lt y.toNat_lt
  have mask : (18446744069414584320 : UInt64).toNat ||| (2^32 - 1) = 2^64-1 := by decide
  have split : a &&& (18446744069414584320 : UInt64).toNat ||| a &&& (2^32-1) = a := by
    rw [← Nat.and_or_distrib_left, mask, Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt h64]
  constructor
  · intro h
    rw [h, show (0 : UInt64).toNat = 0 by rfl, Nat.zero_or,
      Nat.and_two_pow_sub_one_eq_mod] at split
    have ha := Nat.mod_lt a (by decide : 0 < 2^32)
    rw [split] at ha
    exact ⟨lt_of_le_of_lt Nat.left_le_or ha, lt_of_le_of_lt Nat.right_le_or ha⟩
  · rintro ⟨hx,hy⟩
    have ha : a < 2^32 := Nat.or_lt_two_pow hx hy
    have H : a &&& (2^32-1) = a := by
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt ha]
    rw [← H, Nat.and_assoc, show (2^32-1 : ℕ) &&& (18446744069414584320 : UInt64).toNat = 0 by decide,
      Nat.and_zero]
    rfl

end Index

end PtxSym.Grid

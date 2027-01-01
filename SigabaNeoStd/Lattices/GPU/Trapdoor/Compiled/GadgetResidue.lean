import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetOperands
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootSeed

/-!
# Signed reduction by either prime in the output loop

The first quotient rounds toward zero. The result plus the prime is
positive, so the second quotient can use a logical shift. The auxiliary
prime has a negative reciprocal in the signed high multiply and adds
the dividend back before the shift.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Residue
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

open Roots (modulus)
open LiftFix (lo)
open Distance (signed difference)

variable {d : ℤ}

def factor (aux : Bool) : ℕ := if aux then 10931403889498600535 else 4919131750545854593

def shift (aux : Bool) : ℕ := if aux then 30 else 29

def upper (aux : Bool) (x : ℕ) : ℕ :=
  let h := (AluOp.mulHi 64 true).apply [x,factor aux]
  if aux then (AluOp.add 64).apply [h,x] else h

def quotient (aux sg : Bool) (x : ℕ) : ℕ :=
  (AluOp.add 64).apply
    [(AluOp.shr 64 sg).apply [upper aux x,shift aux],
     (AluOp.shr 64 false).apply [upper aux x,63]]

def multiple (aux sg : Bool) (x : ℕ) :=
  (AluOp.mulLo 64).apply [quotient aux sg x,modulus aux]

def remainder (aux sg : Bool) (x : ℕ) :=
  (AluOp.sub 64).apply [x,multiple aux sg x]

def residue (aux : Bool) (x : ℕ) :=
  remainder aux false ((AluOp.add 64).apply [remainder aux true x,modulus aux])

def trunc (aux : Bool) (d : ℤ) :=
  if d < 0 then -((-d) / modulus aux) else d / modulus aux

def rem (aux : Bool) (d : ℤ) := d - trunc aux d * modulus aux

private theorem high (aux : Bool) (hd : -2^63 ≤ d ∧ d < 2^63) :
    upper aux (lo d) = lo (d * factor aux / 2^64) := by
  cases aux
  · exact Update.product_high hd (by decide)
  have neg : Lachesis.toInt 64 10931403889498600535 = -7515340184210951081 := by decide
  simp only [upper,factor,ite_true,AluOp.apply,Lachesis.product,signed hd,neg]
  have e : d * ((10931403889498600535 : ℕ) : ℤ) / 2^64 =
      d * -7515340184210951081 / 2^64 + d := by omega
  rw [e]
  exact Candidate.add_ofInt _ _

private theorem estimate (aux : Bool) (hd : -2^63 ≤ d ∧ d < 2^63) :
    let h := d * factor aux / 2^64
    (-2^63 ≤ h ∧ h < 2^63) ∧ (0 ≤ d → 0 ≤ h) ∧
      h / 2^shift aux + (if h < 0 then 1 else 0) = trunc aux d := by
  cases aux <;> simp only [factor,shift,trunc,modulus,Bool.false_eq_true,ite_false,
    ite_true,Nat.cast_ofNat] <;> split_ifs <;> omega

theorem quotient_eq (aux sg : Bool) (hd : -2^63 ≤ d ∧ d < 2^63) (pos : sg = false → 0 ≤ d) :
    quotient aux sg (lo d) = lo (trunc aux d) := by
  let h := d * factor aux / 2^64
  have ⟨bound,nonneg,eq⟩ := estimate aux hd
  have sign : (AluOp.shr 64 false).apply [lo h,63] = if h < 0 then 1 else 0 := by
    change (lo h % 2^64) >>> 63 = _
    rw [Nat.shiftRight_eq_div_pow]
    unfold lo ofInt
    change -2^63 ≤ h ∧ h < 2^63 at bound
    split <;> omega
  have shr : (AluOp.shr 64 sg).apply [lo h,shift aux] = lo (h / 2^shift aux) := by
    cases sg
    · have hp : 0 ≤ h := nonneg (pos rfl)
      change -2^63 ≤ h ∧ h < 2^63 at bound
      cases aux <;> simp only [AluOp.apply,Bool.false_eq_true,ite_false,shift,ite_true,
        Nat.shiftRight_eq_div_pow,lo,ofInt,show (29 % 2^32).min 64 = 29 by decide,
        show (30 % 2^32).min 64 = 30 by decide] <;> omega
    · have e : Lachesis.toInt 64 (lo h) = h := signed bound
      cases aux <;> simp only [AluOp.apply,ite_true,e,shift,Bool.false_eq_true,ite_false] <;> rfl
  rw [quotient,high aux hd,shr,sign,← eq]
  change (lo (h / 2^shift aux) + (if h < 0 then 1 else 0)) % 2^64 =
    lo (h / 2^shift aux + (if h < 0 then 1 else 0))
  unfold lo ofInt
  split <;> omega

theorem multiple_eq (aux sg : Bool) (hd : -2^63 ≤ d ∧ d < 2^63) (pos : sg = false → 0 ≤ d) :
    multiple aux sg (lo d) = lo (trunc aux d * modulus aux) := by
  rw [multiple,quotient_eq aux sg hd pos,Update.mul_low]

theorem remainder_eq (aux sg : Bool) (hd : -2^63 ≤ d ∧ d < 2^63) (pos : sg = false → 0 ≤ d) :
    remainder aux sg (lo d) = lo (rem aux d) := by
  rw [remainder,multiple_eq aux sg hd pos,difference,rem]

theorem rem_lt (aux : Bool) (d : ℤ) : -(modulus aux : ℤ) < rem aux d ∧ rem aux d < modulus aux := by
  cases aux <;> simp only [rem,trunc,modulus,ite_true,Bool.false_eq_true,ite_false,
    Nat.cast_ofNat] <;> split <;> omega

theorem positive (aux : Bool) (hd : 0 ≤ d ∧ d < 2^63) :
    remainder aux false (lo d) = (d % modulus aux).toNat := by
  rw [remainder_eq aux false (by omega) (fun _ => hd.1),rem,trunc,ite_eq_right (not_lt.mpr hd.1)]
  cases aux <;> simp only [modulus,ite_true,Bool.false_eq_true,ite_false,Nat.cast_ofNat,
    lo,ofInt] <;> omega

theorem residue_eq (aux : Bool) (hd : -2^63 ≤ d ∧ d < 2^63) :
    residue aux (lo d) = (d % modulus aux).toNat := by
  have range := rem_lt aux d
  have lim : modulus aux < 2^31 := by cases aux <;> decide
  have add : (AluOp.add 64).apply [lo (rem aux d),modulus aux] = lo (rem aux d+modulus aux) := by
    simp only [AluOp.apply,lo,ofInt]
    omega
  rw [residue,remainder_eq aux true hd (by simp),add,positive aux (by omega)]
  simp [rem,Int.sub_emod]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Residue

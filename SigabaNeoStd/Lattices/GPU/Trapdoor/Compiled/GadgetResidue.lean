import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Plane
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Signed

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

open Plane (prime)

variable {d : ℤ}

private def lo (x : ℤ) := ofInt 64 x

private theorem signed (hd : -2^63 ≤ d ∧ d < 2^63) : Lachesis.toInt 64 (lo d) = d := by
  unfold Lachesis.toInt lo ofInt
  split <;> omega

private theorem difference (a b : ℤ) :
    (AluOp.sub 64).apply [lo a,lo b] = lo (a-b) := by
  change ofInt 64 ((lo a:ℤ)-lo b) = _
  unfold lo ofInt
  omega

private theorem product_high {x : ℤ} {D : ℕ} (hx : -2^63 ≤ x ∧ x < 2^63) (hD : D < 2^63) :
    (AluOp.mulHi 64 true).apply [lo x,D] = lo (x * D / 2^64) := by
  have d : Lachesis.toInt 64 D = D := by
    unfold Lachesis.toInt
    split <;> omega
  simp only [AluOp.apply,Lachesis.product,ite_true,signed hx,d]
  rfl

private theorem cast_lo (x : ℤ) : (lo x : ℤ) = x % 2^64 := by unfold lo ofInt; omega

private theorem mul_low (x : ℤ) (a : ℕ) : (AluOp.mulLo 64).apply [lo x,a] = lo (x*a) := by
  change lo x * a % 2^64 = _
  apply Int.ofNat_inj.mp
  rw [Int.natCast_mod,Int.natCast_mul,cast_lo,cast_lo]
  change (x % 2^64 * (a:ℤ)) % 2^64 = (x * (a:ℤ)) % 2^64
  rw [Int.mul_emod,Int.emod_emod,← Int.mul_emod]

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
  (AluOp.mulLo 64).apply [quotient aux sg x,prime aux]

def remainder (aux sg : Bool) (x : ℕ) :=
  (AluOp.sub 64).apply [x,multiple aux sg x]

def residue (aux : Bool) (x : ℕ) :=
  remainder aux false ((AluOp.add 64).apply [remainder aux true x,prime aux])

def trunc (aux : Bool) (d : ℤ) :=
  if d < 0 then -((-d) / prime aux) else d / prime aux

def rem (aux : Bool) (d : ℤ) := d - trunc aux d * prime aux

private theorem high (aux : Bool) (hd : -2^63 ≤ d ∧ d < 2^63) :
    upper aux (lo d) = lo (d * factor aux / 2^64) := by
  cases aux
  · exact product_high hd (by decide)
  have neg : Lachesis.toInt 64 10931403889498600535 = -7515340184210951081 := by decide
  simp only [upper,factor,ite_true,AluOp.apply,Lachesis.product,signed hd,neg]
  have e : d * ((10931403889498600535 : ℕ) : ℤ) / 2^64 =
      d * -7515340184210951081 / 2^64 + d := by omega
  rw [e]
  unfold lo ofInt
  omega

private theorem estimate (aux : Bool) (hd : -2^63 ≤ d ∧ d < 2^63) :
    let h := d * factor aux / 2^64
    (-2^63 ≤ h ∧ h < 2^63) ∧ (0 ≤ d → 0 ≤ h) ∧
      h / 2^shift aux + (if h < 0 then 1 else 0) = trunc aux d := by
  cases aux <;> simp only [factor,shift,trunc,prime,Bool.false_eq_true,ite_false,
    ite_true,Nat.cast_ofNat] <;> split_ifs <;> omega

private theorem quotient_eq (aux sg : Bool) (hd : -2^63 ≤ d ∧ d < 2^63) (pos : sg = false → 0 ≤ d) :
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

private theorem multiple_eq (aux sg : Bool) (hd : -2^63 ≤ d ∧ d < 2^63) (pos : sg = false → 0 ≤ d) :
    multiple aux sg (lo d) = lo (trunc aux d * prime aux) := by
  rw [multiple,quotient_eq aux sg hd pos,mul_low]

private theorem remainder_eq (aux sg : Bool) (hd : -2^63 ≤ d ∧ d < 2^63) (pos : sg = false → 0 ≤ d) :
    remainder aux sg (lo d) = lo (rem aux d) := by
  rw [remainder,multiple_eq aux sg hd pos,difference,rem]

private theorem rem_lt (aux : Bool) (d : ℤ) : -(prime aux : ℤ) < rem aux d ∧ rem aux d < prime aux := by
  cases aux <;> simp only [rem,trunc,prime,ite_true,Bool.false_eq_true,ite_false,
    Nat.cast_ofNat] <;> split <;> omega

private theorem positive (aux : Bool) (hd : 0 ≤ d ∧ d < 2^63) :
    remainder aux false (lo d) = (d % prime aux).toNat := by
  rw [remainder_eq aux false (by omega) (fun _ => hd.1),rem,trunc,ite_eq_right (not_lt.mpr hd.1)]
  cases aux <;> simp only [prime,ite_true,Bool.false_eq_true,ite_false,Nat.cast_ofNat,
    lo,ofInt] <;> omega

private theorem residue_eq (aux : Bool) (hd : -2^63 ≤ d ∧ d < 2^63) :
    residue aux (lo d) = (d % prime aux).toNat := by
  have range := rem_lt aux d
  have lim : prime aux < 2^31 := by cases aux <;> decide
  have add : (AluOp.add 64).apply [lo (rem aux d),prime aux] = lo (rem aux d+prime aux) := by
    simp only [AluOp.apply,lo,ofInt]
    omega
  rw [residue,remainder_eq aux true hd (by simp),add,positive aux (by omega)]
  simp [rem,Int.sub_emod]

/-- Interpret the signed digit without excluding either endpoint. -/
theorem correct {x : ℕ} (a : Bool) (hx : x < 2^64) :
    residue a x = Signed.residue (prime a) x := by
  have h : -2^63 ≤ Lachesis.toInt 64 x ∧ Lachesis.toInt 64 x < 2^63 := by
    unfold Lachesis.toInt
    split <;> omega
  have e : lo (Lachesis.toInt 64 x) = x := by
    unfold Lachesis.toInt lo ofInt
    split <;> omega
  rw [Signed.residue_eq hx (by cases a <;> decide)]
  exact (congrArg (residue a) e.symm).trans (residue_eq a h)

theorem fits {x : ℕ} (a : Bool) (hx : x < 2^64) :
    Signed.residue (prime a) x < 2^32 := by
  rw [Signed.residue_eq hx (by cases a <;> decide)]
  have e := Int.emod_lt_of_pos (Lachesis.toInt 64 x) (show 0 < (prime a:ℤ) by cases a <;> decide)
  have : prime a < 2^32 := by cases a <;> decide
  omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Residue

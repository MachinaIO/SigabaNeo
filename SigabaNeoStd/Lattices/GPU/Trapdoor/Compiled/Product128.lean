import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Scratch
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Status
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordSteps

/-!
# Signed 128-bit products in the squared norm and dot-product entry points
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open PtxSym.Block.Warp

theorem lo_lt (a : ℤ) : lo a < 2^64 := by unfold lo;omega
theorem hi_lt (a : ℤ) : hi a < 2^64 := lo_lt _

theorem word_lo (a : ℤ) : (u (lo a)).toNat = lo a := toNat_ofNat_lt (lo_lt a)
theorem word_hi (a : ℤ) : (u (hi a)).toNat = hi a := toNat_ofNat_lt (hi_lt a)
theorem signed_lo {a : ℤ} (ha : |a| < 2^63) : Lachesis.toInt 64 (lo a) = a := by
  rw [abs_lt] at ha
  unfold Lachesis.toInt lo
  split <;> omega

theorem product_lo (a b : ℤ) : u (lo a) * u (lo b) = u (lo (a*b)) := by
  rw [← UInt64.ofNat_mul]
  apply UInt64.toNat_inj.mp
  rw [UInt64.toNat_ofNat',word_lo]
  unfold lo
  apply Int.ofNat_inj.mp
  rw [Int.natCast_emod,Int.natCast_mul,Int.toNat_of_nonneg (by omega),
    Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega),Int.mul_emod a b]
  rfl

private theorem quotient (a b : ℤ) :
    a*b/2^64 = a%2^64 * (b%2^64)/2^64 +
      (a%2^64 * (b/2^64) + a/2^64 * (b%2^64)) + 2^64*(a/2^64*(b/2^64)) := by
  have eq : a*b = a%2^64 * (b%2^64) +
      2^64 * (a%2^64 * (b/2^64) + a/2^64 * (b%2^64) + 2^64*(a/2^64*(b/2^64))) := by
    calc
      _ = (a%2^64+2^64*(a/2^64))*(b%2^64+2^64*(b/2^64)) := by
        rw [Int.emod_add_mul_ediv,Int.emod_add_mul_ediv]
      _ = _ := by ring
  rw [eq,Int.add_mul_ediv_left _ _ (by decide),← add_assoc]

theorem product_hi (a b : ℤ) :
    hi64 (u (lo a)) (u (lo b)) + u (lo a) * u (hi b) + u (hi a) * u (lo b) = u (hi (a*b)) := by
  have h : hi64 (u (lo a)) (u (lo b)) = u (lo (a%2^64 * (b%2^64) / 2^64)) := by
    rw [hi64,word_lo,word_lo]
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_ofNat',word_lo]
    unfold lo
    apply Int.ofNat_inj.mp
    rw [Int.natCast_emod,Int.natCast_ediv,Int.natCast_mul,Int.toNat_of_nonneg (by omega),
      Int.toNat_of_nonneg (by omega),Int.toNat_of_nonneg (by omega)]
    rfl
  rw [h,show hi b = lo (b/2^64) from rfl,show hi a = lo (a/2^64) from rfl,
    product_lo,product_lo]
  have add (x y : ℤ) : u (lo x) + u (lo y) = u (lo (x+y)) := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_add,word_lo,word_lo,word_lo]
    unfold lo
    omega
  rw [add,add]
  unfold hi lo
  rw [quotient a b,Int.add_mul_emod_self_left,add_assoc]
  have cross (x y z : ℤ) :
      (x * y + z * b) % 2^64 = (x%2^64 * y + z * (b%2^64)) % 2^64 := by
    rw [Int.add_emod,Int.add_emod (x%2^64 * y),Int.mul_emod x y,
      Int.mul_emod (x%2^64) y,Int.mul_emod z b,Int.mul_emod z (b%2^64)]
    simp only [Int.emod_emod]
  rw [Int.add_emod, cross a (b/2^64) (a/2^64), ← Int.add_emod]

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {pc : ℕ} {C : List PInstr} {ρ : SymRegs} {a : ℤ} {src dst : Reg}

theorem sign (h : Abs s pc ρ) (hc : (P.env t).code = C)
    (hi' : C[pc]? = some (none,.alu (.shr 64 true) dst [.reg src,.imm 63]))
    (hr : look ρ src = some (u (lo a))) (ha : |a| < 2^63) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) ((dst,u (hi a))::ρ) := by
  apply aluStep h hc hi' rfl [(u (lo a)).toNat,63] _ rfl
  · change ofInt 64 (Lachesis.toInt 64 (u (lo a)).toNat / 2^63) = _
    rw [word_lo,signed_lo ha,word_hi]
    rw [abs_lt] at ha
    unfold ofInt hi
    omega
  · simp [TState.val,h.2.2 _ _ hr]

theorem mulHiSigned {rhs : Reg} {b : ℤ} (h : Abs s pc ρ) (hc : (P.env t).code = C)
    (hi' : C[pc]? = some (none,.alu (.mulHi 64 true) dst [.reg src,.reg rhs]))
    (hl : look ρ src = some (u (lo a))) (hr : look ρ rhs = some (u (lo b)))
    (ha : |a| < 2^63) (hb : |b| < 2^63) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) ((dst,u (hi (a*b)))::ρ) := by
  apply aluStep h hc hi' rfl [(u (lo a)).toNat,(u (lo b)).toNat] _ rfl
  · change ofInt 64 (Lachesis.toInt 64 (u (lo a)).toNat * Lachesis.toInt 64 (u (lo b)).toNat / 2^64) = _
    rw [word_lo,word_lo,signed_lo ha,signed_lo hb,word_hi]
    rfl
  · simp [TState.val,h.2.2 _ _ hl,h.2.2 _ _ hr]

theorem squareHi (h : Abs s pc ρ) (hc : (P.env t).code = C)
    (hi' : C[pc]? = some (none,.alu (.mulHi 64 true) dst [.reg src,.reg src]))
    (hr : look ρ src = some (u (lo a))) (ha : |a| < 2^63) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) ((dst,u (hi (a*a)))::ρ) :=
  mulHiSigned h hc hi' hr hr ha ha

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum

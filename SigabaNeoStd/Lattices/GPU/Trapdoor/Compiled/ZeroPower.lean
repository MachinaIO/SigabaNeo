import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Power
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SubtractDecodeZero
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SubtractDecodeOne
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Immediate

/-!
# Constant residues in the public-row kernel

The zero-residue specialization no longer multiplies. Its loop visits
the exponent bits and selects zero as soon as it sees a set bit.
The unit-residue specialization omits the loop and uses one directly.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Subtract
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Transform

def kernel (b : ℕ) : KDecoded :=
  let a := b % 2013265921
  if a = 0 then subtract_zero_kernel
  else if a = 1 then subtract_one_kernel
  else regular a

theorem binary : kernel 2 = subtract_kernel := by rfl

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {ptr pos x : UInt64} {k : ℕ}

def zeroRegs (ptr pos x : UInt64) (k : ℕ) : SymRegs :=
  [(8,u k),(10,x),(3,ptr),(7,pos)]

/-- All nonzero exponents have a set bit. The zero exponent bypasses
this loop in the caller. -/
theorem zeroLoop {n : ℕ} (h : Abs s 10 (zeroRegs ptr pos x k))
    (hc : (P.env t).code = subtract_zero_kernel.body) (hw : (P.env t).window = 0)
    (hk : k < 2^32) (hk0 : k ≠ 0) (hn : k < 2^n) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 16 (exitRegs ptr pos 0) := by
  induction n generalizing s x k with
  | zero => simp only [pow_zero] at hn; omega
  | succ n ih =>
    obtain ⟨a,r₁,h₁⟩ := straight (R := R) (M := M) (N := N) h hc hw 1 []
      ((11,u (k%2))::zeroRegs ptr pos x k) rfl ⟨congrArg some (bitval hk),by live⟩
    have hv : u (k%2) = 0 ∨ u (k%2) = 1 := by
      rcases Nat.mod_two_eq_zero_or_one k with he|he <;> rw [he] <;> decide
    obtain ⟨b,r₂,h₂⟩ := bitTest (src := 11) (dst := 12) (R := R) (M := M) (N := N)
      h₁ hc rfl rfl hv
    let y : UInt64 := if u (k%2) = 0 then x else 0
    have cmp :
        (if (shrw 32 (u k) 1).toNat % 2^32 = 0 then (0:UInt64) else 1) =
          if k/2 = 0 then 0 else 1 := by
      rw [shift hk,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega : k/2 < 2^32)]
    obtain ⟨c,r₃,h₃⟩ := straight (R := R) (M := M) (N := N) h₂ hc hw 3 []
      ((13,if k/2 = 0 then 0 else 1)::zeroRegs ptr pos y (k/2)) rfl
      ⟨congrArg some cmp,congrArg some (shift hk),rfl,rfl,rfl,trivial⟩
    by_cases he : k/2 = 0
    · rw [ite_eq_left he] at h₃
      obtain ⟨z,r,hz⟩ := fall (R := R) (M := M) (N := N) h₃ hc
        (p := 13) (dest := 10) rfl rfl
      have hy : y = 0 := by unfold y; rw [show k = 1 by omega]; rfl
      rw [hy] at hz
      exact ⟨_,r₁.before (r₂.before (r₃.before r)),hz.sub (Live.sub (by live))⟩
    · rw [ite_eq_right he] at h₃
      obtain ⟨d,r₄,h₄⟩ := taken (R := R) (M := M) (N := N) h₃ hc
        (p := 13) (dest := 10) (v := 1) rfl rfl (by decide)
      rw [pow_succ] at hn
      obtain ⟨z,r,hz⟩ := ih (s := d) (x := y) (k := k/2)
        (h₄.sub (Live.sub (by live))) (by omega) he (by omega)
      exact ⟨_,r₁.before (r₂.before (r₃.before (r₄.before r))),hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Subtract

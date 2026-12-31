import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDigitNegate

/-!
# Conversion of a signed 128-bit product to binary64

The two words in registers 2264 and 2263 stay live for the exact integer
correction. The converter operates on copies, including when the product
is negative and it must first form its absolute value.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.DigitConvert
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open LiftFix (Words Holds Yields)
open Distance (Trace)
open Distance.Trace (block)
variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {pc : ℕ} {C : List PInstr} {ρ σ : Words}

variable {n d x y z o sign : ℕ}

open LiftFix (lo hi)
open LiftConvert (high low)
variable {v : ℤ}

def product (v : ℤ) : Words := [(2264,lo v),(2263,hi v)]

def negative (v : ℤ) : Bool := decide (v < 0)

private def splitInput (v : ℤ) : Words :=
  [(2265,part v),(2267,part (next v)),(2268,part (next (next v))),
    (2270,part (next (next (next v))))]

private theorem split (v : ℤ) : Yields (block 2516 6) (product v) (splitInput v) := by
  have hl : lo v < 2^64 := by unfold lo ofInt; omega
  have hh : hi v < 2^64 := by unfold hi ofInt; omega
  have a : (AluOp.cvt 32 64 false).apply [lo v] = part v := by
    rw [low hl]
    unfold lo part ofInt
    omega
  have b : (AluOp.cvt 32 64 false).apply [(AluOp.shr 64 false).apply [lo v,32]] =
      part (next v) := by
    rw [high hl,low (by omega)]
    unfold lo part next ofInt
    omega
  have c : (AluOp.cvt 32 64 false).apply [hi v] = part (next (next v)) := by
    rw [low hh]
    unfold hi part next ofInt
    omega
  have d : (AluOp.cvt 32 64 false).apply [(AluOp.shr 64 false).apply [hi v,32]] =
      part (next (next (next v))) := by
    rw [high hh,low (by omega)]
    unfold hi part next ofInt
    omega
  exact ⟨_,rfl,congrArg some a,congrArg some b,congrArg some c,congrArg some d,trivial⟩

private theorem signWord (h : |v| < 2^71) :
    (AluOp.and 32).apply [part (next (next (next v))),2147483648] = signBit (negative v) := by
  have hv := abs_lt.mp h
  simp only [signBit,negative,decide_eq_true_eq]
  split
  · rename_i e
    have t : part (next (next (next v))) = 2^32-1 := by unfold part next ofInt; omega
    rw [t]
    rfl
  · rw [part_top (by omega) (by omega)]
    rfl

private theorem takeSign (h : |v| < 2^71) :
    Yields (block 2522 2) (splitInput v)
      ((2272,if negative v then 0 else 1) :: splitWords v (signBit (negative v))) := by
  have b : (AluOp.setp .eq 32 true).apply
      [(AluOp.and 32).apply [part (next (next (next v))),2147483648],0] =
      if negative v then 0 else 1 := by
    rw [signWord h]
    cases negative v <;> rfl
  exact ⟨_,rfl,congrArg some b,rfl,rfl,rfl,rfl,congrArg some (signWord h),trivial⟩

private theorem absolute (hc : (P.env t).code = gadget_kernel.body)
    (r : Trace P t R M N written s 2516 (product v)) (h : |v| < 2^71) :
    Trace P t R M N written s 2551 (splitWords |v| (signBit (negative v))) := by
  have a := r.more hc 6 rfl (split v)
  have b := a.more hc 2 rfl (takeSign h)
  by_cases hv : v < 0
  · rw [ite_eq_left (show negative v = true from decide_eq_true hv)] at b
    rw [abs_of_neg hv]
    exact negate hc ((b.fall hc (dest := 2551) (p := 2272) rfl rfl).keep
      ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩)
  rw [ite_eq_right (show negative v ≠ true by simp [negative,hv])] at b
  rw [abs_of_nonneg (by omega : 0 ≤ v)]
  exact (b.jump hc (dest := 2551) (p := 2272) rfl rfl).keep ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem convertSigned (hc : (P.env t).code = gadget_kernel.body)
    (r : Trace P t R M N written s 2516 (product v)) (he : v.natAbs = n * 2^d)
    (small : n < 2^41) (hd : d ≤ 30) :
    Trace P t R M N written s 2601 [(2333,word (negative v) n d),(2288,0),(2315,0)] := by
  have e := weighted_lt small hd
  have av := Int.natCast_natAbs v
  have bound : |v| < 2^71 := by omega
  have a := absolute hc r bound
  have p := parts (abs_nonneg _) bound
  rw [show |v|.toNat = n * 2^d by omega] at p
  have zero : n = 0 → negative v = false := by
    intro hn
    rw [hn,Nat.zero_mul] at he
    simp [negative,show v = 0 by omega]
  unfold splitWords at a
  rw [part_top (abs_nonneg _) bound] at a
  exact convertAbs hc a (part_lt _) (part_lt _) (part_lt _) p small hd zero

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.DigitConvert

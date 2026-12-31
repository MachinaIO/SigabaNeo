import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetBlocks
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDigitNormalize

/-!
# The leading nonzero limb of the weighted remainder

At PC 2551 the magnitude occupies at most three words. A 64-bit shift
and a 32-bit shift bring the leading nonzero limb to the top. The all-zero
case selects the maximum offset and subsequently skips the conversion.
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

def written (r : ℕ) : Bool := r == 40 || (decide (2265 ≤ r) && decide (r ≤ 2333))

def limbs (a b c sign : ℕ) : Words :=
  [(2265,a),(2267,b),(2268,c),(2270,0),(2271,sign)]

def selected (x y z o sign : ℕ) : Words :=
  [(2295,x),(2296,y),(2297,z),(2298,0),(2300,o),(2288,0),(2271,sign)]

private theorem eqZero (h : x < 2^32) (e : x ≠ 0) :
    (AluOp.setp .eq 32 true).apply [x,0] = 0 := by
  rw [alu_setp_eq_32,Nat.mod_eq_of_lt h,Nat.zero_mod,ite_eq_right e]

theorem orZero (h : x < 2^32) : (AluOp.or 32).apply [0,x] = x := by
  change (0 ||| x) % 2^32 = _
  rw [Nat.zero_or,Nat.mod_eq_of_lt h]

private def coarse (x y z w o sign : ℕ) : Words :=
  [(2289,x),(2290,y),(2291,z),(2292,w),(2293,o),(2288,0),(2271,sign)]

private def fine (x y z w o t sign : ℕ) : Words :=
  (2294,t) :: coarse x y z w o sign

private theorem keepHi {a b c : ℕ} (hc : c < 2^32) (e : c ≠ 0) :
    Yields (block 2551 2) (limbs a b c sign)
      [(2287,0),(2265,a),(2267,b),(2268,c),(2270,0),(2271,sign)] := by
  have h : (AluOp.setp .eq 32 true).apply [(AluOp.or 32).apply [0,c],0] = 0 := by
    rw [orZero hc,eqZero hc e]
  exact ⟨_,rfl,congrArg some h,rfl,rfl,rfl,rfl,rfl,trivial⟩

private theorem skipHi {a b : ℕ} :
    Yields (block 2551 8) (limbs a b 0 sign) (coarse b a 0 0 64 sign) :=
  ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

private theorem keepMid (hx : x < 2^32) (e : x ≠ 0) :
    Yields (block 2559 1) (coarse x y z 0 o sign) (fine x y z 0 o 0 sign) :=
  ⟨_,rfl,congrArg some (eqZero hx e),rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem select (hc : (P.env t).code = gadget_kernel.body)
    {a b c : ℕ} (r : Trace P t R M N written s 2551 (limbs a b c sign))
    (ha : a < 2^32) (hb : b < 2^32) (ht : c < 2^32)
    (pack : n * 2^d = a + b * 2^32 + c * 2^64) :
    ∃ x y z o, Trace P t R M N written s 2566 (selected x y z o sign) ∧
      (Window n d x y z o ∨ n = 0 ∧ x = 0 ∧ y = 0 ∧ z = 0 ∧ o = 96) := by
  by_cases ec : c = 0
  · subst c
    have r1 := r.more hc 8 rfl skipHi
    by_cases eb : b = 0
    · subst b
      refine ⟨a,0,0,96,r1.more hc 7 rfl ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,?_⟩
      by_cases ea : a = 0
      · have hz : n * 2^d = 0 := by omega
        exact .inr ⟨(Nat.mul_eq_zero.mp hz).resolve_right (by positivity),ea,rfl,rfl,rfl⟩
      exact .inl ⟨⟨by omega,ha⟩,by decide,by decide,.inr (.inr rfl),by omega⟩
    have r2 := r1.more hc 1 rfl (keepMid hb eb)
    exact ⟨b,a,0,64,r2.more hc 6 rfl ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,
      .inl ⟨⟨by omega,hb⟩,ha,by decide,.inr (.inl rfl),by omega⟩⟩
  have r1 := r.more hc 2 rfl (keepHi ht ec)
  have r2 := r1.more (σ := coarse 0 c b a 0 sign) hc 6 rfl
    ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩
  exact ⟨c,b,a,32,r2.more hc 7 rfl ⟨_,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩,
    .inl ⟨⟨by omega,ht⟩,hb,ha,.inl rfl,by omega⟩⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.DigitConvert

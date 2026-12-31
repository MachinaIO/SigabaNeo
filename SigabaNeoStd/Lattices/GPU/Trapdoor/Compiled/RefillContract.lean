import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillContractRun

/-!
# Instructions 584 to 730 of decision_refill_kernel

On a refinement round the saved tail `x` is replaced by `contract x R`, the product `x * R`
divided by `2^36` and rounded up, as `contract` does in `cuda/perturb.cuh`. Instructions 692
to 730 add one to the shifted product when a discarded bit is set, carrying through the eight
words. Every path leaves at instruction 879 with the eight words of the result in registers
594, 597, 600, 603, 606, 609, 612 and 617.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open DecisionFirst

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000
set_option exponentiation.threshold 512

variable {σ : Shape} {base width : ℕ} {T : Type} {P : Machine T} {t : T} {W : WriteSet}
    {M N : Mem} {s : Thread} {ρ : SymRegs} {R x q c lo k : ℕ} {e : UInt64}

/-- Registers on arrival at 879. Registers 594, 597, 600, 603, 606, 609, 612 and 617 hold
words zero to seven of `c`. -/
def tailDone (σ : Shape) (c : ℕ) (ρ : SymRegs) : SymRegs :=
  (σ.reg 594,u (Fixed.word c 0))::(σ.reg 597,u (Fixed.word c 1))::(σ.reg 600,u (Fixed.word c 2))::
    (σ.reg 603,u (Fixed.word c 3))::(σ.reg 606,u (Fixed.word c 4))::(σ.reg 609,u (Fixed.word c 5))::
    (σ.reg 612,u (Fixed.word c 6))::(σ.reg 617,u (Fixed.word c 7))::ρ

/-- The entries of `tailDone` above the older registers. -/
def doneWords (σ : Shape) (c : ℕ) : SymRegs := tailDone σ c []

/-- Instructions 692 to 730 for any test value `e` in register 620. A nonzero test leaves
the words of `q`, and a zero test leaves the words of `q + 1`. All eight exits reach 879. -/
theorem tailBump (hc : (P.env t).code = (σ.kernel base width).body)
    (hw : (P.env t).window = 0) (keepq : e ≠ 0 → c = q) (addq : e = 0 → c = q + 1)
    (hρ : ρ.all (outside (σ.reg 513) (σ.reg 628)) = true)
        (hs : Abs s (σ.pc 692) ((σ.reg 620,e)::tailWords σ q ρ)) :
    ∃ z, Lane P t W M N s z blank ∧ Abs z (σ.pc 879) (tailDone σ c ρ) := by
  shapes σ <;>
  · by_cases he : e = 0
    swap
    · obtain ⟨z,k,hz⟩ := taken (R := W) (M := M) (N := N) hs hc (dest := σ.pc 879) rfl rfl he
      obtain rfl := keepq he
      exact ⟨z,k,keep (A := doneWords σ c) hz ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩ 9 rfl rfl
        hρ⟩
    obtain rfl := addq he
    subst he
    have r : Reach P t W M N s (σ.pc 692) _ := ⟨s,Lane.nil s,hs⟩
    replace r := r.next fun _ hy => fall hy hc (dest := σ.pc 879) rfl rfl
    iterate 2 replace r := r.next fun _ hy => step hy hc hw rfl rfl rfl
    have f0 : ∀ j < 0, Fixed.word q j = 2^32-1 := fun j hj => absurd hj (Nat.not_lt_zero j)
    by_cases m0 : more (u (Fixed.word q 0)) = 0
    swap
    · have n0 : Fixed.word q 0 ≠ 2^32-1 := fun e => m0 ((more_iff q 0).mpr e)
      obtain ⟨y,l,hy⟩ := r
      obtain ⟨z,k,hz⟩ := taken (R := W) (M := M) (N := N) hy hc (dest := σ.pc 879) rfl rfl m0
      exact ⟨z,l.before k,keep (A := doneWords σ (q+1)) hz
        ⟨congrArg some (bumped f0),congrArg some (passed (show 0 < 1 by decide) n0),
          congrArg some (passed (show 0 < 2 by decide) n0),
          congrArg some (passed (show 0 < 3 by decide) n0),
          congrArg some (passed (show 0 < 4 by decide) n0),
          congrArg some (passed (show 0 < 5 by decide) n0),
          congrArg some (passed (show 0 < 6 by decide) n0),
          congrArg some (passed (show 0 < 7 by decide) n0),trivial⟩ 11 rfl rfl hρ⟩
    have w0 := (more_iff q 0).mp m0
    have f1 : ∀ j < 1, Fixed.word q j = 2^32-1 := fun j hj => by
      interval_cases j
      exact w0
    replace r := r.next fun _ hy => fall hy hc (dest := σ.pc 879) rfl (congrArg some m0)
    iterate 3 replace r := r.next fun _ hy => step hy hc hw rfl rfl rfl
    by_cases m1 : more (u (Fixed.word q 1)) = 0
    swap
    · have n1 : Fixed.word q 1 ≠ 2^32-1 := fun e => m1 ((more_iff q 1).mpr e)
      obtain ⟨y,l,hy⟩ := r
      obtain ⟨z,k,hz⟩ := taken (R := W) (M := M) (N := N) hy hc (dest := σ.pc 879) rfl rfl m1
      exact ⟨z,l.before k,keep (A := doneWords σ (q+1)) hz
        ⟨congrArg some (wrapped f0 w0),congrArg some (bumped f1),
          congrArg some (passed (show 1 < 2 by decide) n1),
          congrArg some (passed (show 1 < 3 by decide) n1),
          congrArg some (passed (show 1 < 4 by decide) n1),
          congrArg some (passed (show 1 < 5 by decide) n1),
          congrArg some (passed (show 1 < 6 by decide) n1),
          congrArg some (passed (show 1 < 7 by decide) n1),trivial⟩ 14 rfl rfl hρ⟩
    have w1 := (more_iff q 1).mp m1
    have f2 : ∀ j < 2, Fixed.word q j = 2^32-1 := fun j hj => by
      interval_cases j <;> assumption
    replace r := r.next fun _ hy => fall hy hc (dest := σ.pc 879) rfl (congrArg some m1)
    iterate 4 replace r := r.next fun _ hy => step hy hc hw rfl rfl rfl
    by_cases m2 : more (u (Fixed.word q 2)) = 0
    swap
    · have n2 : Fixed.word q 2 ≠ 2^32-1 := fun e => m2 ((more_iff q 2).mpr e)
      obtain ⟨y,l,hy⟩ := r
      obtain ⟨z,k,hz⟩ := taken (R := W) (M := M) (N := N) hy hc (dest := σ.pc 879) rfl rfl m2
      exact ⟨z,l.before k,keep (A := doneWords σ (q+1)) hz
        ⟨congrArg some (wrapped f0 w0),congrArg some (wrapped f1 w1),congrArg some (bumped f2),
          congrArg some (passed (show 2 < 3 by decide) n2),
          congrArg some (passed (show 2 < 4 by decide) n2),
          congrArg some (passed (show 2 < 5 by decide) n2),
          congrArg some (passed (show 2 < 6 by decide) n2),
          congrArg some (passed (show 2 < 7 by decide) n2),trivial⟩ 18 rfl rfl hρ⟩
    have w2 := (more_iff q 2).mp m2
    have f3 : ∀ j < 3, Fixed.word q j = 2^32-1 := fun j hj => by
      interval_cases j <;> assumption
    replace r := r.next fun _ hy => fall hy hc (dest := σ.pc 879) rfl (congrArg some m2)
    iterate 4 replace r := r.next fun _ hy => step hy hc hw rfl rfl rfl
    by_cases m3 : more (u (Fixed.word q 3)) = 0
    swap
    · have n3 : Fixed.word q 3 ≠ 2^32-1 := fun e => m3 ((more_iff q 3).mpr e)
      obtain ⟨y,l,hy⟩ := r
      obtain ⟨z,k,hz⟩ := taken (R := W) (M := M) (N := N) hy hc (dest := σ.pc 879) rfl rfl m3
      exact ⟨z,l.before k,keep (A := doneWords σ (q+1)) hz
        ⟨congrArg some (wrapped f0 w0),congrArg some (wrapped f1 w1),congrArg some (wrapped f2 w2),
          congrArg some (bumped f3),congrArg some (passed (show 3 < 4 by decide) n3),
          congrArg some (passed (show 3 < 5 by decide) n3),
          congrArg some (passed (show 3 < 6 by decide) n3),
          congrArg some (passed (show 3 < 7 by decide) n3),trivial⟩ 22 rfl rfl hρ⟩
    have w3 := (more_iff q 3).mp m3
    have f4 : ∀ j < 4, Fixed.word q j = 2^32-1 := fun j hj => by
      interval_cases j <;> assumption
    replace r := r.next fun _ hy => fall hy hc (dest := σ.pc 879) rfl (congrArg some m3)
    iterate 5 replace r := r.next fun _ hy => step hy hc hw rfl rfl rfl
    by_cases m4 : more (u (Fixed.word q 4)) = 0
    swap
    · have n4 : Fixed.word q 4 ≠ 2^32-1 := fun e => m4 ((more_iff q 4).mpr e)
      obtain ⟨y,l,hy⟩ := r
      obtain ⟨z,k,hz⟩ := taken (R := W) (M := M) (N := N) hy hc (dest := σ.pc 879) rfl rfl m4
      exact ⟨z,l.before k,keep (A := doneWords σ (q+1)) hz
        ⟨congrArg some (wrapped f0 w0),congrArg some (wrapped f1 w1),congrArg some (wrapped f2 w2),
          congrArg some (wrapped f3 w3),congrArg some (bumped f4),
          congrArg some (passed (show 4 < 5 by decide) n4),
          congrArg some (passed (show 4 < 6 by decide) n4),
          congrArg some (passed (show 4 < 7 by decide) n4),trivial⟩ 27 rfl rfl hρ⟩
    have w4 := (more_iff q 4).mp m4
    have f5 : ∀ j < 5, Fixed.word q j = 2^32-1 := fun j hj => by
      interval_cases j <;> assumption
    replace r := r.next fun _ hy => fall hy hc (dest := σ.pc 879) rfl (congrArg some m4)
    iterate 5 replace r := r.next fun _ hy => step hy hc hw rfl rfl rfl
    by_cases m5 : more (u (Fixed.word q 5)) = 0
    swap
    · have n5 : Fixed.word q 5 ≠ 2^32-1 := fun e => m5 ((more_iff q 5).mpr e)
      obtain ⟨y,l,hy⟩ := r
      obtain ⟨z,k,hz⟩ := taken (R := W) (M := M) (N := N) hy hc (dest := σ.pc 879) rfl rfl m5
      exact ⟨z,l.before k,keep (A := doneWords σ (q+1)) hz
        ⟨congrArg some (wrapped f0 w0),congrArg some (wrapped f1 w1),congrArg some (wrapped f2 w2),
          congrArg some (wrapped f3 w3),congrArg some (wrapped f4 w4),congrArg some (bumped f5),
          congrArg some (passed (show 5 < 6 by decide) n5),
          congrArg some (passed (show 5 < 7 by decide) n5),trivial⟩ 32 rfl rfl hρ⟩
    have w5 := (more_iff q 5).mp m5
    have f6 : ∀ j < 6, Fixed.word q j = 2^32-1 := fun j hj => by
      interval_cases j <;> assumption
    replace r := r.next fun _ hy => fall hy hc (dest := σ.pc 879) rfl (congrArg some m5)
    iterate 8 replace r := r.next fun _ hy => step hy hc hw rfl rfl rfl
    obtain ⟨y,l,hy⟩ := r
    obtain ⟨z,k,hz⟩ := branch (R := W) (M := M) (N := N) hy hc (dest := σ.pc 879) (g := none) rfl
        rfl
    exact ⟨z,l.before k,keep (A := doneWords σ (q+1)) hz
        ⟨congrArg some (wrapped f0 w0),congrArg some (wrapped f1 w1),congrArg some (wrapped f2 w2),
          congrArg some (wrapped f3 w3),congrArg some (wrapped f4 w4),congrArg some (wrapped f5 w5),
          congrArg some (bumped f6),congrArg some (topped f6),trivial⟩ 40 rfl rfl hρ⟩

/-- The branch at 583 is taken only on the first round, where register 499 is nonzero. A
refinement round falls through to 584. -/
theorem contractEnter {τ : SymRegs} (hc : (P.env t).code = (σ.kernel base width).body)
    (hr : look τ (σ.reg 499) = some 0) (hs : Abs s (σ.pc 583) τ) :
    ∃ z, Lane P t W M N s z blank ∧ Abs z (σ.pc 584) τ := by
  shapes σ <;> exact
    fall hs hc (dest := σ.pc 731) rfl hr

/-- Instructions 584 to 730 on a refinement round. Registers 500 to 506 and 498 hold the
eight words of the saved tail `x < 2^256` and register 512 holds the row bound `R ≤ 2^35`.
The lane reaches 879 without a store, holding the eight words of `contract x R` above the
entry registers. Every older register outside the window 513 to 628 is kept. -/
theorem contractRun (hc : (P.env t).code = (σ.kernel base width).body)
    (hw : (P.env t).window = 0) (hR : R ≤ 2^35) (hx : x < 2^256)
    (hρ : ρ.all (outside (σ.reg 513) (σ.reg 628)) = true)
        (hs : Abs s (σ.pc 584) (tailStart σ R x ρ)) :
    ∃ z, Lane P t W M N s z blank ∧
      Abs z (σ.pc 879) (tailDone σ (contract x R) (tailStart σ R x ρ)) := by
  obtain ⟨a,l,ha⟩ := tailMul (W := W) (M := M) (N := N) hc hw hR hx hρ hs
  obtain ⟨b,k,hb⟩ := tailShiftRun (W := W) (M := M) (N := N) hc hw
    (lt_trans (product_carry hR hx) (by decide)) (start_outside hρ) ha
  obtain ⟨z,m,hz⟩ := tailBump (W := W) (M := M) (N := N) hc hw (contract_exact x R)
    (contract_round x R) (start_outside hρ) hb
  exact ⟨z,l.before (k.before m),hz⟩

/-- The saved tail word after `k` refinements becomes the tail word after `k + 1`. -/
theorem tailWordRun (hc : (P.env t).code = (σ.kernel base width).body)
    (hw : (P.env t).window = 0) (hR : R ≤ 2^35) (hx : tailWord lo R k < 2^256)
    (hρ : ρ.all (outside (σ.reg 513) (σ.reg 628)) = true)
    (hs : Abs s (σ.pc 584) (tailStart σ R (tailWord lo R k) ρ)) :
    ∃ z, Lane P t W M N s z blank ∧
      Abs z (σ.pc 879) (tailDone σ (tailWord lo R (k+1)) (tailStart σ R (tailWord lo R k) ρ)) :=
  contractRun hc hw hR hx hρ hs

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill

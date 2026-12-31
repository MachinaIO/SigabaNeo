import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDigitSign

/-!
# Absolute value in four limbs

The signed tails of the original integer and its negation sum to either
zero or minus one. Adding one to this sum gives exactly the PTX no-borrow
bit at each limb boundary. This also covers a zero low limb.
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

def part (v : ℤ) : ℕ := ofInt 32 v
def next (v : ℤ) : ℤ := v / 2^32

variable {v w : ℤ}

theorem part_lt (v : ℤ) : part v < 2^32 := by unfold part ofInt; omega

theorem part_top (h : 0 ≤ v) (h' : v < 2^71) :
    part (next (next (next v))) = 0 := by
  unfold part next ofInt
  omega

theorem parts (h : 0 ≤ v) (h' : v < 2^71) :
    v.toNat = part v + part (next v) * 2^32 + part (next (next v)) * 2^64 := by
  unfold part next ofInt
  omega

private def carry (v w : ℤ) : ℕ := (1 + v + w).toNat

private theorem next_eq (h : -1 ≤ v+w ∧ v+w ≤ 0) :
    -1 ≤ next v + next w ∧ next v + next w ≤ 0 := by unfold next; omega

private abbrev up : AluOp := .cvt 64 32 false
private abbrev down : AluOp := .cvt 32 64 false
private abbrev test : AluOp := .setp .ge 64 false

private def rhs (v w : ℤ) : ℕ :=
  (AluOp.add 64).apply [up.apply [part v],(AluOp.sub 64).apply [1,carry v w]]

private theorem borrow (h : -1 ≤ v+w ∧ v+w ≤ 0) :
    down.apply [(AluOp.sub 64).apply [up.apply [0],rhs v w]] = part w ∧
      test.apply [up.apply [0],rhs v w] = carry (next v) (next w) := by
  have b : rhs v w = part v + (1-carry v w) := by
    simp only [rhs,AluOp.apply,part,ofInt,carry,Bool.false_eq_true,ite_false]
    omega
  rw [b]
  simp only [AluOp.apply,Cmp.on,Cmp.test,ofInt,part,next,carry,
    Bool.false_eq_true,ite_false,decide_eq_true_eq]
  split <;> omega

private theorem first (v : ℤ) :
    down.apply [(AluOp.sub 64).apply [up.apply [0],up.apply [part v]]] = part (-v) ∧
    test.apply [up.apply [0],up.apply [part v]] = carry (next v) (next (-v)) := by
  have r : rhs v (-v) = up.apply [part v] := by
    simp only [rhs,AluOp.apply,part,ofInt,carry,Bool.false_eq_true,ite_false]
    omega
  have e := borrow (v := v) (w := -v) (by omega)
  rwa [r] at e

def splitWords (v : ℤ) (sign : ℕ) : Words :=
  [(2265,part v),(2267,part (next v)),(2268,part (next (next v))),
   (2270,part (next (next (next v)))),(2271,sign)]

theorem negate (hc : (P.env t).code = gadget_kernel.body)
    (r : Trace P t R M N written s 2525 (splitWords v sign)) :
    Trace P t R M N written s 2551 (splitWords (-v) sign) := by
  let w := -v
  have h1 := next_eq (v := v) (w := w) (by dsimp [w]; omega)
  have h2 := next_eq h1
  have h3 := next_eq h2
  have r1 := r.more (σ := [(2265,part w),(2267,part (next v)),(2268,part (next (next v))),
      (2270,part (next (next (next v)))),(2271,sign),(2273,0),(40,carry (next v) (next w))])
    hc 6 rfl ⟨_,rfl,congrArg some (first v).1,rfl,rfl,rfl,rfl,rfl,
      congrArg some (first v).2,trivial⟩
  have r2 := r1.more (σ := [(2265,part w),(2267,part (next w)),(2268,part (next (next v))),
      (2270,part (next (next (next v)))),(2271,sign),(2273,0),
      (40,carry (next (next v)) (next (next w)))])
    hc 7 rfl ⟨_,rfl,rfl,congrArg some (borrow h1).1,rfl,rfl,rfl,rfl,
      congrArg some (borrow h1).2,trivial⟩
  have r3 := r2.more (σ := [(2265,part w),(2267,part (next w)),(2268,part (next (next w))),
      (2270,part (next (next (next v)))),(2271,sign),(2273,0),
      (40,carry (next (next (next v))) (next (next (next w))))])
    hc 7 rfl ⟨_,rfl,rfl,rfl,congrArg some (borrow h2).1,rfl,rfl,rfl,
      congrArg some (borrow h2).2,trivial⟩
  exact r3.more hc 6 rfl ⟨_,rfl,rfl,rfl,rfl,congrArg some (borrow h3).1,rfl,trivial⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.DigitConvert

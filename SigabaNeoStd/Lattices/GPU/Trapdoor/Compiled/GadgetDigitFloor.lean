import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDigitProduct
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDigitCorrect

/-!
# From a signed accumulator to the exact floor of a digit center

The binary64 quotient need only determine the floor up to one unit.
After the integer corrections the caller receives the exact signed
quotient and a nonnegative two-word remainder.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.DigitHint
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Lachesis.Float
open SigabaNeo.Lattices.GPU.Trapdoor Geometric Double
open Sum.DecisionFirst (convertOp)
open LiftHint (floorOp)
open LiftFix (Yields lo hi)
open Distance (Trace)
open Distance.Trace (block enter push)
open Column (Bounded weight)

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {i D n : ℕ} {x v f : ℤ} {γ : SymRegs}

private def args (v : ℤ) (D n : ℕ) : LiftFix.Words := [(2333,n),(2256,D),(2264,lo v),(2263,hi v)]

private theorem cast (h : (convertOp .rn).unspec [D] = none) :
    Yields (block 2601 1) (args v D n) ((2334,divisor D)::args v D n) := by
  let regs := (2334,divisor D)::args v D n
  refine ⟨regs,?_,rfl,rfl,rfl,rfl,rfl,trivial⟩
  change (bif true && ((convertOp .rn).unspec [D]).isNone then some regs else none) = _
  rw [h]
  rfl

private theorem divide (h : (PTX.alu .div .rn).unspec [n,divisor D] = none) :
    Yields (block 2602 1) ((2334,divisor D)::args v D n)
      [(2335,quotient n D),(2256,D),(2264,lo v),(2263,hi v)] := by
  let regs := (2335,quotient n D)::(2334,divisor D)::args v D n
  refine ⟨regs,?_,rfl,rfl,rfl,rfl,trivial⟩
  change (bif true && ((PTX.alu .div .rn).unspec [n,divisor D]).isNone then some regs else none) = _
  rw [h]
  rfl

private theorem down (h : floorOp.apply [n] = ofInt 64 f) :
    Yields (block 2603 1) [(2335,n),(2256,D),(2264,lo v),(2263,hi v)] (hinted v f D) :=
  ⟨_,rfl,congrArg some h,rfl,rfl,rfl,trivial⟩

def result (i : ℕ) (x : ℤ) (γ : SymRegs) :=
  push (divided (center i x) (normAt 2 (i+1))) (converted i x γ)

theorem floor (hc : (P.env t).code = gadget_kernel.body)
    (h : i < 30) (hx : Bounded (i+1) x)
    (live : ∀ a ∈ γ, written a.1 = false) (req : Distance.Trace.reads γ (inputs i x))
    (hs : Abs s 2510 γ) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 2663 (result i x γ) := by
  have hD : 0 < normAt 2 (i+1) := normAt_pos _ _
  have hd := normAt_lt Column.radix.base (weight i h)
  have hw : i+1 ≤ 30 := h
  obtain ⟨a,first,ha⟩ := prepare (R := R) (M := M) (N := N) hc h hx live req hs
  have r := enter (P := P) (t := t) (R := R) (M := M) (N := N)
    (ρ := args (center i x) (normAt 2 (i+1)) (value i x)) fixing ha
    ⟨DigitConvert.word_lt _ (size h hx) hw,by omega,by unfold lo ofInt; omega,
      by unfold hi ofInt; omega,trivial⟩
    ⟨rfl,req.1,rfl,rfl,trivial⟩
  obtain ⟨c,q,f,e,close,b⟩ :=
    hint (mag i x) (size h hx) hw hD hd (digit_ratio 2 i x hx)
  have r := r.more hc 1 rfl (cast c)
  have r := r.more hc 1 rfl (divide q)
  have r := r.more hc 1 rfl (down e)
  have r := correct hc hD hd close (by have := abs_le.mp b; omega) r
  have rem := Int.emod_lt_of_pos (center i x) (by omega : (0:ℤ) < normAt 2 (i+1))
  obtain ⟨z,last,hz⟩ := r.leave ⟨by unfold lo ofInt; omega,by omega,by decide,trivial⟩ ha (by
    intro a ha
    simp only [converted,pieces,DigitConvert.product,push,List.mem_cons] at ha
    rcases ha with rfl|rfl|rfl|rfl|rfl|rfl|ha
    all_goals try rfl
    have := live a ha
    simp only [written,fixing,Bool.or_eq_false_iff,Bool.and_eq_false_iff,decide_eq_false_iff_not] at *
    exact ⟨this.1,by omega⟩)
  exact ⟨z,first.before last,hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.DigitHint

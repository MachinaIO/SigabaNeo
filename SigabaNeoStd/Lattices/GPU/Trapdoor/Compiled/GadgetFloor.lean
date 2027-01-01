import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetFloat
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetCorrect
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetFrames
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetRatio

/-!
# From the signed numerator to the exact quotient and remainder

The absolute value, two directed conversions and sign selection precede
the division. The guard at the end of the integer block is false for
every reachable center.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Hint
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Lachesis.Float
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open LiftFix (Yields lo hi)
open Distance (Trace)
open Distance.Trace (block enter push)

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {base w D n : ℕ} {v f : ℤ} {γ : SymRegs}

/-- Registers read by the floating-point instructions of the common draw. -/
def inputs (v : ℤ) (D : ℕ) : LiftFix.Words :=
  [(179,v.natAbs/2^64),(178,v.natAbs%2^64),(177,sign v),(174,D),(162,lo v),(163,hi v)]

private theorem estimate (hv : v.natAbs < 2^128)
    (neg : (PTX.alu .neg .rn).unspec [splitWord .rm v.natAbs] = none)
    (cv : (Sum.DecisionFirst.convertOp .rn).unspec [D] = none)
    (dv : (PTX.alu .div .rn).unspec [rounded v,divisor D] = none)
    (h : floorOp.apply [quotient (rounded v) D] = ofInt 64 f) :
    Yields (block 209 9) (inputs v D) (hinted v f D) := by
  have ar := Interval.words (g := 0) (a := 1) (b := 1) (by decide) hv
    ⟨by decide,by decide⟩ ⟨by decide,by decide⟩
  refine Yields.alu (ws := [v.natAbs/2^64]) (v := fromWord .rm (v.natAbs/2^64))
    rfl rfl ar.high.down rfl ?_
  refine Yields.flt (ws := [fromWord .rm (v.natAbs/2^64),Reciprocal.scale64])
    ar.topDown rfl rfl rfl ?_
  refine Yields.alu (ws := [v.natAbs%2^64]) (v := fromWord .rm (v.natAbs%2^64))
    rfl rfl ar.low.down rfl ?_
  refine Yields.flt (ws := [Interval.top .rm v.natAbs,fromWord .rm (v.natAbs%2^64)])
    ar.wholeDown rfl rfl rfl ?_
  refine Yields.alu (ws := [splitWord .rm v.natAbs]) (v := negated v.natAbs)
    rfl rfl neg rfl ?_
  refine Yields.alu (ws := [negated v.natAbs,splitWord .rm v.natAbs,sign v])
    (v := rounded v) rfl rfl rfl rfl ?_
  refine Yields.alu (ws := [D]) (v := divisor D) rfl rfl cv rfl ?_
  refine Yields.alu (ws := [rounded v,divisor D]) (v := quotient (rounded v) D)
    rfl rfl dv rfl ?_
  refine Yields.alu (ws := [quotient (rounded v) D]) (v := lo f) rfl rfl rfl h ?_
  exact ⟨_,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem lo_lt (v : ℤ) : lo v < 2^64 := by unfold lo ofInt; omega
theorem hi_lt (v : ℤ) : hi v < 2^64 := lo_lt _

theorem inputs_fit (hv : v.natAbs < 2^128) (hd : D < 2^63) : Trace.fits (inputs v D) := by
  refine ⟨by omega,Nat.mod_lt _ (by decide),?_,by omega,lo_lt _,hi_lt _,trivial⟩
  unfold sign
  cases negative v <;> decide

theorem floor (hc : (P.env t).code = (kernel base w).body)
    (hv : v.natAbs < 2^128) (hD : 0 < D) (hd : D < 2^63) (hr : |(v:ℝ) / D| ≤ 2^39)
    (live : ∀ a ∈ γ, fixing a.1 = false) (req : Trace.reads γ (inputs v D))
    (hs : Abs s 209 γ) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z 276 (push (divided v D) γ) := by
  have r := enter (P := P) (t := t) (R := R) (M := M) (N := N)
    fixing hs (inputs_fit hv hd) req
  obtain ⟨neg,cv,dv,f,h,near,small⟩ := hint hv hD hd hr
  have r := r.more hc 9 rfl (estimate hv neg cv dv h)
  have r := correct hc hD hd near (by rw [abs_le] at small; omega) r
  have rem := Int.emod_lt_of_pos v (by omega : (0:ℤ) < D)
  exact r.leave ⟨by decide,lo_lt _,by omega,by decide,trivial⟩ hs live

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Hint

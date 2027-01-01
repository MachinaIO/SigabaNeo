import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetContext
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetOperands

/-!
# Execution from the loop header to the corrected floor and remainder

The first part forms both possible signed numerators. Two pairs of selects
choose the numerator, including zero for a redundant digit. The divisor
and bucket width follow the same two predicates.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Hint
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

open Geometric
open LiftFix (lo hi Yields)
open Distance (Trace)
open Distance.Trace (block enter push)
open Entry (Params Id machine)
open Context (loop)

variable {base w e k : ℕ} {q : Trial.Params} {d : LoopState}
  {p : Params} {t : Id p} {s : Thread} {R : WriteSet} {M N : Mem}

def selectors (base e : ℕ) (d : LoopState) : LiftFix.Words :=
  [(117,e),(141,d.i),(125,d.norm),(122,gadgetHalf base),
    (123,liftHalf base (last base)),(124,digitHalf base)]

def start (base e : ℕ) (d : LoopState) : LiftFix.Words :=
  (138,d.v.val)::(139,0)::(121,d.weight)::(116,lo d.x)::(127,hi d.x)::selectors base e d

def products (base e : ℕ) (d : LoopState) : LiftFix.Words :=
  (144,lo (-(d.v.val:ℤ)))::(149,hi (-(d.v.val:ℤ)))::
  (157,lo (d.x*d.weight))::(156,hi (d.x*d.weight))::selectors base e d

def selected (base e : ℕ) (d : LoopState) (v : ℤ) : LiftFix.Words :=
  (162,lo v)::(163,hi v)::(158,(decide (d.i = e)).toNat)::(161,before d.i e)::
    selectors base e d

def args (q : Trial.Params) : LiftFix.Words := (176,2^q.k)::inputs q.x q.D

def written (r : ℕ) : Bool := decide (143 ≤ r ∧ r ≤ 179)

private theorem v_lt (d : LoopState) : d.v.val < 2013265921 := d.v.val_lt

private theorem factors (h : d.Ready base w q) :
    Yields (block 166 18) (start base e d) (products base e d) := by
  have V := v_lt d
  have W := h.power
  have n := LiftFix.sub_words (X := 0) (x := 0) (h := 0) (y := d.v.val)
    rfl rfl (by omega)
  rw [zero_sub] at n
  have cv := Update.widen32 (a := d.v.val) (by omega)
  have cw := Update.widen32 (a := d.weight) (by omega)
  refine ⟨_,rfl,?_,?_,?_,?_,by live⟩
  · exact congrArg some (by rw [cv]; exact n.1)
  · exact congrArg some (by rw [cv]; exact n.2)
  · exact congrArg some (by rw [cw]; exact Update.mul_low _ _)
  · exact congrArg some (by rw [cw]; exact Update.mul_high _ (by omega))

private theorem chooseNumerator (h : d.Ready base w q) :
    Yields (block 184 6) (products base (extraCount base w) d)
      (selected base (extraCount base w) d q.x) := by
  have hi' : d.i < 2^31 := h.index.trans_le (h.width.trans (by decide))
  have he : extraCount base w < 2^31 := (Nat.sub_le _ _).trans_lt (h.width.trans_lt (by decide))
  rw [← h.num]
  refine ⟨_,rfl,?_,?_,congrArg some (Update.equal hi' he),
    congrArg some (Update.less (by omega) (by omega)),by live⟩
  · exact congrArg some (by
      rw [Update.choose hi' he,LoopState.numerator]
      split_ifs <;> rfl)
  · exact congrArg some (by
      rw [Update.choose hi' he,LoopState.numerator]
      split_ifs <;> rfl)

private theorem magnitude (h : d.Ready base w q) :
    Yields (block 190 19) (selected base (extraCount base w) d q.x) (args q) := by
  have mag := Distance.magnitude_words (abs_lt.mp h.magnitude)
  refine ⟨_,rfl,?_,congrArg some mag.2,congrArg some mag.1,
    congrArg some (Update.negative h.magnitude),?_,rfl,rfl,trivial⟩
  · exact congrArg some (by
      rw [before,Update.select,Update.select]
      exact h.h)
  · exact congrArg some (by
      rw [before,Update.select,Update.select]
      exact h.den)

private theorem fits (h : d.Ready base w q) : Trace.fits (start base (extraCount base w) d) := by
  have T := Nat.pow_le_pow_right (by decide : 0 < 2) (gLog_le base)
  have L : liftHalf base (last base) ≤ 2^gLog base := by
    unfold liftHalf
    exact Trial.lift_le _ _ _ _
  have U : digitHalf base < 2^64 := by unfold digitHalf; split <;> decide
  exact ⟨(v_lt _).trans (by decide),by decide,h.power.trans (by decide),lo_lt _,hi_lt _,
    (Nat.sub_le _ _).trans_lt (h.width.trans_lt (by decide)),h.index.trans_le (h.width.trans (by decide)),
    h.length.trans (by decide),(Nat.div_le_self _ _).trans_lt (T.trans_lt (by decide)),
    L.trans_lt (T.trans_lt (by decide)),U,trivial⟩

def finished (t : Id p) (d : LoopState) (q : Trial.Params) (k : ℕ) : SymRegs :=
  (176,u (2^q.k))::push (divided q.x q.D) (loop t d k)

theorem prepare (h : d.Ready p.base p.width q) (hs : Abs s 166 (loop t d k)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ Abs z 276 (finished t d q k) := by
  have hv := abs_lt.mp h.magnitude
  have hm : q.x.natAbs < 2^128 := by omega
  have a := enter (R := R) (M := M) (N := N) (P := machine p) (t := t)
    written hs (fits h) (by live)
  have b := a.more (Entry.code t) 18 rfl (factors h)
  have c := b.more (Entry.code t) 6 rfl (chooseNumerator h)
  have g := c.more (Entry.code t) 19 rfl (magnitude h)
  have hk := Nat.pow_le_pow_right (by decide : 0 < 2) h.valid.shift
  obtain ⟨y,l,hy⟩ := g.leave ⟨hk.trans_lt (by decide),inputs_fit hm h.valid.divisor.2⟩ hs (by
    intro f hf
    have := Context.loop_regs f hf
    simp [written,show ¬143 ≤ f.1 by omega])
  obtain ⟨z,m,hz⟩ := floor (R := R) (M := M) (N := N) (Entry.code t) hm
    h.valid.divisor.1 h.valid.divisor.2 h.ratio (by
      simp [args,inputs,push,fixing,Context.loop,Context.steady,Context.fixed,
        Context.complete,Context.destination,Entry.initial]) (by live) hy
  exact ⟨z,l.before m,hz.sub (Live.sub (by live))⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Hint

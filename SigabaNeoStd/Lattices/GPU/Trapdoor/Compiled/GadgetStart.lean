import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetStageReady

/-!
# Initializing a column from its target and cached public product
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Entry
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 6500000

open Entry (Params Id machine coeff lane)
open SigabaNeo.Lattices.Trapdoor.MP12 Geometric
open LiftFix (lo hi Yields)
open Distance.Trace (block enter push)
open LoopState (early descending)

variable {p : Params} {t : Id p} {s : Thread} {R : WriteSet} {M N : Mem}
  {d : LoopState} {i k : ℕ} {v : ZMod 2013265921} {x j : ℤ}

open Read (andWord diffWord maskWord)

variable {a y : ℕ}

private def constants (p : Params) : LiftFix.Words :=
  [(126,0),(117,extraCount p.base p.width),(118,p.width),(119,p.base),
    (120,scaleAt p.base 0),(121,p.base^last p.base),(122,gadgetHalf p.base),
    (123,liftHalf p.base (last p.base)),(124,digitHalf p.base),
    (125,normAt p.base (last p.base))]

private theorem init (h : Config p) (bound : Bounded p) :
    Yields (((kernel p.base p.width).body.drop 136).take 12) [] (constants p) := by
  have width := bound.width
  have cmp : (AluOp.setp .eq 32 true).apply [p.width,0] = 0 := by
    rw [Update.equal (by omega) (by decide)]
    simp [show p.width ≠ 0 by omega]
  have sc : scaleAt p.base 0 = p.base^last p.base*p.base % 2013265921 := by
    rw [scaleAt,Nat.add_zero,← prefix_size h,pow_succ]
  exact ⟨_,rfl,congrArg some cmp,rfl,rfl,rfl,congrArg some sc.symm,by live⟩

private theorem small (h : Config p) (bound : Bounded p) :
    Distance.Trace.fits (constants p) := by
  have width := bound.width.2
  have size : 2^gLog p.base < 2^64 :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (gLog_le _)).trans_lt (by decide)
  refine ⟨by decide,by unfold extraCount; omega,by omega,bound.base.trans (by decide),
    (scale_lt _ _).trans (by decide),h.prefixRadix.minimal.trans (by decide),
    (Nat.div_le_self _ _).trans_lt size,(Trial.lift_le _ _ _ _).trans_lt size,
    by unfold digitHalf; split <;> decide,
    (normAt_lt h.base h.prefixRadix.minimal).trans (by decide),trivial⟩

theorem leader (t : Id p) : low32 (u t.2.val &&& u 7) = u (lane t) := by
  have tid : t.2.val < 64 := t.2.isLt
  rw [lane_eq]
  exact andWord (b := 3) (by omega) (by decide)

private theorem octet (t : Id p) :
    low32 (low32 (u t.2.val &&& u 31) - low32 (u t.2.val &&& u 7)) =
      u (Ballot.position (coeff t)) := by
  have tid : t.2.val < 64 := t.2.isLt
  have hi : low32 (u t.2.val &&& u 31) = u (t.2.val%32) :=
    andWord (b := 5) (by omega) (by decide)
  rw [hi,leader,lane_eq,diffWord (by omega) (by omega),Ballot.position_eq]
  congr 1
  unfold coeff thread
  omega

private theorem digitCount (h : Config p) (bound : Bounded p) :
    low32 (u p.width - u (extraCount p.base p.width)) = u (Nat.clog p.base 2013265921) := by
  have := bound.width.2
  have := count h
  rw [diffWord (by omega) (by omega),← prefix_size h]
  congr 1
  omega

/-- The first ballot stage has not yet consumed any words. -/
theorem beginColumn (h : Config p) (bound : Bounded p) (hy : y < modulus) (ha : a < modulus)
    (hv : v.val = gap y a) (hs : Abs s 136 (accepted t y a)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ Abs z 166 (Context.loop t (early p 0 v) 0) := by
  let W := fun i => decide (116 ≤ i ∧ i ≤ 127)
  have r := Distance.Trace.enter (P := machine p) (t := t) (R := R) (M := M) (N := N)
    (ρ := []) W hs trivial trivial
  have a₁ := r.segment (code t) 12 rfl (init h bound)
  have a₂ := a₁.fall (code t) (p := 126) (dest := 2716) rfl rfl
  obtain ⟨u₁,l,hu⟩ := a₂.leave (small h bound) hs (by
    simp [W,accepted,entered,frame])
  have mask := maskWord (d := Ballot.position (coeff t))
    (by have := Ballot.position_le (coeff t); omega)
  have gap' := gapWord hy (show a < 2^32 from ha.trans (by decide))
  rw [← hv] at gap'
  simp only [accepted,ite_eq_left hy] at hu
  obtain ⟨z,m,hz⟩ := straight (R := R) (M := M) (N := N) hu (code t) (window t) 17 []
    (Context.loop t (early p 0 v) 0) rfl
    ⟨rfl,rfl,rfl,rfl,rfl,rfl,congrArg some gap',rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      congrArg some (leader t),congrArg some (octet t),congrArg some ((congrArg (shl32 _) (octet t)).trans mask),
      congrArg some (digitCount h bound),congrArg some (low32_ofNat bound.base),by live⟩
  exact ⟨z,l.before m,hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Entry

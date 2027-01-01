import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetUpdate

/-!
# Subtract a positional digit and advance the weight and norm
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Update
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

variable {base : ℕ}

private theorem divide (hb : 2 ≤ base) (hb' : base < 2^32) (top : base^(i+1) < 2013265921) :
    (AluOp.div 32 false).unspec [base^(i+1),base] = none ∧
    (AluOp.div 32 false).apply [base^(i+1),base] = base^i := by
  have hp : 0 < base := by omega
  simp only [AluOp.unspec,Nat.mod_eq_of_lt hb',ne_of_gt hp,ite_false,AluOp.apply,
    Bool.false_eq_true,Nat.mod_eq_of_lt (top.trans (by decide : 2013265921 < 2^32))]
  rw [pow_succ,Nat.mul_div_cancel _ hp]
  exact ⟨trivial,rfl⟩

private def args (base i : ℕ) (x j : ℤ) : LiftFix.Words :=
  (121,base^(i+1))::(125,normAt base (i+1))::(119,base)::(236,lo j)::pair x

private def out (base i : ℕ) (x j : ℤ) : LiftFix.Words :=
  (121,base^i)::(125,normAt base i)::pair (Digits.remaining base i x j)

private theorem subtract (hb : 2 ≤ base)
    (top : base^(i+1) < 2013265921) (hj : |j| ≤ (limit base : ℤ)) :
    Yields (block 2636 17) (args base i x j)
      ((121,base^(i+1))::(119,base)::(125,normAt base i)::pair (Digits.remaining base i x j)) := by
  let a := base^(i+1)
  have step : normAt base (i+1) = normAt base i + a*a := norm_step _ _
  have n : (AluOp.sub 64).apply [normAt base (i+1),(AluOp.mulWide 32 false).apply [a,a]] =
      normAt base i := by
    rw [prev top (normAt_lt hb top) (by dsimp [a] at step; omega),step,Nat.add_sub_cancel]
  have sub := sub_pair x (j*a)
  have eq : x-j*a = Digits.remaining base i x j := by
    rw [Digits.remaining]
    simp only [a,Nat.cast_pow,mul_comm j]
  rw [eq] at sub
  refine Yields.alu (ws := [a]) (v := a) rfl rfl rfl (widen32 (by dsimp [a]; omega)) ?_
  refine Yields.alu (ws := [a,a]) (v := (AluOp.mulWide 32 false).apply [a,a]) rfl rfl rfl rfl ?_
  refine Yields.alu (ws := [normAt base (i+1),(AluOp.mulWide 32 false).apply [a,a]]) rfl rfl rfl n ?_
  refine Yields.alu (ws := [lo j,a]) rfl rfl rfl (mul_low _ _) ?_
  refine Yields.alu (ws := [lo j,a]) rfl rfl rfl
    (product_high (D := a) (Guard.signed hj) (by dsimp [a]; omega)) ?_
  have before : Yields (block 2641 12)
      ((2363,hi (j*a))::(2362,lo (j*a))::(125,normAt base i)::
        (2361,(AluOp.mulWide 32 false).apply [a,a])::(2360,a)::args base i x j)
      ((121,a)::(119,base)::(125,normAt base i)::pair (Digits.remaining base i x j)) :=
    ⟨_,rfl,rfl,rfl,rfl,congrArg some sub.1,congrArg some sub.2,trivial⟩
  exact before

theorem digit (h : Config p) (bound : Entry.Bounded p) (hi : i < last p.base)
    (hj : |j| ≤ (limit p.base : ℤ))
    (hs : Abs s 2636 (Context.done t (descending p (i+1) x v) j k)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧
      Abs z (next i) (Context.loop t (descending p i (Digits.remaining p.base i x j) v) k) := by
  have top := RadixTrace.weight h.prefixRadix i hi
  have n := normAt_lt h.base top
  have prior := Nat.pow_le_pow_right (by have := h.base; omega : 0 < p.base) (Nat.le_succ i)
  have small := prior.trans_lt top
  have width := bound.width.2
  let W := fun i => decide (i = 116 ∨ i = 127 ∨ i = 125 ∨ i = 121 ∨ i = 145 ∨ 2360 ≤ i)
  let D := descending p (i+1) x v
  let γ := (142,u k)::(120,u D.scale)::(138,u v.val)::(141,u D.i)::Context.fixed t
  have keep : Abs s 2636 γ := hs.sub (Live.sub (by live))
  have r := enter (P := machine p) (t := t) (R := R) (M := M) (N := N)
    (ρ := args p.base i x j) W hs ⟨by omega,by omega,bound.base.trans (by decide),
      Hint.lo_lt _,Hint.lo_lt _,Hint.hi_lt _,trivial⟩ (by live)
  have a := r.more (Entry.code t) 17 rfl (subtract h.base top hj)
  obtain ⟨u,val⟩ := divide h.base bound.base top
  have b := a.more (Entry.code t) 1 rfl (σ := out p.base i x j) (by
    refine Yields.alu (ws := [p.base^(i+1),p.base]) rfl rfl u val ?_
    exact ⟨_,rfl,by live⟩)
  obtain ⟨y,l,hy⟩ := b.leave ⟨by omega,(normAt_lt h.base small).trans (by decide),
    Hint.lo_lt _,Hint.hi_lt _,trivial⟩ keep (by
      simp [γ,Context.fixed,Context.complete,Context.destination,Entry.initial,W])
  have size := count h
  have idx : p.width-i-1 = p.width-(i+1) := by omega
  have ready : Abs y 2654 (pending t (descending p i (Digits.remaining p.base i x j) v) k) := by
    simp only [pending,LoopState.descending,idx]
    exact hy.sub (Live.sub (by live))
  obtain ⟨z,m,hz⟩ := descend (R := R) (M := M) (N := N) width (by omega) ready rfl
  exact ⟨z,l.before m,hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Update

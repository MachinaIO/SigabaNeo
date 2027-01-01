import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetStageReady

/-!
# The range check and dispatch after each draw

Every successful draw lies in the signed interval tested at instruction
2619. The sampled flag therefore determines whether the kernel exits
through its failure path.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Guard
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

variable {base w e : ℕ} {b : Bool} {γ : SymRegs}

theorem signed {b : ℕ} (h : |j| ≤ (limit b : ℤ)) : -2^63 ≤ j ∧ j < 2^63 := by
  have := limit_le b
  rw [abs_le] at h
  omega

theorem lift {b n : ℕ} (h : |j| ≤ 16 * liftHalf b n + 1) :
    |j| ≤ (limit b : ℤ) := by
  have le : liftHalf b n ≤ 2^gLog b := Trial.lift_le _ _ _ _
  have pos := Nat.two_pow_pos (gLog b)
  unfold limit
  omega

private theorem inside (h : |j| ≤ (limit base : ℤ)) :
    (AluOp.setp .lt 64 false).apply
      [(AluOp.add 64).apply [lo j,limit base],2*limit base+1] = 1 := by
  have := limit_le base
  rw [abs_le] at h
  have add : (AluOp.add 64).apply [lo j,limit base] = (j+limit base).toNat := by
    simp only [AluOp.apply,lo,ofInt]
    omega
  rw [add]
  simp only [AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,decide_eq_true_eq]
  split_ifs <;> omega

private def cond (base : ℕ) (j : ℤ) (i e : ℕ) :=
  (AluOp.selp).apply [1,0,(AluOp.or 1).apply [(AluOp.setp .le 32 false).apply [i,e],
    (AluOp.setp .lt 64 false).apply [(AluOp.add 64).apply [lo j,limit base],2*limit base+1]]]

private theorem allow (h : |j| ≤ (limit base : ℤ)) : cond base j i e = 1 := by
  unfold cond
  rw [inside h]
  simp only [AluOp.apply]
  split <;> rfl

private theorem result (h : |j| ≤ (limit base : ℤ)) (b : Bool) :
    Yields (((kernel base w).body.drop 2618).take 7)
      [(236,lo j),(237,b.toNat),(141,i),(117,e)] [(2353,(!b).toNat)] := by
  have eq : (AluOp.setp .eq 32 true).apply
      [(AluOp.and 32).apply [b.toNat,cond base j i e],0] = (!b).toNat := by
    rw [allow h]
    cases b <;> rfl
  exact ⟨_,rfl,congrArg some eq,trivial⟩

private theorem test (h : |j| ≤ (limit p.base : ℤ)) (hi : d.i < p.width) (hw : p.width ≤ 60)
    (hs : Abs s 2618 γ) (facts : Distance.Trace.reads γ
      [(236,lo j),(237,b.toNat),(141,d.i),(117,extraCount p.base p.width)])
    (small : ∀ a ∈ γ, a.1 < 2347) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ Abs z (if b then 2626 else 30) γ := by
  let W := fun i => decide (2347 ≤ i)
  have e : extraCount p.base p.width ≤ p.width := Nat.sub_le _ _
  have a := enter (P := machine p) (t := t) (R := R) (M := M) (N := N) W hs
    (ρ := [(236,lo j),(237,b.toNat),(141,d.i),(117,extraCount p.base p.width)])
    ⟨Hint.lo_lt _,by cases b <;> decide,by omega,by omega,trivial⟩ facts
  have u := a.segment (Entry.code t) 7 rfl (result h b)
  have keep : ∀ a ∈ γ, W a.1 = false := fun a ha =>
    decide_eq_false (not_le.mpr (small a ha))
  cases b
  · have r := u.jump (Entry.code t) (p := 2353) (dest := 30) rfl rfl
    obtain ⟨z,l,hz⟩ := (r.keep (σ := []) trivial).leave trivial hs keep
    exact ⟨z,l,hz⟩
  · have r := u.fall (Entry.code t) (p := 2353) (dest := 30) rfl rfl
    obtain ⟨z,l,hz⟩ := (r.keep (σ := []) trivial).leave trivial hs keep
    exact ⟨z,l,hz⟩

theorem missing (hi : d.i < p.width) (hw : p.width ≤ 60) (hs : Abs s 2618 (Context.missing t d)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ Abs z 30 (Context.complete t 0 1) := by
  obtain ⟨z,l,hz⟩ := test (R := R) (M := M) (N := N) (b := false) (j := 0)
    (by simp) hi hw hs (by live) (by
      simp [Context.missing,Context.steady,Context.fixed,Context.complete,
        Context.destination,Entry.initial])
  exact ⟨z,l,hz.sub (Live.sub (by live))⟩

def target (i e : ℕ) := if e < i then 2629 else if i = e then 2658 else 2673

theorem dispatch (hi : d.i < p.width) (hw : p.width ≤ 60) (h : |j| ≤ (limit p.base : ℤ))
    (hs : Abs s 2618 (Context.done t d j k)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧
      Abs z (target d.i (extraCount p.base p.width)) (Context.done t d j k) := by
  let e := extraCount p.base p.width
  let W := fun i => decide (2347 ≤ i)
  have le : e ≤ p.width := Nat.sub_le _ _
  have keep : ∀ a ∈ Context.done t d j k, a.1 < 2347 := by
    simp [Context.done,Context.loop,Context.steady,Context.fixed,
      Context.complete,Context.destination,Entry.initial]
  have frame : ∀ a ∈ Context.done t d j k, W a.1 = false :=
    fun a ha => decide_eq_false (not_le.mpr (keep a ha))
  obtain ⟨y,l,hy⟩ := test (R := R) (M := M) (N := N) (b := true) h hi hw hs (by live) keep
  change Abs y 2626 _ at hy
  have a := enter (P := machine p) (t := t) (R := R) (M := M) (N := N) W hy
    (ρ := [(141,d.i),(117,e)]) ⟨by omega,by omega,trivial⟩ (by live)
  have r := a.more (Entry.code t) 1 rfl (σ := [(2354,before e d.i)])
    ⟨_,rfl,congrArg some (Update.greater (by omega) (by omega)),trivial⟩
  by_cases gt : e < d.i
  · have u := r.jump (Entry.code t) (p := 2354) (dest := 2629) rfl
      (congrArg some (show before e d.i = 1 by simp [before,gt]))
    obtain ⟨z,m,hz⟩ := (u.keep (σ := []) trivial).leave trivial hy frame
    exact ⟨z,l.before m,by rw [target,ite_eq_left gt]; exact hz⟩
  have u := r.fall (Entry.code t) (p := 2354) (dest := 2629) rfl
    (congrArg some (show before e d.i = 0 by simp [before,gt]))
  obtain ⟨y₁,m,h₁⟩ := (u.keep (σ := []) trivial).leave trivial hy frame
  obtain ⟨y₂,o,h₂⟩ := branch (R := R) (M := M) (N := N) h₁ (Entry.code t)
    (dest := 2655) (g := none) rfl rfl
  have a₂ := enter (P := machine p) (t := t) (R := R) (M := M) (N := N) W h₂
    (ρ := [(141,d.i),(117,e)]) ⟨by omega,by omega,trivial⟩ (by live)
  have r₂ := a₂.more (Entry.code t) 1 rfl (σ := [(2370,(decide (d.i = e)).toNat)])
    ⟨_,rfl,congrArg some (Update.equal (by omega) (by omega)),trivial⟩
  by_cases eq : d.i = e
  · have u₂ := r₂.jump (Entry.code t) (p := 2370) (dest := 2658) rfl
      (congrArg some (show (decide (d.i = e)).toNat = 1 by simp [eq]))
    obtain ⟨z,v,hz⟩ := (u₂.keep (σ := []) trivial).leave trivial h₂ frame
    exact ⟨z,l.before (m.before (o.before v)),by rw [target,ite_eq_right gt,ite_eq_left eq]; exact hz⟩
  have u₂ := r₂.fall (Entry.code t) (p := 2370) (dest := 2658) rfl
    (congrArg some (show (decide (d.i = e)).toNat = 0 by simp [eq]))
  obtain ⟨y₃,v,h₃⟩ := (u₂.keep (σ := []) trivial).leave trivial h₂ frame
  obtain ⟨z,r₃,hz⟩ := branch (R := R) (M := M) (N := N) h₃ (Entry.code t)
    (dest := 2673) (g := none) rfl rfl
  exact ⟨z,l.before (m.before (o.before (v.before r₃))),
    by rw [target,ite_eq_right gt,ite_eq_right eq]; exact hz⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Guard

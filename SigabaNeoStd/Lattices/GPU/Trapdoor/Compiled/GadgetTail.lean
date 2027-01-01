import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDraw

/-!
# Acceptance and retry at the end of a ballot

A failed exact comparison and a silent ballot meet at instruction
2613. Both check the size of the next complete prefix before looping.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

open Entry (Params Id machine)
open LiftFix (lo)
open Hint (lo_lt)
open Distance.Trace (enter)
open StreamGuard (step_fit)

namespace Draw

variable {p : Params} {t : Id p} {s : Thread} {R : WriteSet} {M N : Mem}
  {d : Draw p} {k : ℕ} {j : ℤ} {b : Bool}

private theorem retry (hk : k ≤ Read.stop p+16)
    (hs : Abs s 2613 (Context.ballot t d.state d.param k)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ d.Start k t z := by
  let W := fun i => decide (i = 2345 ∨ i = 2346 ∨ i = 236 ∨ i = 237)
  let n := k+d.param.step
  have size : Read.stop p ≤ 2184 := column_le p.base d.ready.width
  have steps := d.param.steps
  have a := enter (P := machine p) (t := t) (R := R) (M := M) (N := N)
    (ρ := [(142,k),(239,d.param.step)]) W hs ⟨by omega,step_fit _,trivial⟩ (by live)
  have add : (AluOp.add 32).apply [k,d.param.step] = n := Nat.mod_eq_of_lt (by omega)
  have cmp : (AluOp.setp .lt 32 false).apply
      [(AluOp.add 32).apply [k,d.param.step],Read.stop p+1] = before n (Read.stop p+1) := by
    rw [add,Update.less (by omega) (by omega)]
  have c := a.segment (Entry.code t) 4 rfl
    (σ := [(2346,before n (Read.stop p+1)),(237,0),(236,0)])
    ⟨_,rfl,congrArg some cmp,rfl,rfl,trivial⟩
  have frame : ∀ e ∈ Context.ballot t d.state d.param k, W e.1 = false := by
    simp [Context.ballot,Context.kept,Context.steady,Context.fixed,
      Context.complete,Context.destination,Entry.initial,W]
  unfold Start
  by_cases h : n ≤ Read.stop p
  · have yes : before n (Read.stop p+1) = 1 := by simp [before,Nat.lt_succ_of_le h]
    have r := c.jump (Entry.code t) (p := 2346) (dest := 313) rfl (congrArg some yes)
    obtain ⟨z,l,hz⟩ := r.leave ⟨pred_lt _ _,by decide,by decide,trivial⟩ hs frame
    exact ⟨z,l,by rw [ite_eq_left h]; exact hz.sub (Live.sub (by live))⟩
  · have no : before n (Read.stop p+1) = 0 := by simp [before,show ¬n < Read.stop p+1 by omega]
    have r := c.fall (Entry.code t) (p := 2346) (dest := 313) rfl (congrArg some no)
    obtain ⟨z,l,hz⟩ := r.leave ⟨pred_lt _ _,by decide,by decide,trivial⟩ hs frame
    exact ⟨z,l,by rw [ite_eq_right h]; exact hz.sub (Live.sub (by live))⟩

theorem empty (hk : k+d.param.step ≤ Read.stop p)
    (hs : Abs s 2612 (Context.ballot t d.state d.param k)) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ d.Start (k+8*d.param.step) t z := by
  have size : Read.stop p ≤ 2184 := column_le p.base d.ready.width
  have steps := d.param.steps
  have a := enter (P := machine p) (t := t) (R := R) (M := M) (N := N)
    (ρ := [(142,k),(253,8*d.param.step)]) (fun i => i == 142) hs
    ⟨by omega,by omega,trivial⟩ (by live)
  have c := a.more (Entry.code t) 1 rfl (σ := [(142,k+8*d.param.step)])
    ⟨_,rfl,congrArg some (Nat.mod_eq_of_lt (show k+8*d.param.step < 2^32 by omega)),trivial⟩
  have kept : Abs s 2612 (Context.kept t d.state d.param) := hs.sub (Live.sub (by live))
  obtain ⟨y,l,hy⟩ := c.leave ⟨by omega,trivial⟩ kept
    (fun e he => beq_eq_false_iff_ne.mpr (Context.kept_regs e he).2.2)
  obtain ⟨z,m,hz⟩ := retry (R := R) (M := M) (N := N) (d := d) (k := k+8*d.param.step)
    (by omega) hy
  exact ⟨z,l.before m,hz⟩

def Next (d : Draw p) (j : ℤ) (n : ℕ) (b : Bool) : Id p → Thread → Prop :=
  if b then d.End (some (j,n)) else d.Start n

theorem receive (hk : k ≤ Read.stop p) (hs : d.Received j k b t s) :
    ∃ z, Lane (machine p) t R M N s z blank ∧ d.Next j k b t z := by
  let W := fun i => decide (i = 2344 ∨ i = 237 ∨ i = 236)
  unfold Received at hs
  have a := enter (P := machine p) (t := t) (R := R) (M := M) (N := N)
    (ρ := [(2342,b.toNat),(453,lo j)]) W hs
    ⟨by cases b <;> decide,lo_lt _,trivial⟩ (by live)
  have c := a.more (Entry.code t) 3 rfl (σ := [(2344,(!b).toNat),(237,1),(236,lo j)])
    ⟨_,rfl,by cases b <;> rfl,rfl,rfl,trivial⟩
  have frame : ∀ e ∈ (2342,u b.toNat)::(453,u (lo j))::Context.ballot t d.state d.param k,
      W e.1 = false := by
    simp [Context.ballot,Context.kept,Context.steady,Context.fixed,
      Context.complete,Context.destination,Entry.initial,W]
  cases b
  · have r := c.jump (Entry.code t) (p := 2344) (dest := 2613) rfl rfl
    obtain ⟨y,l,hy⟩ := r.leave ⟨by decide,by decide,lo_lt _,trivial⟩ hs frame
    obtain ⟨z,m,hz⟩ := retry (R := R) (M := M) (N := N) (d := d) (k := k) (by omega)
      (hy.sub (Live.sub (by live)))
    exact ⟨z,l.before m,hz⟩
  · have r := c.fall (Entry.code t) (p := 2344) (dest := 2613) rfl rfl
    obtain ⟨y,l,hy⟩ := r.leave ⟨by decide,by decide,lo_lt _,trivial⟩ hs frame
    obtain ⟨z,m,hz⟩ := branch (R := R) (M := M) (N := N) hy (Entry.code t)
      (dest := 2618) (g := none) rfl rfl
    exact ⟨z,l.before m,hz.sub (Live.sub (by live))⟩

end Draw

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDraw

/-!
# Branching after the three shuffles of the winning prefix

Only the designated lane loads the three additional words on a tie.
Every other lane advances the cursor by the same amount. A short
tail fails before any of the three loads.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 6000000

open Entry (Params Id machine lane coeff Active)
open LiftFix (lo)
open Distance.Trace (enter push)
open Sum.DecisionFirst.FP (look_mem)

namespace Draw

variable {p : Params} {t : Id p} {R : WriteSet} {M N : Mem} {s : Thread} {ρ : SymRegs}
  {f : ℕ → Trial.Prefix} {k c w n : ℕ} {b : Bool} {d : Draw p}

theorem codes_accept {d : Draw p} (verdict : Trial.verdict d.param (f w) = some true) :
    d.codes f w = 1 := by
  rw [codes,verdict]
  rfl

theorem codes_tie {d : Draw p} (verdict : Trial.verdict d.param (f w) = none) :
    d.codes f w = 2 := by
  rw [codes,verdict]
  rfl

/-- The initial flag of a lane: its own test is an acceptance. -/
noncomputable def own (d : Draw p) (f : ℕ → Trial.Prefix) (l : ℕ) : ℕ :=
  if d.codes f l = 1 then 1 else 0

theorem own_le (d : Draw p) (f : ℕ → Trial.Prefix) (l : ℕ) : d.own f l ≤ 1 := by
  unfold own
  split <;> omega

/-- The winner sends the bit `b`. -/
theorem flags_winner (d : Draw p) (f : ℕ → Trial.Prefix) (w : ℕ) (b : Bool) :
    d.flags f w b w = b.toNat :=
  ite_eq_left rfl

/-- Every other lane sends its initial flag. -/
theorem flags_other {d : Draw p} {l : ℕ} (ne : w ≠ l) : d.flags f w b l = d.own f l :=
  ite_eq_right (Ne.symm ne)

/-- An accepted winner also sends its initial flag. -/
theorem flags_accept {d : Draw p} (code : d.codes f w = 1) (l : ℕ) :
    d.flags f w true l = d.own f l := by
  by_cases e : l = w
  · subst e
    rw [flags_winner,own,ite_eq_left code]
    rfl
  · exact flags_other (Ne.symm e)

/-- The winning integer, shuffle controls and registers needed for a retry. -/
noncomputable def shared (d : Draw p) (f : ℕ → Trial.Prefix) (w : ℕ) (t : Id p) : SymRegs :=
  (453,Vote.value d.param f w)::(443,u w)::(448,6175)::Context.kept t d.state d.param

noncomputable def pending (d : Draw p) (f : ℕ → Trial.Prefix) (w n : ℕ) (t : Id p) :=
  (142,u n)::(455,u (d.own f (lane t)))::d.shared f w t

noncomputable def exactInput (d : Draw p) (f : ℕ → Trial.Prefix) (w n : ℕ) (t : Id p) :=
  (459,u (n+3))::(445,u n)::(Offer.fields d.param (f (lane t)) ++ d.shared f w t)

private theorem unequal {i j : ℕ} (hi : i < 2^31) (hj : j < 2^31) :
    (AluOp.setp .ne 32 true).apply [i,j] = if i = j then 0 else 1 := by
  have I : Lachesis.toInt 32 i = i := by unfold Lachesis.toInt; split <;> omega
  have J : Lachesis.toInt 32 j = j := by unfold Lachesis.toInt; split <;> omega
  simp [AluOp.apply,Cmp.on,Cmp.test,I,J]

private def writes (i : ℕ) := decide (458 ≤ i ∧ i ≤ 461 ∨ i = 142 ∨ i = 236 ∨ i = 237)

/-- All four paths of the guard. -/
theorem route (hw : w < 8) (hn : d.next c w ≤ Read.stop p) (hs : d.Sent f c w t s)
    (active : d.codes f w = 1 ∨ d.codes f w = 2) :
    let n := d.next c w
    ∃ z, Lane (machine p) t R M N s z blank ∧
      if d.codes f w = 1 then Abs z 2605 (d.pending f w n t)
      else if n+3 ≤ Read.stop p then
        if w = lane t then Abs z 534 (d.exactInput f w n t)
        else Abs z 2605 (d.pending f w (n+3) t)
      else d.End none t z := by
  intro n
  change n ≤ Read.stop p at hn
  have size : Read.stop p ≤ 2184 := column_le p.base d.ready.width
  have hl := Entry.lane_lt t
  have small := d.small f w
  let γ := (455,u (d.own f (lane t)))::(445,u n)::
    (Offer.fields d.param (f (lane t)) ++ d.shared f w t)
  unfold Sent at hs
  have keep : Abs s 522 γ := hs.sub (Live.sub (by live))
  have frame : ∀ e ∈ γ, writes e.1 = false := by
    simp [γ,writes,shared,Offer.fields,Candidate.result,push,Context.kept,Context.steady,
      Context.fixed,Context.complete,Context.destination,Entry.initial]
  have a := enter (P := machine p) (t := t) (R := R) (M := M) (N := N)
    (ρ := [(456,d.codes f w),(445,n),(443,w),(128,lane t)]) writes hs
    ⟨by omega,by omega,by omega,by omega,trivial⟩ (by live)
  have r := a.more (Entry.code t) 2 rfl
    (σ := [(458,if d.codes f w = 2 then 0 else 1),(142,n),(445,n),(443,w),(128,lane t)])
    ⟨_,rfl,congrArg some (unequal (by omega) (by decide)),by live⟩
  by_cases yes : d.codes f w = 1
  · have j := r.jump (Entry.code t) (p := 458) (dest := 2605) rfl
      (congrArg some (ite_eq_right (by omega)))
    obtain ⟨z,l,hz⟩ := j.leave ⟨by split <;> decide,by omega,by omega,by omega,by omega,trivial⟩
      keep frame
    refine ⟨z,l,?_⟩
    rw [ite_eq_left yes]
    exact hz.sub (Live.sub (by live))
  simp only [ite_eq_right yes]
  have j := r.fall (Entry.code t) (p := 458) (dest := 2605) rfl
    (congrArg some (ite_eq_left (active.resolve_left yes)))
  have add : (AluOp.add 32).apply [n,3] = n+3 := Nat.mod_eq_of_lt (by omega)
  have cmp : (AluOp.setp .gt 32 false).apply [(AluOp.add 32).apply [n,3],Read.stop p] =
      if Read.stop p < n+3 then 1 else 0 := by
    rw [add,StreamGuard.flag (by omega) (by omega)]
  have g := j.segment (Entry.code t) 5 rfl
    (σ := [(459,n+3),(460,if Read.stop p < n+3 then 1 else 0),(237,0),(236,0),
      (443,w),(128,lane t)])
    ⟨_,rfl,congrArg some add,congrArg some cmp,by live⟩
  by_cases room : n+3 ≤ Read.stop p
  · simp only [ite_eq_left room]
    have u := g.fall (Entry.code t) (p := 460) (dest := 2618) rfl
      (congrArg some (ite_eq_right (not_lt.mpr room)))
    have v := u.more (Entry.code t) 2 rfl
      (σ := [(461,if w = lane t then 0 else 1),(142,n+3),(459,n+3)])
      ⟨_,rfl,congrArg some (unequal (by omega) (by omega)),by live⟩
    by_cases win : w = lane t
    · have x := v.fall (Entry.code t) (p := 461) (dest := 2605) rfl
        (congrArg some (ite_eq_left win))
      obtain ⟨z,l,hz⟩ := x.leave ⟨by split <;> decide,by omega,by omega,trivial⟩ keep frame
      exact ⟨z,l,by rw [ite_eq_left win]; exact hz.sub (Live.sub (by live))⟩
    · have x := v.jump (Entry.code t) (p := 461) (dest := 2605) rfl
        (congrArg some (ite_eq_right win))
      obtain ⟨z,l,hz⟩ := x.leave ⟨by split <;> decide,by omega,by omega,trivial⟩ keep frame
      exact ⟨z,l,by rw [ite_eq_right win]; exact hz.sub (Live.sub (by live))⟩
  · have x := g.jump (Entry.code t) (p := 460) (dest := 2618) rfl
      (congrArg some (ite_eq_left (not_le.mp room)))
    obtain ⟨z,l,hz⟩ := x.leave
      ⟨by omega,by split <;> decide,by decide,by decide,by omega,by omega,trivial⟩ keep frame
    exact ⟨z,l,by rw [ite_eq_right room]; exact hz.sub (Live.sub (by live))⟩

end Draw

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Sampling

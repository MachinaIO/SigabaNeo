import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetSample
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetSaved
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetDigitEntry
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetColumnTrace

/-!
# Descending through the digit stores

From position i the next scalar draw supplies digit i and its cursor.
Only the leader stores it. The lower positions never overwrite it. The
last draw also writes the exact signed remainder at position zero.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Column
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open SigabaNeo.Lattices.Trapdoor.MP12
open Entry (Params Id coeff)
open Octet (Complete)
open Sampling (Draw)
open Read (attempts)

variable {p : Params} {k c i : ℕ} {j : Job p k} {x y : ℤ} {M N : Mem}
    {f : Tape} {a : Values}

/-- The saved digits on the successful path. On failure the epilogue
clears the whole column, including any prefix that was already stored. -/
def Stored (j : Job p k) (M : Mem) (o : Option (ZV i)) :=
  ∀ z, o = some z → ∀ r : Fin i, |z r| ≤ 1024 ∧ j.Saved M r.val (z r)

theorem Stored.push {o : Option (ZV i)} (h : Stored j M o)
    (hy : |y| ≤ 1024) (m : j.Saved M i y) :
    Stored j M (o.map (fun u => Fin.snoc u y)) := by
  intro z e r
  cases o with
  | none => contradiction
  | some v =>
    cases e
    induction r using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact ⟨hy,m⟩
    | cast i => simp only [Fin.snoc_castSucc]; exact h v rfl i

def Finished (o : Option (ZV i)) (t : Id p) (s : Thread) :=
  Abs s 5019 (Context.complete t 0 (if o.isNone then 1 else 0))

private theorem enterLoop (hi : i < 30) (hx : Bounded (i+1) x) (hc : c ≤ attempts)
    (tail : Complete j.goal M ((Draw.digit i x hi hx).Start c)) :
    Complete j.goal M (fun t s => Abs s 2510 (Context.loop t (i+1) x c)) := by
  have small : c+1 < 2^32 := by unfold attempts at hc; omega
  exact tail.plain fun _ _ _ h => Context.start hi hx small h

private theorem pair (setup : Setup p f a) (h : Inputs p M) (hy : |y| ≤ 1024)
    (hx : Bounded 0 (Digits.remaining 2 0 x y))
    (tail : ∀ N, Inputs p N → j.Above M N 2 →
      Stored j N (some (Fin.snoc (fun _ : Fin 1 => Digits.remaining 2 0 x y) y)) →
      Complete j.goal N (fun t s => Abs s 5019 (Context.complete t 0 0))) :
    Complete j.goal M (fun t s => Abs s 4961 (Context.accepted t 0 x y c)) := by
  obtain ⟨N,change,one,zero,keep⟩ := j.storePair M y (Digits.remaining 2 0 x y)
  have initial : Stored j N (some (fun _ : Fin 1 => Digits.remaining 2 0 x y)) := by
    intro z eq r
    cases eq
    have e : r.val = 0 := by omega
    exact ⟨hx.last,e.symm ▸ zero⟩
  have done := tail N (h.change change) keep (initial.push hy one)
  exact done.before change fun t _ ht hs => Return.last setup.rows setup.input.admit
    (j.act ht) le_rfl hy hx.last (one t ht) (zero t ht) hs

theorem Descent.execute {o : Option (ZV (i+1))}
    (tr : Descent (words f k) i c x o) (setup : Setup p f a)
    (pos : 0 < i) (hx : Bounded i x) (hc : c ≤ attempts) (h : Inputs p M)
    (tail : ∀ N, Inputs p N → j.Above M N (i+1) → Stored j N o →
      Complete j.goal N (Finished o)) :
    Complete j.goal M (fun t s => Abs s 2510 (Context.loop t i x c)) := by
  induction tr generalizing M with
  | last => omega
  | @failed i c x hi draw =>
    refine enterLoop hi hx hc (draw.execute (d := .digit i x hi hx)
      (Trial.digit_binding i hi x hx) setup.tape h ?_)
    intro N hn keep
    have done := tail N hn (Job.Above.preserves j keep _) (by rintro _ e; contradiction)
    exact done.plain fun _ _ _ hs => Return.missing hs
  | @more i c x y n o hi draw rest ih =>
    have ⟨hy,hx'⟩ := digit_bound hi hx draw
    have used := (draw.position rfl).2
    refine enterLoop hi hx hc (draw.execute (d := .digit i x hi hx)
      (Trial.digit_binding i hi x hx) setup.tape h ?_)
    intro K hk keep
    cases i with
    | zero =>
      cases rest
      exact pair setup hk hy hx' fun N hn above saved =>
        tail N hn ((Job.Above.preserves j keep _).trans above) saved
    | succ i =>
      obtain ⟨N,change,new,old⟩ := j.store K (i+1) hi y
      have next := ih (Nat.zero_lt_succ _) hx' used (hk.change change)
      have done : Complete j.goal N (fun t s =>
          Abs s 2510 (Context.loop t (i+1) (Digits.remaining 2 (i+1) x y) n)) := by
        apply next
        intro L hl above saved
        have unchanged := (Job.Above.preserves j keep _).trans
          (old.trans (above.mono (Nat.le_succ _)))
        have rows := saved.push hy (above _ le_rfl _ new)
        have finish := tail L hl unchanged rows
        cases o <;> exact finish
      exact done.before change fun t _ ht hs => Return.next setup.rows setup.input.admit
        (j.act ht) le_rfl (Nat.zero_lt_succ _) hi hy (new t ht) hs

/-- A complete column from its initial lift ballot to the status branch. -/
theorem Trace.execute {o : Option (ZV 31)} {v : ZMod 2013265921}
    (tr : Trace (words f k) v o) (setup : Setup p f a) (h : Inputs p M)
    (tail : ∀ N, Inputs p N → Stored j N o → Complete j.goal N (Finished o)) :
    Complete j.goal M ((Draw.lift v).Start 0) := by
  cases tr with
  | failed draw =>
    exact draw.execute (d := .lift v) (Trial.lift_binding v) setup.tape h fun _ hn _ =>
      tail _ hn (by rintro _ e; contradiction)
  | lifted draw rest =>
    obtain ⟨hy,hx⟩ := lift_bound draw
    refine draw.execute (d := .lift v) (Trial.lift_binding v) setup.tape h ?_
    intro N hn _
    have after := rest.execute (j := j) setup (by decide) hx (draw.position rfl).2 hn
      (fun K hk _ => tail K hk)
    exact after.plain fun _ _ _ hs => Return.lift hy hs

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Column

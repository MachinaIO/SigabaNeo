import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetReturn
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetUpdateDigit
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetSaved

/-!
# Execution of the positional part of a column

The descent visits successively lower rows. The induction invariant
keeps all rows above the current position, including the redundant
digits. A failed draw leaves those rows for the clearing loop.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Column
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 5000000

open SigabaNeo.Lattices.Trapdoor.MP12 Geometric
open Entry (Params Id coeff)
open Octet (Complete)
open Sampling (Draw)
open RadixTrace (words)
open Read (stop)
open LoopState (early descending)

variable {p : Params} {k c i l r : ℕ} {j : Job p k} {x y : ℤ} {M N : Mem}
    {f : Tape} {a : Values} {v : ZMod 2013265921} {d : LoopState} {q : Trial.Params}

/-- The saved digits on the successful path. On failure the epilogue
clears the whole column, including any prefix that was already stored. -/
def Stored (j : Job p k) (M : Mem) (o : Option (ZV i)) :=
  ∀ z, o = some z → ∀ r : Fin i, |z r| ≤ (limit p.base : ℤ) ∧ j.Saved M r.val (z r)

theorem Stored.push {o : Option (ZV i)} (h : Stored j M o)
    (hy : |y| ≤ (limit p.base : ℤ)) (m : j.Saved M i y) :
    Stored j M (o.map (fun u => Fin.snoc u y)) := by
  intro z e r
  cases o with
  | none => contradiction
  | some v =>
    cases e
    induction r using Fin.lastCases with
    | last => simp only [Fin.snoc_last]; exact ⟨hy,m⟩
    | cast i => simp only [Fin.snoc_castSucc]; exact h v rfl i

def Finished {α : Type} (o : Option α) (t : Id p) (s : Thread) :=
  Abs s 30 (Context.complete t 0 (if o.isNone then 1 else 0))

/-- In either kind of digit stage, store in the leader and continue
from the same registers on all lanes. -/
theorem write (setup : Setup p f a) (extra : Bool) (hi : i < p.width)
    (hd : d.i < p.width) (hj : |y| ≤ (limit p.base : ℤ))
    (idx : (if extra then Nat.clog p.base 2013265921+d.i else p.width-d.i) = i)
    (dest : Guard.target d.i (extraCount p.base p.width) = if extra then 2673 else 2629)
    (tail : ∀ N, Octet.Change j.goal M N (fun t => DigitStore.target t i) →
      j.Saved N i y → (∀ u, u ≠ i → ∀ z, j.Saved M u z → j.Saved N u z) →
      Complete j.goal N (fun t s => Abs s (if extra then 2680 else 2636) (Context.done t d y l))) :
    Complete j.goal M (fun t s => Abs s 2618 (Context.done t d y l)) := by
  obtain ⟨N,ch,new,old⟩ := j.store M i hi y
  refine (tail N ch new old).before ch ?_
  intro t s ht hs
  have hw := setup.input.bounded.width.2
  obtain ⟨z,b,hz⟩ := Guard.dispatch (R := j.goal.read t) (M := M) (N := N) hd hw hj hs
  rw [dest] at hz
  obtain ⟨u,g,hu⟩ := DigitStore.save (R := j.goal.read t) (M := M)
    extra setup.rows setup.input.admit (j.act ht) hw hd hi idx (new t ht) hz
  exact ⟨u,b.before g,hu⟩

theorem missing (ready : d.Ready p.base p.width q)
    (done : Complete j.goal M (fun t s => Abs s 30 (Context.complete t 0 1))) :
    Complete j.goal M (fun t s => Abs s 2618 (Context.missing t d)) :=
  done.plain fun _ _ _ hs => Guard.missing ready.index ready.width hs

theorem descent (h : Config p) {o : Option (ZV (i+1))}
    (tr : RadixTrace.Descent h.prefixRadix (words p.base p.width f k) (stop p) i c x o)
    (setup : Setup p f a) (hc : c ≤ stop p) (mem : Inputs p M)
    (tail : ∀ N, Inputs p N → j.Above M N (i+1) → Stored j N o →
      Complete j.goal N (Finished o)) :
    Complete j.goal M (fun t s => Abs s (Update.next i) (Context.loop t (descending p i x v) c)) := by
  have hw := setup.input.bounded.width
  induction tr generalizing M with
  | @last c x range =>
    have hx : |x| ≤ (limit p.base : ℤ) := by exact_mod_cast range
    obtain ⟨N,ch,new,old⟩ := j.store M 0 hw.1 x
    have keep : j.Above M N 1 := fun r hr => old r (by omega)
    have stored : Stored j N (some (fun _ : Fin 1 => x)) := by
      rintro _ e r
      cases e
      have er : r.val = 0 := by omega
      exact ⟨hx,er.symm ▸ new⟩
    exact (tail N (mem.change ch) keep stored).before ch fun t _ ht hs =>
      Return.last setup.rows setup.input.admit (j.act ht) hw.1 hx (new t ht) hs
  | @failed i c x hi bound draw =>
    have ready := LoopState.digit (v := v) h hw.2 hi bound
    refine Draw.execute (j := j) ⟨_,_,ready⟩ hc draw
      (Trial.digit_binding h.prefixRadix i hi x bound) setup.tape mem ?_
    intro N hn keep
    exact missing (j := j) ready (tail N hn (Job.Above.preserves j keep _) (by rintro _ e; contradiction))
  | @more i c x y l o hi bound draw range rest ih =>
    have ready := LoopState.digit (v := v) h hw.2 hi bound
    have hy : |y| ≤ (limit p.base : ℤ) := by exact_mod_cast range
    have size := LoopState.position h hi
    refine Draw.execute (j := j) ⟨_,_,ready⟩ hc draw
      (Trial.digit_binding h.prefixRadix i hi x bound) setup.tape mem ?_
    intro K hk keep
    have idx : p.width-(p.width-(i+1)) = i+1 := by omega
    have dest : Guard.target (p.width-(i+1)) (extraCount p.base p.width) = 2629 :=
      ite_eq_left (LoopState.position h hi)
    refine write (j := j) (l := l) setup false (show i+1 < p.width by omega)
      ready.index hy idx dest ?_
    intro N ch new old
    have pre : j.Above M N (i+1+1) := (Job.Above.preserves j keep _).trans
      (fun u hu => old u (by omega))
    have out := ih (draw.position rfl).2 (hk.change ch) (fun L hl above saved => by
      have rows := saved.push hy (above _ le_rfl _ new)
      have done := tail L hl (pre.trans (above.mono (Nat.le_succ _))) rows
      cases o <;> exact done)
    exact out.plain fun _ _ _ hs => Update.digit h setup.input.bounded hi hy hs

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Column

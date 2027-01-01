import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetExtras

/-!
# A column of the decoded gadget sampler

The trace and the circuit read the same strided tape. Once all extra
digits have been written, the lift and the positional stages touch only
the minimal prefix. The status branch is reached with a complete column
or a failure flag, including when a draw runs out of tape.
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

open RadixTrace (residue digits digits_low digits_high)

private theorem initial_scale (h : Config p) :
    (scaleAt p.base 0 : ZMod 2013265921) = (p.base : ZMod 2013265921)^(last p.base+1) := by
  rw [Update.scale_cast,Nat.add_zero,prefix_size h]

private theorem toLift (h : Config p) {y : ZV (extraCount p.base p.width)}
    (ex : RadixTrace.Extras h.prefixRadix (words p.base p.width f k) (stop p)
      (extraCount p.base p.width) 0 (some (y,c)))
    (setup : Setup p f a) (mem : Inputs p M)
    (tail : ∀ N, Inputs p N → ExtrasSaved j N 0 (some (y,c)) →
      Complete j.goal N (fun t s => Abs s 166 (Context.loop t
        (early p (extraCount p.base p.width) (residue p.base (last p.base) v y)) c))) :
    Complete j.goal M (fun t s => Abs s 166 (Context.loop t (early p 0 v) 0)) := by
  refine extras (j := j) h ex setup (Nat.zero_le _) mem (Nat.zero_add _) ?_
  intro N hn _ saved
  simpa only [ExtrasEnd,Nat.zero_add,initial_scale h,residue] using tail N hn saved

private theorem merge (h : Config p) {y : ZV (extraCount p.base p.width)}
    {o : Option (ZV (last p.base+1))}
    (ex : RadixTrace.Extras h.prefixRadix (words p.base p.width f k) (stop p)
      (extraCount p.base p.width) 0 (some (y,c)))
    (hs : ExtrasSaved j M 0 (some (y,c))) (keep : j.Above M N (last p.base+1))
    (lo : Stored j N o) :
    Stored j N ((o.map fun z => Fin.append z y).map (digits (count h))) := by
  intro z e u
  cases o with
  | none => contradiction
  | some w =>
    cases e
    change |digits (count h) (Fin.append w y) u| ≤ _ ∧
      j.Saved N u.val (digits (count h) (Fin.append w y) u)
    by_cases lt : u.val < last p.base+1
    · rw [digits_low _ _ _ _ lt]
      exact lo w rfl ⟨_,lt⟩
    have ge := not_lt.mp lt
    rw [digits_high _ _ _ _ ge]
    let i : Fin (extraCount p.base p.width) := ⟨u.val-(last p.base+1),by
      have := count h
      have := u.isLt
      omega⟩
    have eq : high p.base 0+i.val = u.val := by
      rw [high,Nat.add_zero,← prefix_size h]
      exact Nat.add_sub_of_le ge
    have prior := hs y c rfl i
    rw [eq] at prior
    exact ⟨extra_range (ex.range rfl i),keep _ ge _ prior⟩

theorem execute (h : Config p)
    {o : Option (ZV (last p.base+1+extraCount p.base p.width))}
    (tr : RadixTrace.Column h.prefixRadix (words p.base p.width f k) (stop p)
      (extraCount p.base p.width) v o)
    (setup : Setup p f a) (mem : Inputs p M)
    (tail : ∀ N, Inputs p N → Stored j N (o.map (digits (count h))) →
      Complete j.goal N (Finished (o.map (digits (count h))))) :
    Complete j.goal M (fun t s => Abs s 166 (Context.loop t (early p 0 v) 0)) := by
  have hw := setup.input.bounded.width.2
  cases tr with
  | extras ex =>
    exact extras (j := j) h ex setup (Nat.zero_le _) mem (Nat.zero_add _)
      fun _ hn _ _ => tail _ hn (by rintro _ e; contradiction)
  | @lift y c ex draw =>
    let w := residue p.base (last p.base) v y
    have ready := LoopState.lift (v := w) h hw
    refine toLift (j := j) h ex setup mem ?_
    intro N hn _
    refine Draw.execute (j := j) ⟨_,_,ready⟩ ((ex.position rfl).2 (Nat.zero_le _)) draw
      (Trial.lift_binding h.prefixRadix w) setup.tape hn ?_
    exact fun _ hk _ => missing (j := j) ready (tail _ hk (by rintro _ e; contradiction))
  | @descent y c z l o ex draw rest =>
    let w := residue p.base (last p.base) v y
    have ready := LoopState.lift (v := w) h hw
    have hz := Guard.lift (RadixTrace.lift_bound h.prefixRadix draw).1
    refine toLift (j := j) h ex setup mem ?_
    intro N hn extras
    refine Draw.execute (j := j) ⟨_,_,ready⟩ ((ex.position rfl).2 (Nat.zero_le _)) draw
      (Trial.lift_binding h.prefixRadix w) setup.tape hn ?_
    intro K hk keep
    have out := descent (j := j) (v := w) h rest setup (draw.position rfl).2 hk
      (fun L hl above rows => by
        have all := merge h ex extras ((Job.Above.preserves j keep _).trans above) rows
        have done := tail L hl all
        cases o <;> exact done)
    refine out.plain ?_
    intro t s ht hs
    obtain ⟨a,m,ha⟩ := Guard.dispatch (R := j.goal.read t) (M := K) (N := K)
      (k := l) ready.index hw hz hs
    have eq : Guard.target (extraCount p.base p.width) (extraCount p.base p.width) = 2658 := by
      simp [Guard.target]
    change Abs a (Guard.target (extraCount p.base p.width) _) _ at ha
    rw [eq] at ha
    obtain ⟨b,n,hb⟩ := Update.lift (R := j.goal.read t) (M := K) (N := K) h hw hz ha
    exact ⟨b,m.before n,hb⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Column

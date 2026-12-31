import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteExecution

/-!
# The decoded machine realizes all four cases of the white trace
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Round
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


open Entry (Params Id machine lane)
open Ballot (warpOf)

variable {p : Params} {a : Round p} {out : ℕ → ℤ} {bad : Bool} {cap : ℕ}
    {result : Id p → ℕ} {M : Mem}

/-- Completion starting just after the ballot which selects the lanes
requiring the additional three words of precision. -/
theorem Trace.execute (tr : Trace a bad out) (h : Setup p a.tape)
    (valid : a.Valid) (hb : a.row < 2*p.blocks) (im : Image p a.row out M)
    (hc : bad = true → cap = 1)
    (res : ∀ t : Id p, Entry.warp t = a.row →
      result t = if bad = true ∧ lane t = 0 then 1 else 0) :
    Complete p a.row a.made cap result M a.Tied := by
  induction tr generalizing M with
  | @«over» a out cap' zero =>
    rw [hc rfl]
    refine ⟨blank,M,fun _ e => e.elim,fun _ _ => rfl,fun v pre => ?_⟩
    refine Exit.overflow h.output valid.active hb valid.short ?_ (im.zero zero)
      h.apart (fun _ e => e.elim) (fun l m => h.free l (m.resolve_left id))
      (fun _ e => e.elim) (fun t ht => by simpa using res t ht)
    refine ⟨fun _ => blank,Owners.none _,?_⟩
    intro t ht
    obtain ⟨s,hs,e⟩ := pre t ht
    have path := hs.over (M := M) (R := inputs p a.row) h.input valid ht cap'
    rw [← e] at path
    exact path
  | @full a out fit done values =>
    apply toAccept h valid hb fit im
    intro N hn
    refine ⟨blank,N,fun _ e => e.elim,fun _ _ => rfl,fun v pre => ?_⟩
    have run := saveAll h valid hb fit values hn pre
    have good := run.map (J := fun _ s => s.fault = false ∧ s.pc = 2256)
      (fun _ _ _ c => by simpa only [Continue,ite_eq_left done] using c)
    have final := Exit.normal (cap := cap) (result := result) h.input.bounded.plain good
      h.apart
      (fun l m => h.free l (stores_tail m))
      (fun l m => Exit.tail_apart valid.active (stores_tail m))
      (fun t ht => by simpa using res t ht)
    rw [stores_all done] at final
    simpa only [blank,false_or] using final
  | @last a out fit short stop values zero =>
    apply toAccept h valid hb fit im
    intro N hn
    rw [hc rfl]
    refine ⟨blank,N,fun _ e => e.elim,fun _ _ => rfl,fun v pre => ?_⟩
    have run := saveAll h valid hb fit values hn pre
    have last := run.map (J := fun t s => Abs s 2239 (Overflow.arrived t a.count))
      (fun _ _ _ c => by
        simpa only [Continue,ite_eq_right (Nat.not_le.mpr short),
          ite_eq_right (Nat.not_lt.mpr stop)] using c)
    have final := Exit.overflow (result := result) h.output valid.active hb short
      last (hn.zero zero) h.apart stores_apart
      (fun l m => h.free l (n := a.made) (by rw [← stores_more]; exact m))
      (fun _ m => Exit.tail_apart valid.active (stores_tail m))
      (fun t ht => by simpa using res t ht)
    rw [stores_more] at final
    simpa only [blank,false_or] using final
  | @more a bad out fit short iter values rest ih =>
    apply toAccept h valid hb fit im
    intro N hn
    have valid' := valid.next fit short iter
    refine fromEnter (a := a.next) (W := a.stores p) (out := out) h valid' hb hn ?_
      a.stores_more (ih h valid' hb hn hc res)
    intro v pre
    exact (saveAll h valid hb fit values hn pre).map fun _ _ _ c => by
      simpa only [Continue,ite_eq_right (Nat.not_le.mpr short),ite_eq_left iter,Enter] using c

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Round

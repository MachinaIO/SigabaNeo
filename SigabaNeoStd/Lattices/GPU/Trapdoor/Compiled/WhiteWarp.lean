import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteTraceRun
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Read

/-!
# From kernel entry to the final stores of one white warp

The initial value of the output slice is immaterial. The memory in
`image` is a witness for the stores, transported back to the actual
launch state by agreement on the bytes read by this warp.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


open Entry (Params Id machine lane)
open Ballot (warpOf)

variable {p : Params} {f : Tape} {k cap : ℕ} {bad : Bool} {out : ℕ → ℤ}
    {result : Id p → ℕ} {M : Mem}

private theorem image (h : Setup p f) (k : ℕ) (out : ℕ → ℤ) :
    ∃ M, Image p k out M ∧ (∀ l, inputs p k l → M l = (machine p).init l) := by
  classical
  let val (i : ℕ) := Lachesis.ofInt 64 (out (i-k*128))
  let M (l : Loc) := if p.draw.outside l then (machine p).init l else p.draw.image 8 val l
  have read : ∀ l, inputs p k l → M l = (machine p).init l :=
    fun _ m => ite_eq_left (h.read_only m)
  refine ⟨M,⟨fun l r => (read l (.inl r)).symm,?_⟩,read⟩
  intro i _
  have same : val (k*128+i) = Lachesis.ofInt 64 (out i) := by
    simp only [val,Nat.add_sub_cancel_left]
  rw [← same]
  apply Buffer.readImage
  · unfold val Lachesis.ofInt
    norm_num
    omega
  · exact fun l m => ite_eq_right (Buffer.apart m)

private theorem enter (h : Setup p f) (hk : k < p.warps) (im : Image p k out M)
    (v : Id p → Thread) (pre : ∀ t, Entry.warp t = k → v t = ((machine p).env t).start) :
    LaneSet (machine p) (warpOf k) (inputs p k) blank ⟨v,M⟩ M
      (Round.Enter (⟨f,k,0,0,0⟩ : Round p)) := by
  refine ⟨fun _ => blank,Owners.none _,?_⟩
  intro t ht
  obtain ⟨z,path,e⟩ := Entry.enter (t := t) (R := common p) (N := M) h.input.bounded
    (fun _ _ => .inr ⟨_,_,rfl⟩) ((show Entry.warp t = k from ht).trans_lt hk)
  have fetch : Lane (machine p) t (common p) M M (v t) z blank :=
    Spec.change path ⟨fun _ _ => (pre t ht).symm,im.same⟩
      ⟨fun _ _ => rfl,fun _ _ => rfl⟩
  exact ⟨z,Spec.inputs fetch (fun _ m => .inl m),Round.initial f k e⟩

/-- All global stores of the warp belong to its output row. On an active
row every byte is written, also when the suffix has to be zeroed. -/
structure Plan (p : Params) (k : ℕ) (out : ℕ → ℤ) (W : WriteSet) (N : Mem) : Prop where
  writes : ∀ l, W l → privateBytes p k l ∨ (k < p.warps ∧ Exit.tail p k 0 l)
  all : k < p.warps → ∀ l, Exit.tail p k 0 l → W l
  row : k < p.warps → Round.Row p k N out

theorem execute (h : Setup p f) (hb : k < 2*p.blocks)
    (tr : k < p.warps → Round.Trace (p := p) ⟨f,k,0,0,0⟩ bad out)
    (hc : bad = true → cap = 1)
    (res : ∀ t : Id p, Entry.warp t = k →
      result t = if k < p.warps ∧ bad = true ∧ lane t = 0 then 1 else 0) :
    ∃ W N, Plan p k out W N ∧
      Maximum.Run (machine p) (warpOf k) 1 (Overflow.status p) cap result
        (inputs p k) W (PtxSym.Block.initial (machine p)) N := by
  by_cases hk : k < p.warps
  · obtain ⟨M,im,read⟩ := image h k out
    have valid : Round.Valid (⟨f,k,0,0,0⟩ : Round p) := ⟨hk,Nat.zero_lt_succ 23,Nat.zero_le 24,
      Nat.zero_lt_succ 127⟩
    have tail := (tr hk).execute (result := result) h valid hb im hc
      (fun t ht => by simpa only [hk,true_and] using res t ht)
    obtain ⟨U,N,priv,kept,run⟩ := Round.fromEnter (a := (⟨f,k,0,0,0⟩ : Round p)) (n := 0)
      (W := blank) (H := fun t s => s = ((machine p).env t).start) h valid hb im
      (enter h hk im) (by simp only [blank,false_or]) tail
    refine ⟨fun l => U l ∨ Exit.tail p k 0 l,N,
      ⟨fun l a => a.imp (priv l) (fun m => ⟨hk,m⟩),fun _ _ m => .inr m,
        fun _ => (im.keep fun l no => kept l (fun w => no (priv l w))).row⟩,?_⟩
    exact (run (fun t => ((machine p).env t).start) (fun _ _ => rfl)).change
      ⟨fun _ _ => rfl,read⟩ (fun _ _ => rfl)
  · refine ⟨blank,(machine p).init,
      ⟨fun _ w => w.elim,fun e => (hk e).elim,fun e => (hk e).elim⟩,?_⟩
    refine Exit.normal h.input.bounded.plain ?_ h.apart (fun _ e => e.elim) (fun _ e => e.elim)
      (fun t ht => by simpa only [hk,false_and,ite_false] using res t ht)
    refine ⟨fun _ => blank,Owners.none _,?_⟩
    intro t ht
    obtain ⟨z,path,e⟩ := Entry.skip (t := t) (R := common p) (N := (machine p).init)
      h.input.bounded (fun _ _ => .inr ⟨_,_,rfl⟩)
      (fun a => hk ((show Entry.warp t = k from ht) ▸ (show Entry.warp t < p.warps from a)))
    exact ⟨z,Spec.inputs path (fun _ m => .inl m),e.1,e.2.1⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

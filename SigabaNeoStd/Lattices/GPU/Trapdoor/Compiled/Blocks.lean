import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Return
import SigabaNeoStd.GPU.PTX.Block.Segment

/-!
# Composing all CTAs of a compiled reduction grid
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open PtxSym.Block.Warp

variable {n : ℕ} {P : Machine (CTA n)} {C : List PInstr} {p : Ports}
    {c : Fin n} {w : Fin 8} {rs : SymRegs} {v : ℕ → ℤ}
    {R : WriteSet} {W : CTA n → WriteSet} {N : Mem}

variable {S : WriteSet} {U : Fin n → WriteSet} {F : Mem}

def touched (W : CTA n → WriteSet) (U : Fin n → WriteSet) (c : Fin n) (l : Loc) :=
  (issued W c l ∨ area c l) ∨ U c l

structure Separate (R : WriteSet) (W : CTA n → WriteSet) (U : Fin n → WriteSet) : Prop where
  inputs : Private R W
  writes : ∀ c l, U c l → ¬ R l
  exclusive : ∀ c d l, U c l → U d l → c = d
  different : ∀ c t l, U c l → ¬ W t l
  heap : ∀ (c : Fin n) (d : ℕ) l, U c l → ¬area d l

theorem Separate.free (h : Separate R W U) (i : Fin n) (l : Loc) (a : touched W U i l) : ¬R l := by
  rcases a with (⟨t,_,a⟩|a)|a
  · exact h.inputs.free _ _ a
  · exact h.inputs.inputs _ _ a
  · exact h.writes _ _ a

theorem Separate.unique (h : Separate R W U) (i j : Fin n) (l : Loc)
    (a : touched W U i l) (b : touched W U j l) : i = j := by
  rcases a with (⟨t,ht,a⟩|a)|a <;> rcases b with (⟨s,hs,b⟩|b)|b
  · obtain rfl := h.inputs.unique t s l a b
    exact (show t.1 = i from ht).symm.trans hs
  · exact (h.inputs.outputs _ _ _ b a).elim
  · exact (h.different _ _ _ b a).elim
  · exact (h.inputs.outputs _ _ _ a b).elim
  · obtain ⟨_,a⟩ := a
    obtain ⟨_,b⟩ := b
    exact Fin.ext (distinct a b).1
  · exact (h.heap _ _ _ b a).elim
  · exact (h.different _ _ _ a b).elim
  · exact (h.heap _ _ _ a b).elim
  · exact h.exclusive _ _ _ a b

def Closed (P : Machine (CTA n)) (c : Fin n) (R A : WriteSet) (F : Mem) :=
  ∃ f : Files n, Block.Spec P (blockOf c) 2 (fun l => R l ∨ A l) A (initial P) ⟨f,F⟩ ∧
    ∀ t, blockOf c t → finished P t (f t)

theorem close (dev : Device P C) (a : Scatter C p rs) (b : Gather C p rs)
    (free : Separate R W U) (init : Begin P p c rs v R W N) (snap : Snapshot c v N)
    (post : Return P p c rs v S (U c) N F)
    (same : ∀ l, S l → (R l ∨ U c l) ∧ P.init l = N l)
    (keep : ∀ l, issued W c l ∨ area c l → N l = F l) :
    Closed P c R (touched W U c) F := by
  obtain ⟨y,pre,ready⟩ := a.publish dev free.inputs init snap
  obtain ⟨z,after,halt⟩ := b.complete dev snap ready post (free.heap c c)
  have run := pre.seq after (fun l hl hn =>
    (same l (hl.resolve_left fun e => hn (.inr e))).2) (fun l hl _ => keep l hl)
  refine ⟨z,run.inputs ?_,halt⟩
  rintro l ((e|e)|e|e)
  · exact .inl e
  · exact .inr (.inl (.inl e))
  · exact .inr (.inl (.inr e))
  · exact (same _ e).1.imp id Or.inr

theorem allBlocks {outputs : ℕ} (free : Separate R W U)
    (done : ∀ c, Closed P c R (touched W U c) F)
    (writes : ∀ c l, touched W U c l → writable P outputs l)
    (frame : ∀ l, (¬∃ c, touched W U c l) → F l = P.init l) :
    Total P outputs (fun z => Ended P z ∧ z.mem = F) (initial P) := by
  classical
  unfold Closed at done
  choose f go stop using done
  let A l := ∃ c, touched W U c l
  let z : State (CTA n) := ⟨fun t => f t.1 t,F⟩
  have halt : Ended P z := fun t => stop t.1 t rfl
  have part : Partition (fun _ => True) (fun _ => True) A blockOf
      (fun c l => R l ∨ touched W U c l) (touched W U) :=
    ⟨fun t => ⟨fun _ => ⟨t.1,rfl⟩,fun _ => trivial⟩,
      fun _ _ _ a b => (Eq.symm a).trans b,fun _ _ _ => trivial,fun _ => Iff.rfl,
      fun i j l a b => free.unique i j l a
        (b.elim (fun g => g.resolve_left (free.free i l a)) id)⟩
  have run : Block.Spec P (fun _ => True) 2 (fun _ => True) A (initial P) z := by
    refine Block.Spec.parallel part ?_ (fun t _ => .inl (halt t).1)
    intro c
    refine (go c).change (.refl _) ⟨?_,fun _ _ => rfl⟩
    exact fun t ht => congrArg (fun j => f j t) (Eq.symm ht)
  exact run.terminal (fun l ⟨c,h⟩ => writes c l h) halt frame

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum

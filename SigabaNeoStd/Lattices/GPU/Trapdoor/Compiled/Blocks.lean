import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Return
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ParallelBlocks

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

def output (W : CTA n → WriteSet) (U : Fin n → WriteSet) (t : CTA n) : WriteSet :=
  touched W U t.1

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
    (same : ∀ l, S l → R l ∧ P.init l = N l)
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
  · exact .inl (same _ e).1

theorem allBlocks (free : Separate R W U) (done : ∀ c, Closed P c R (touched W U c) F) :
    Completed P (output W U) F := by
  classical
  unfold Closed at done
  choose f go stop using done
  obtain ⟨z,hz,changed,keep⟩ := joinBlocks (P := P)
    (w := touched W U) (r := fun c l => R l ∨ touched W U c l) (fun c => ⟨f c,F⟩)
    (fun i j l a b => free.unique _ _ _ a
      (b.elim (fun g => g.resolve_left (free.free i l a)) id)) go stop
  exact ⟨z,hz,fun l ⟨t,h⟩ => changed t.1 l h,fun l h => keep l (fun ⟨c,e⟩ => h ⟨(c,0),e⟩)⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum

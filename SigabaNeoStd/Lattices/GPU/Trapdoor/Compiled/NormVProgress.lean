import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVLane
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVReuse
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WarpExit

/-! # Footprints before and after each use of the shared array -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 16384
set_option maxHeartbeats 5400000

open Pass (liveAt)

variable {s : Shape} {src dst i j : ℕ} {heap : List Alloc} {t : Lanes s}
  {f g : ℕ → ℕ} {v : ℕ → ℤ} {M N : Mem}


variable {c : Fin (count s)} {z : Thread}


def covered (s : Shape) (i : ℕ) (c : Fin (count s)) (l : Loc) :=
  (issued (save s) c l ∨ area c l) ∨ ∃ j < i, partialAt s j c l

def progress (P : Machine (Lanes s)) (c : Fin (count s)) (f g : ℕ → ℕ)
    (i : ℕ) (r : Files (count s)) :=
  Block.Spec P (blockOf c) 2 (reads s c) (covered s i c)
    (initial P) ⟨r,memoryAt s P.init f g i⟩

variable {P : Machine (Lanes s)} {r u : Files (count s)}

theorem openGrid (run : Block.Spec P (blockOf c) 2 (input s)
    (fun l => issued (save s) c l ∨ area c l)
    (initial P) ⟨r,memoryAt s P.init f g 0⟩) :
    progress P c f g 0 r := by
  have eq : covered s 0 c = (fun l => issued (save s) c l ∨ area c l) := by
    funext l
    simp [covered]
  rw [progress,eq]
  exact run.inputs (fun _ x => .inr x)

theorem covered_next (i : ℕ) (c : Fin (count s)) (l : Loc) :
    covered s (i+1) c l ↔ covered s i c l ∨ issued (writes s i) c l := by
  rw [issued_eq]
  constructor
  · rintro (a|⟨j,hj,b⟩)
    · exact .inl (.inl a)
    rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl|lt
    · exact .inr b
    · exact .inl (.inr ⟨j,lt,b⟩)
  · rintro ((a|⟨j,hj,b⟩)|b)
    · exact .inl a
    · exact .inr ⟨j,by omega,b⟩
    · exact .inr ⟨i,by omega,b⟩

theorem progress.extend (run : progress P c f g i r)
    (step : Block.Spec P (blockOf c) 2 (reads s c)
      (fun l => issued (writes s i) c l ∨ area c l)
      ⟨r,memoryAt s P.init f g i⟩ ⟨u,memoryAt s P.init f g (i+1)⟩) :
    progress P c f g (i+1) u := by
  have eq : covered s (i+1) c =
      (fun l => covered s i c l ∨ issued (writes s i) c l ∨ area c l) := by
    funext l
    rw [covered_next]
    apply propext
    constructor
    · exact fun h => h.imp id Or.inl
    · rintro (a|b|e)
      · exact .inl a
      · exact .inr b
      · exact .inl (.inl (.inr e))
  rw [progress,eq]
  unfold progress at run
  refine (run.seq step ?_ ?_).inputs (fun _ e => e.elim id id)
  · intro l a outside
    exact fixed (a.resolve_left (fun x => outside (.inl (.inr x))))
  · rintro l ((⟨t,_,b⟩|a)|⟨j,hj,b⟩) outside
    · obtain ⟨_,_,_,rfl⟩ := savedAt b
      rfl
    · exact (outside (.inr a)).elim
    · obtain ⟨_,_,rfl⟩ := b
      rfl

theorem progress.done (run : progress P c f g i r) (last : passes s = i+1)
    (step : Block.Spec P (blockOf c) 2 (reads s c) (issued (writes s i) c)
      ⟨r,memoryAt s P.init f g i⟩ ⟨u,memoryAt s P.init f g i⟩)
    (halt : ∀ t, blockOf c t → finished P t (u t)) :
    Closed P c (input s) (touched (save s) (outputs s) c) (after s P.init f g) := by
  have eq : touched (save s) (outputs s) c =
      (fun l => covered s i c l ∨ issued (writes s i) c l) := by
    funext l
    change covered s (passes s) c l = _
    rw [last]
    exact propext (covered_next i c l)
  rw [after,last,Nat.add_sub_cancel]
  unfold progress at run
  have next := run.seq step (fun l a outside =>
    fixed (a.resolve_left (fun x => outside (.inl (.inr x))))) (fun _ _ _ => rfl)
  refine ⟨u,?_,halt⟩
  rw [← eq] at next
  refine next.inputs (fun l e => ?_)
  rcases e with (a|a)|(a|a)
  · exact .inr (.inl (.inr a))
  · exact .inl a
  · exact .inr (.inl (.inr a))
  · exact .inl a

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

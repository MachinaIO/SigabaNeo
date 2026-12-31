import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttTile
import SigabaNeoStd.GPU.PTX.Block.Barrier

/-!
# All 256 threads of a transform pass

Data bytes have one writer. Every thread may read the same twiddle.
At a warp barrier the enclosing block still executes eight independent
warps with arbitrary interleavings.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 620000

open Transform

variable {n s : ℕ} {c : Fin n} {P : Machine (Block.Threads n)}
  {x y : State (Block.Threads n)} {w : Fin 8} {l : Loc}

def region (c : ℕ) (w : Fin 8) (l : Loc) :=
  ∃ i < 1024, i / 128 = w.val ∧ slot c i l

def footprint (c : ℕ) (v : WriteSet) (l : Loc) := tables c l ∨ v l

def Step (P : Machine (Block.Threads n)) (c : Fin n) (s : ℕ)
    (x y : State (Block.Threads n)) :=
  ∀ t, blockOf c t → Lane P t (reads c s t.2.val) x.mem y.mem
    (x.thread t) (y.thread t) (written (cells c s t.2.val))

theorem cover (hs : Ownership.Pass s) :
    bank c l ↔ ∃ t : Block.Threads n, blockOf c t ∧ written (cells c s t.2.val) l := by
  constructor
  · rintro ⟨i,hi,h⟩
    refine ⟨(c,⟨Ownership.group s i,Ownership.group_lt hs hi⟩),rfl, written_iff.mpr
      ⟨Ownership.lane s i,Ownership.lane_lt _ _,?_⟩⟩
    exact (Ownership.position_group_lane hs i).symm ▸ h
  · rintro ⟨t,_,v⟩
    exact in_bank hs t.2.isLt v

theorem local_cover (hs : Ownership.Local s) :
    region c w l ↔ ∃ t : Block.Threads n, warpOf c w t ∧ written (cells c s t.2.val) l := by
  constructor
  · rintro ⟨i,hi,hg,h⟩
    refine ⟨(c,⟨Ownership.group s i,Ownership.group_lt hs.pass hi⟩),
      ⟨rfl,(Ownership.group_warp hs).trans hg⟩,written_iff.mpr
      ⟨Ownership.lane s i,Ownership.lane_lt _ _,?_⟩⟩
    exact (Ownership.position_group_lane hs.pass i).symm ▸ h
  · rintro ⟨t,ht,h⟩
    obtain ⟨k,hk,h⟩ := written_iff.mp h
    exact ⟨_,Ownership.position_lt hs.pass t.2.isLt hk,(Ownership.position_chunk hs hk).trans ht.2,h⟩

theorem free {t u : Block.Threads n} (hs : Ownership.Pass s) (ht : blockOf c t)
    (hu : blockOf c u) (v : written (cells c s t.2.val) l)
    (h : reads c s u.2.val l ∨ written (cells c s u.2.val) l) : t = u := by
  have z := in_bank hs t.2.isLt v
  have m := h.elim (fun r => r.resolve_left z.excludes) id
  exact Prod.ext (ht.trans (Eq.symm hu)) (Fin.ext (owned hs v m).2)

theorem Step.cta (run : Step P c s x y) (d : Geometry P)
    (hs : Ownership.Pass s) (r : Ready P c y .cta) :
    Block.Spec P (blockOf c) 2 (footprint c (bank c)) (bank c) x (advance y) := by
  apply Block.Spec.blockSync _ d r
  refine blockLanes d (fun t => reads c s t.2.val) (fun t => written (cells c s t.2.val))
    (fun t _ l h => h.imp id (in_bank hs t.2.isLt)) (fun _ => cover hs)
    (fun _ _ ht hu _ => free hs ht hu) run ?_
  exact fun t h => .inr ⟨.cta,by decide,(r t h).2⟩

theorem Step.warp (run : Step P c s x y) (d : Geometry P)
    (hs : Ownership.Local s) {scope : Block.Scope} (r : Ready P c y scope)
    (whole : scope ≠ .exchange .octet) (w : Fin 8) :
    Block.Spec P (warpOf c w) 1 (footprint c (region c w)) (region c w) x y := by
  refine warpLanes d (fun t => reads c s t.2.val) (fun t => written (cells c s t.2.val))
    (fun t ht _ h => h.imp id fun v => (local_cover hs).mpr ⟨t,ht,v⟩) (fun _ => local_cover hs)
    (fun _ _ ht hu _ => free hs.pass ht.1 hu.1) (fun _ ht => run _ ht.1) ?_
  exact fun t h => .inr ⟨scope,whole,(r t h.1).2⟩

theorem Step.localSync (run : Step P c s x y) (d : Geometry P)
    (hs : Ownership.Local s) (r : Ready P c y .warp) (w : Fin 8) :
    Block.Spec P (warpOf c w) 1 (footprint c (region c w)) (region c w) x (advance y) :=
  (run.warp d hs r (by decide) w).warpSync d fun t ht => r t ht.1

theorem region.bank_mem (h : region c w l) : bank c l := by
  obtain ⟨i,hi,_,h⟩ := h
  exact ⟨i,hi,h⟩

theorem reunite (d : Geometry P) (r : Ready P c y .cta)
    (steps : ∀ w, Block.Spec P (warpOf c w) 1 (footprint c (region c w)) (region c w) x y) :
    Block.Spec P (blockOf c) 2 (footprint c (bank c)) (bank c) x (advance y) := by
  apply Block.Spec.blockSync _ d r
  refine blockWarps d (fun w => footprint c (region c w)) (region c)
    (fun _ _ h => h.imp id region.bank_mem) ?_ ?_ steps (fun t h => .inr ⟨.cta,by decide,(r t h).2⟩)
  · intro l
    constructor
    · rintro ⟨i,hi,h⟩
      exact ⟨⟨i/128,by omega⟩,i,hi,rfl,h⟩
    · rintro ⟨w,h⟩
      exact h.bank_mem
  · intro i j l a b
    have e := b.elim (fun h => h.resolve_left a.bank_mem.excludes) id
    obtain ⟨_,_,hi,si⟩ := a
    obtain ⟨_,_,hj,sj⟩ := e
    exact Fin.ext (hi.symm.trans ((congrArg (·/128) (slot_unique si sj).2).trans hj))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

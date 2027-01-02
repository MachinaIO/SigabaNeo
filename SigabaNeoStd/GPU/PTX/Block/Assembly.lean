import SigabaNeoStd.GPU.PTX.Block.LaneSet
import SigabaNeoStd.GPU.PTX.Block.MaximumMemory

/-! # Assembling a grid with private scratch and one atomic maximum

Groups agree on an image for ordinary outputs. Each may additionally write
a subset of its local memory, whose final value is private to that group.
The initial state of a group only needs to agree on the locations it reads. -/

namespace PtxSym.Block.Maximum
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1600000

variable {I T : Type} [Fintype I] {P : Machine T} {w : Word}
  {n seed cap : ℕ} {result : T → ℕ} {Y : Mem}

theorem assemble (members : I → T → Prop) (read write scratch : I → Loc → Prop)
    (cover : ∀ t, ∃! i, members i t)
    (sep : ∀ i l, w.owns l → ¬(read i l ∨ write i l ∨ scratch i l))
    (unique : ∀ i j l, write i l ∨ scratch i l →
      read j l ∨ write j l ∨ scratch j l → i = j)
    (allowed : ∀ i l, write i l ∨ scratch i l → writable P n l)
    (status : ∀ l, w.owns l → writable P n l)
    (start : w.Has P.init seed) (bound : seed ≤ cap) (exactMax : ∃ t, max seed (result t) = cap)
    (final : w.Has Y cap)
    (frame : ∀ l, (∀ i, ¬write i l) → ¬w.owns l → Y l = P.init l)
    (go : ∀ i, ∃ U : Loc → Prop, (∀ l, U l → scratch i l) ∧ ∃ N : Mem,
      (∀ l, ¬U l → Y l = N l) ∧
      Run P (members i) 1 w cap result (read i) (fun l => write i l ∨ U l) (initial P) N) :
    ∃ M, (∀ l, (∀ i, ¬scratch i l) → M l = Y l) ∧
      Total P n (fun z => Ended P z ∧ z.mem = M) (initial P) := by
  choose U sub N same r using go
  let W i l := write i l ∨ U i l
  have includeW (i : I) (l : Loc) (h : W i l) := h.imp id (sub i l)
  have apart (i j : I) (l : Loc) (h : W i l) (other : read j l ∨ W j l) : i = j :=
    unique i j l (includeW i l h) (other.imp id (includeW j l))
  have d : Owners (fun _ => True) (fun l => ∃ i, W i l) W :=
    ⟨by simp,fun i j _ _ l h a => apart i j l h (.inr a)⟩
  obtain ⟨M,miss,hit⟩ := d.combine Y N
  have keep (l : Loc) (outside : ∀ i, ¬scratch i l) : M l = Y l := by
    by_cases written : ∃ i, W i l
    · obtain ⟨i,h⟩ := written
      exact ((same i l (mt (sub i l) (outside i))).trans (hit i trivial l h)).symm
    · exact (miss l written).symm
  have partition : Partition (fun _ => True) (fun l => ∃ i, read i l)
      (fun l => ∃ i, W i l) members read W :=
    ⟨fun t => ⟨fun _ => (cover t).exists,fun _ => trivial⟩,
      fun _ _ t => (cover t).unique,fun i _ h => ⟨i,h⟩,fun _ => Iff.rfl,apart⟩
  have run := Run.parallel (w:=w.target) (P:=P) (cap:=cap) (result:=result) partition
    (by
      rintro l a (⟨i,h⟩|⟨i,h⟩)
      · exact sep i l a (.inl h)
      · exact sep i l a (.inr (includeW i l h)))
    (fun i => (r i).change (N:=M) (Agreement.refl _) (hit i trivial))
  refine ⟨M,keep,(run.promote (show 1 ≤ 2 by decide)).terminal start bound exactMax ?_ ?_ ?_⟩
  · rintro l (⟨i,h⟩|h)
    · exact allowed i l (includeW i l h)
    · exact status l h
  · refine ⟨final.1,fun j l h => ?_⟩
    have own : w.owns l := List.mem_of_getElem? h
    rw [keep l (fun i m => sep i l own (.inr (.inr m)))]
    exact final.2 j l h
  · intro l h a
    exact (miss l h).symm.trans (frame l (fun i m => h ⟨i,.inl m⟩) a)

end PtxSym.Block.Maximum

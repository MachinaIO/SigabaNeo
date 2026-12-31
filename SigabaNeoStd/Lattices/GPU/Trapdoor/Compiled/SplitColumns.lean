import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SplitMemory

/-!
# The three global writes are disjoint across blocks
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open NormV (Group Id)
open PtxSym.Block.Warp

/-- The address computation for the first pair also reads the work pointer. -/
def sources {w : ℕ} (c : Group w) (l : Loc) := area c l ∨ argsOnly l

def destinations (base w : ℕ) (work : Buffer) (j : ℕ) (t : Id w) :=
  leader (column base w work j t.1) t

variable {base w i j k : ℕ} {draw work : Buffer} {heap : List Alloc} {d : Data}
    {c : Group w} {l : Loc}

theorem columnFree (h : column base w work j c l) {a : Group w} : ¬sources a l := by
  rintro (r | r)
  · exact duo_shared h r
  · obtain ⟨i,rfl,_⟩ := duo_heap h
    exact r

theorem independent (base w : ℕ) (work : Buffer) (j : ℕ) (c : Group w) :
    Pass.Independent (sources c) (destinations base w work j) where
  free _ _ e := columnFree (only_leader e).2
  unique t u l a b := by
    obtain ⟨ha,xa⟩ := only_leader a
    obtain ⟨hb,xb⟩ := only_leader b
    exact Prod.ext (Fin.ext (Nat.add_left_cancel (Nat.add_left_cancel (duo_unique xa xb))))
      (Fin.ext (ha.trans hb.symm))

theorem leaderOnly (base w : ℕ) (work : Buffer) (j : ℕ) (c : Group w) :
    issued (destinations base w work j) c = column base w work j c := by
  funext l
  apply propext
  constructor
  · rintro ⟨t,ht,k⟩
    change t.1 = c at ht
    subst c
    exact (only_leader k).2
  · intro e
    refine ⟨(c,0),rfl,?_⟩
    simpa [destinations,leader] using e

theorem fixed (e : column base w work j c l) :
    memory base w draw work heap d i l = memory base w draw work heap d k l := by
  obtain ⟨a,rfl,_⟩ := duo_heap e
  rfl

theorem keepsDraw (h : issued (NormV.save w draw) c l) :
    memory base w draw work heap d i l = memory base w draw work heap d k l := by
  obtain ⟨_,_,e⟩ := h
  obtain ⟨a,rfl,_⟩ := duo_heap e
  rfl

theorem columnSet (base w : ℕ) (work : Buffer) (c : Group w) (l : Loc) :
    columns base w work c l ↔
      column base w work 0 c l ∨ column base w work 1 c l ∨ column base w work 2 c l := by
  constructor
  · rintro ⟨j,h,e⟩
    interval_cases j <;> tauto
  · rintro (e|e|e)
    · exact ⟨0,by decide,e⟩
    · exact ⟨1,by decide,e⟩
    · exact ⟨2,by decide,e⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split

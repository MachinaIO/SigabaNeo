import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVSquare
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.LeaderStores

/-!
# Global results of norm_v_kernel after the shared reduction
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 485000

def memory (draw work : Buffer) (heap : List Alloc) (f : Data) : Mem :=
  install f.terms fun l => match l with
    | .heap k _ => if k = draw.slot then draw.image 8 (halves 85760 f.image) l
      else work.image 8 (sums f.terms) l
    | _ => (machine draw work heap).init l

def writes (draw work : Buffer) : Id → WriteSet := output (save draw) (dest work)

variable {draw work : Buffer} {heap : List Alloc} {f : Data}

theorem layout (draw work : Buffer) (heap : List Alloc) :
    Device (n := 124*1*1) (machine draw work heap) norm_v_kernel.body :=
  device (d := norm_v_kernel) (x := 124) (y := 1) (args := [draw.addr,work.addr]) (heap := heap) rfl

theorem saved (draw work : Buffer) (heap : List Alloc) (f : Data) :
    backed draw (memory draw work heap f) (halves 85760 f.image) := by
  intro b
  simp only [memory,install,ite_true]

theorem partials (h : Input draw work heap f) :
    backed work (memory draw work heap f) (sums f.terms) := by
  intro b
  simp only [memory,install,ite_eq_right h.apart.symm]

theorem preserved (draw work : Buffer) (heap : List Alloc) (f : Data) (l : Loc) (a : argsOnly l) :
    reads draw work l ∧ (machine draw work heap).init l = memory draw work heap f l := by
  refine ⟨args_read _ _ _ a,?_⟩
  cases l with
  | byte _ idx _ =>
    cases idx
    · rfl
    · exact False.elim a
  | _ => exact False.elim a

theorem offset (work : Buffer) (c : Group) :
    u work.addr + wide (u (c.val%124)) 16 = addPtr work.addr (16*c.val) := by
  have hc : c.val < 124 := c.isLt
  rw [Nat.mod_eq_of_lt hc]
  exact congrArg (u work.addr + ·) (stride (by omega : c.val < 2^32) (by decide : 16 < 2^32))

theorem endBlock (h : Input draw work heap f) (c : Group) :
    Return (n := 124*1*1) (machine draw work heap) ports c (keep c) (f.terms c)
      argsOnly (dest work c) (memory draw work heap f) (memory draw work heap f) := by
  let P := machine draw work heap
  let m := memory draw work heap f
  have dev := layout draw work heap
  refine whenLeader dev 238 228 (fun _ _ =>
    ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩⟩) rfl rfl ?_
  intro t ht _ a ha
  change Id at t
  have hc : c.val < 124 := c.isLt
  have out := stores h.target h.admit rfl (partials h) (by omega) t _ (offset work c)
  have arg := (paramWork h t).transport (S := argsOnly) (N := m) (fun _ => id)
    (fun l e => (preserved draw work heap f l e).2)
  obtain ⟨z,run,hz⟩ := Block.block (P := P) (t := t) (R := argsOnly) (M := m) (N := m)
    ha (dev.code t) (dev.window t) 7 [u work.addr]
    [work.field 8 (2*(349184+c.val)),work.field 8 (2*(349184+c.val)+1)] [] rfl
    (by
      rw [twoWrites]
      exact fun l b e => source_free c l b (args_read draw work _ e).1)
    ⟨arg,out.first,out.second,trivial⟩
  rw [twoWrites] at run
  exact ⟨z,run,hz⟩

theorem execute (h : Input draw work heap f) :
    Completed (machine draw work heap) (writes draw work) (memory draw work heap f) := by
  apply allBlocks (P := machine draw work heap) (separate h.apart)
  intro c
  exact close (layout draw work heap) (scatter _) (gather _) (separate h.apart)
    (beginBlock h c (saved _ _ _ _)) (installed _ _ _) (endBlock h c)
    (preserved _ _ _ _) (fun _ _ => rfl)

theorem values {z : State Id}
    (out : Output (machine draw work heap) (writes draw work) (memory draw work heap f) z)
    {i : ℕ} (hi : i < 31744) : available draw z.mem (85760+i) (f.image i) := by
  obtain ⟨t,eq⟩ := covers (x := 124) hi
  have hl := halves_low 85760 f.image i
  have hh := halves_high 85760 f.image i
  unfold available
  rw [← hl,← hh]
  have wr (l) (a : duo draw (85760+i) l) : writes draw work t l :=
    .inl (.inl ⟨t,rfl,by unfold save;rw [eq];exact a⟩)
  exact ⟨out.readFrom (saved _ _ _ _) (hl.symm ▸ lo_lt _) ⟨t,fun l e => wr l (.inl e)⟩,
    out.readFrom (saved _ _ _ _) (hh.symm ▸ hi_lt _) ⟨t,fun l e => wr l (.inr e)⟩⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

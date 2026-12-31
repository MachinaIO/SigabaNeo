import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVSquare
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.LeaderStores

/-!
# Global results of norm_v_kernel after the shared reduction
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1200000

open WorkLayout

def memory (base w : ℕ) (draw work : Buffer) (heap : List Alloc) (f : Data) : Mem :=
  install (f.terms w) fun l => match l with
    | .heap k _ => if k = draw.slot then draw.image 8 (halves (imageIndex w) f.image) l
      else work.image 8 (sums (pitch base w) (f.terms w)) l
    | _ => (machine base w draw work heap).init l

def writes (base w : ℕ) (draw work : Buffer) : Id w → WriteSet := output (save w draw) (dest (pitch base w) work)

variable {base w : ℕ} {draw work : Buffer} {heap : List Alloc} {f : Data}

theorem layout (base w : ℕ) (draw work : Buffer) (heap : List Alloc) :
    Device (n := (4*w)*1*1) (machine base w draw work heap) (kernel base w).body :=
  device (d := (kernel base w)) (x := (4*w)) (y := 1) (args := [draw.addr,work.addr]) (heap := heap) rfl

theorem saved (base w : ℕ) (draw work : Buffer) (heap : List Alloc) (f : Data) :
    backed draw (memory base w draw work heap f) (halves (imageIndex w) f.image) := by
  intro b
  simp only [memory,install,ite_true]

theorem partials (h : Input base w draw work heap f) :
    backed work (memory base w draw work heap f) (sums (pitch base w) (f.terms w)) := by
  intro b
  simp only [memory,install,ite_eq_right h.apart.symm]

theorem preserved (base w : ℕ) (draw work : Buffer) (heap : List Alloc) (f : Data) (l : Loc) (a : argsOnly l) :
    reads base w draw work l ∧ (machine base w draw work heap).init l = memory base w draw work heap f l := by
  refine ⟨args_read base w _ _ _ a,?_⟩
  cases l with
  | byte _ idx _ =>
    cases idx
    · rfl
    · exact False.elim a
  | _ => exact False.elim a

theorem offset (limit : w ≤ 60) (work : Buffer) (c : Group w) :
    u work.addr + wide (u (c.val%(4*w))) 16 = addPtr work.addr (16*c.val) := by
  have hc : c.val < 4*w := by have := c.isLt; omega
  rw [Nat.mod_eq_of_lt hc]
  exact congrArg (u work.addr + ·) (stride (by omega : c.val < 2^32) (by decide : 16 < 2^32))

theorem endBlock (h : Input base w draw work heap f) (c : Group w) :
    Return (n := (4*w)*1*1) (machine base w draw work heap) ports c (keep c) ((f.terms w) c)
      argsOnly (dest (pitch base w) work c) (memory base w draw work heap f) (memory base w draw work heap f) := by
  let P := machine base w draw work heap
  let m := memory base w draw work heap f
  have dev := layout base w draw work heap
  refine whenLeader dev 238 228 (fun _ _ =>
    ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,trivial⟩⟩) rfl rfl ?_
  intro t ht _ a ha
  change Id w at t
  have hc : c.val < 4*w := by have := c.isLt; omega
  have out := stores h.target h.admit rfl (partials h) (by omega) t _ (offset h.width work c)
  have arg := (paramWork h t).transport (S := argsOnly) (N := m) (fun _ => id)
    (fun l e => (preserved base w draw work heap f l e).2)
  obtain ⟨z,run,hz⟩ := Block.block (P := P) (t := t) (R := argsOnly) (M := m) (N := m)
    ha (dev.code t) (dev.window t) 7 [u work.addr]
    [work.field 8 (2*(pitch base w+c.val)),work.field 8 (2*(pitch base w+c.val)+1)] [] rfl
    (by
      rw [twoWrites]
      exact fun l b e => source_free c l b (args_read base w draw work _ e).1)
    ⟨arg,out.first,out.second,trivial⟩
  rw [twoWrites] at run
  exact ⟨z,run,hz⟩

theorem execute (h : Input base w draw work heap f) :
    Completed (machine base w draw work heap) (writes base w draw work) (memory base w draw work heap f) := by
  apply allBlocks (P := machine base w draw work heap) (separate h.apart)
  intro c
  exact close (layout base w draw work heap) (scatter base w _) (gather base w _) (separate h.apart)
    (beginBlock h c (saved base w _ _ _ _)) (installed _ _ _) (endBlock h c)
    (preserved base w _ _ _ _) (fun _ _ => rfl)

theorem values {z : State (Id w)}
    (out : Output (machine base w draw work heap) (writes base w draw work) (memory base w draw work heap f) z)
    {i : ℕ} (hi : i < w*1024) : available draw z.mem (imageIndex w+i) (f.image i) := by
  obtain ⟨t,eq⟩ := covers (x := (4*w)) (by omega : i < (4*w)*256)
  have hl := halves_low (imageIndex w) f.image i
  have hh := halves_high (imageIndex w) f.image i
  unfold available
  rw [← hl,← hh]
  have wr (l) (a : duo draw (imageIndex w+i) l) : writes base w draw work t l :=
    .inl (.inl ⟨t,rfl,by unfold save;rw [eq];exact a⟩)
  exact ⟨out.readFrom (saved base w _ _ _ _) (hl.symm ▸ lo_lt _) ⟨t,fun l e => wr l (.inl e)⟩,
    out.readFrom (saved base w _ _ _ _) (hh.symm ▸ hi_lt _) ⟨t,fun l e => wr l (.inr e)⟩⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DotProduct
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.LeaderStores

/-!
# Per-plane block sums produced by dot_kernel
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Dot
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open WorkLayout

def memory (base w : ℕ) (work : Buffer) (f : Data) := install (f.terms w) (work.image 8 (sums (pitch base w) (f.terms w)))

def writes (base w : ℕ) (work : Buffer) : Id w → WriteSet := output (fun _ => blank) (dest (pitch base w) work)

variable {base w : ℕ} {draw work : Buffer} {heap : List Alloc} {f : Data}

theorem layout (base w : ℕ) (draw work : Buffer) (heap : List Alloc) :
    Device (n := (4*w)*11*1) (machine base w draw work heap) (kernel base w).body :=
  device (d := (kernel base w)) (x := (4*w)) (y := 11) (args := [draw.addr,work.addr]) (heap := heap) rfl

theorem offset (hw : w ≤ 60) (work : Buffer) (c : Group w) :
    u work.addr + wide (u (c.val/(4*w))) (u (64*w)) + wide (u (c.val%(4*w))) 16 =
      addPtr work.addr (16*c.val) := by
  have hc : c.val < 44*w := by have := c.isLt; omega
  have h₁ := Nat.div_le_self c.val (4*w)
  have h₂ := Nat.mod_le c.val (4*w)
  rw [show (16 : UInt64) = u 16 from rfl,stride (by omega) (by omega),stride (by omega) (by decide),
    UInt64.add_assoc,← UInt64.ofNat_add]
  have e : 64*w*(c.val/(4*w))+16*(c.val%(4*w)) = 16*c.val := by
    rw [show 64*w = 16*(4*w) by omega,Nat.mul_assoc 16,← Nat.mul_add,Nat.div_add_mod]
  rw [e]
  rfl

theorem endBlock (h : Input base w draw work heap f) (c : Group w) :
    Return (n := (4*w)*11*1) (machine base w draw work heap) ports c (keep work c) ((f.terms w) c)
      blank (dest (pitch base w) work c) (memory base w work f) (memory base w work f) := by
  let P := machine base w draw work heap
  let m := memory base w work f
  have dev := layout base w draw work heap
  refine whenLeader dev 237 223 (fun _ _ =>
    ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩) rfl rfl ?_
  intro t ht _ a ha
  change Id w at t
  have hc : c.val < 44*w := by have := c.isLt; omega
  have ready : backed work m (sums (pitch base w) (f.terms w)) := fun _ => rfl
  have out := stores h.target h.admit rfl ready (by omega) t _ (offset h.width work c)
  obtain ⟨z,run,hz⟩ := Block.block (P := P) (t := t) (R := blank) (M := m) (N := m)
    ha (dev.code t) (dev.window t) 6 []
    [work.field 8 (2*(pitch base w+c.val)),work.field 8 (2*(pitch base w+c.val)+1)] [] rfl
    (fun _ _ a => a.elim) (by
      refine Immediate.step (k := 64*w) (x := u (c.val/(4*w)))
        (v := wide (u (c.val/(4*w))) (u (64*w))) (by have := h.width; omega) rfl rfl ?_
      exact ⟨out.first,out.second,trivial⟩)
  rw [twoWrites] at run
  exact ⟨z,run,hz⟩

theorem separate (base w : ℕ) (work : Buffer) :
    Separate (n := (4*w)*11*1) (source (pitch base w) work) (fun _ => blank) (dest (pitch base w) work) :=
  ⟨⟨fun _ _ e => e.elim,fun _ _ _ e => e.elim,no_source,fun _ _ _ _ e => e.elim⟩,
   source_free,assigned_unique (pitch base w) work,fun _ _ _ _ e => e.elim,fun _ _ _ e => duo_shared e⟩

theorem execute (h : Input base w draw work heap f) :
    Completed (machine base w draw work heap) (writes base w work) (memory base w work f) := by
  apply allBlocks (P := machine base w draw work heap) (separate base w work)
  intro c
  exact close (layout base w draw work heap) (scatter base w _ _ _) (gather base w _ _ _) (separate base w work)
    (beginBlock h c (memory base w work f)) (installed _ _ _) (endBlock h c)
    (fun _ e => e.elim) (fun _ _ => rfl)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Dot

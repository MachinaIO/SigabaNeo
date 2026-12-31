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


def memory (work : Buffer) (f : Data) := install f.terms (work.image 8 (sums f.terms))

def writes (work : Buffer) : Id → WriteSet := output (fun _ => blank) (dest work)

variable {draw work : Buffer} {heap : List Alloc} {f : Data}

theorem layout (draw work : Buffer) (heap : List Alloc) :
    Device (n := 124*11*1) (machine draw work heap) dot_kernel.body :=
  device (d := dot_kernel) (x := 124) (y := 11) (args := [draw.addr,work.addr]) (heap := heap) rfl

theorem offset (work : Buffer) (c : Group) :
    u work.addr + wide (u (c.val/124)) 1984 + wide (u (c.val%124)) 16 =
      addPtr work.addr (16*c.val) := by
  have hc : c.val < 1364 := c.isLt
  change u work.addr + wide (u (c.val/124)) (u 1984) + wide (u (c.val%124)) (u 16) = _
  rw [stride (by omega) (by decide),stride (by omega) (by decide),UInt64.add_assoc,
    ← UInt64.ofNat_add,show 1984*(c.val/124)+16*(c.val%124) = 16*c.val by omega]
  rfl

theorem endBlock (h : Input draw work heap f) (c : Group) :
    Return (n := 124*11*1) (machine draw work heap) ports c (keep work c) (f.terms c)
      blank (dest work c) (memory work f) (memory work f) := by
  let P := machine draw work heap
  let m := memory work f
  have dev := layout draw work heap
  refine whenLeader dev 237 223 (fun _ _ =>
    ⟨rfl,fun _ _ _ _ => ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩⟩) rfl rfl ?_
  intro t ht _ a ha
  change Id at t
  have hc : c.val < 1364 := c.isLt
  have ready : backed work m (sums f.terms) := fun _ => rfl
  have out := stores h.target h.admit rfl ready (by omega) t _ (offset work c)
  obtain ⟨z,run,hz⟩ := Block.block (P := P) (t := t) (R := blank) (M := m) (N := m)
    ha (dev.code t) (dev.window t) 6 []
    [work.field 8 (2*(349184+c.val)),work.field 8 (2*(349184+c.val)+1)] [] rfl
    (fun _ _ a => a.elim) ⟨out.first,out.second,trivial⟩
  rw [twoWrites] at run
  exact ⟨z,run,hz⟩

theorem separate (work : Buffer) :
    Separate (n := 124*11*1) (source work) (fun _ => blank) (dest work) :=
  ⟨⟨fun _ _ e => e.elim,fun _ _ _ e => e.elim,no_source,fun _ _ _ _ e => e.elim⟩,
   source_free,assigned_unique work,fun _ _ _ _ e => e.elim,fun _ _ _ e => duo_shared e⟩

theorem execute (h : Input draw work heap f) :
    Completed (machine draw work heap) (writes work) (memory work f) := by
  apply allBlocks (P := machine draw work heap) (separate work)
  intro c
  exact close (layout draw work heap) (scatter _ _ _) (gather _ _ _) (separate work)
    (beginBlock h c (memory work f)) (installed _ _ _) (endBlock h c)
    (fun _ e => e.elim) (fun _ _ => rfl)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Dot

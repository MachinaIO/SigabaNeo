import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormLoop
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.BlockMaximum
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.PairStores

/-!
# The leader's atomicMax and the compiled bound check
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 420000

open Recovery

open Maximum

def total (f : Data) (c : Group) := ∑ i ∈ Finset.range 256, accum f c.val i 124
def limit (f : Data) := Finset.univ.sup (total f)
def request (f : Data) (t : Id) := if t.2.val = 0 then total f t.1 else 0

variable {key : Buffer} {heap : List Alloc} {f : Data}

theorem total_eq (f : Data) (c : Group) : Reduction.block (terms f c.val) = (total f c : ℤ) := by
  rw [Reduction.block_eq (B := 2^38) (by norm_num) (by norm_num),total,Nat.cast_sum]
  · rfl
  · intro i _
    have hb := acc_le f c.val i 124
    unfold terms
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    omega

theorem upper (f : Data) (t : Id) : request f t ≤ limit f := by
  unfold request limit
  split
  · exact Finset.le_sup (f := total f) (Finset.mem_univ _)
  · exact Nat.zero_le _

theorem attained (f : Data) : ∃ t, request f t = limit f := by
  obtain ⟨c,_,h⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (total f)
  exact ⟨(c,0),h.symm⟩

theorem layout (key : Buffer) (heap : List Alloc) :
    Device (n := 31*1*1) (machine key heap) norm_kernel.body :=
  device (d := norm_kernel) (x := 31) (y := 1) (args := [key.addr]) (heap := heap) rfl

theorem atomic (h : Input key heap f) (t : Id) (v : ℕ) (hv : v < 17683185666)
    {s : Thread} (hs : Abs s 206 [(152,u v),(4,u key.addr)]) :
    let P := machine key heap
    let m := memory key f
    Maximum.Path P t (bound key) blank m m (halt P t) s blank v := by
  intro P m
  have dev := layout key heap
  have hc := dev.code t
  have hw := dev.window t
  have small : v < 2^64 := by omega
  let ptr := addPtr key.addr 43159616
  have addr : (P.env t).bytes (.sp .global) 8 8 ptr.toNat = some (bound key).locs :=
    Buffer.atomicAddress (Buffer.address (i := 5394952) (w := 8) h.target h.admit rfl
      (.inr rfl) (by decide) t)
  obtain ⟨b,go,hb⟩ := straight (P := P) (t := t) (R := blank) (M := m) (N := m)
    hs hc hw 1 [] [(223,ptr),(152,u v)] rfl ⟨rfl,rfl,trivial⟩
  refine Maximum.Path.before go ?_
  suffices step : Maximum.Path P t (bound key) blank m m (halt P t) b blank (max v 0) by
    simpa only [Nat.max_zero] using step
  refine Maximum.Path.update (a := v) (v := 0) (dest := 224)
    (ptr := .disp 223 64 0) (src := .reg 152) (i := ptr.toNat) hb.1 ?_ ?_ ?_ small addr ?_
  · rw [hc,hb.2.1];rfl
  · exact src_ok hb hw (x := ptr) (by simp [PtxSym.Block.src,symSrc,look,off])
  · have reg := src_ok hb hw (a := .reg 152) (x := u v) rfl
    rwa [toNat_ofNat_lt small] at reg
  · intro old
    have after := hb.set 224 (u old.val)
    rw [toNat_ofNat_lt (show old.val < 2^64 from old.isLt)] at after
    have test : (if (u v).toNat < 17683185666 then (1:UInt64) else 0) = 1 := by
      rw [toNat_ofNat_lt small,ite_eq_left hv]
    obtain ⟨a,computeFlag,ha⟩ := straight (P := P) (t := t) (R := blank) (M := m) (N := m)
      after hc hw 1 [] [(225,1)] rfl ⟨congrArg some test,trivial⟩
    obtain ⟨z,jump,hz⟩ := taken (P := P) (t := t) (R := blank) (M := m) (N := m)
      (dest := 212) (p := 225) (v := 1) ha hc rfl rfl (by decide)
    obtain ⟨_,path,done⟩ := stop (computeFlag.before jump) hz hc rfl
    exact .plain path done

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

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
set_option maxHeartbeats 1400000

open Recovery KeyLayout

variable {w : ℕ}

open Maximum

def total (f : Data) (c : Group w) := ∑ i ∈ Finset.range 256, accum w f c.val i (4*w)
def limit (w : ℕ) (f : Data) := Finset.univ.sup (total (w := w) f)
def request (f : Data) (t : Id w) := if t.2.val = 0 then total (w := w) f t.1 else 0

variable {key : Buffer} {heap : List Alloc} {f : Data}

theorem total_eq (small : w ≤ 60) (f : Data) (c : Group w) : Reduction.block (terms w f c.val) = (total (w := w) f c : ℤ) := by
  rw [Reduction.block_eq (B := 2^38) (by norm_num) (by norm_num),total,Nat.cast_sum]
  · rfl
  · intro i _
    have hb := acc_le (w := w) f c.val i (4*w)
    unfold terms
    rw [abs_of_nonneg (Int.natCast_nonneg _)]
    omega

theorem upper (f : Data) (t : Id w) : request (w := w) f t ≤ limit w f := by
  unfold request limit
  split
  · exact Finset.le_sup (f := total (w := w) f) (Finset.mem_univ _)
  · exact Nat.zero_le _

theorem attained (pos : 0 < w) (f : Data) : ∃ t, request (w := w) f t = limit w f := by
  let : Nonempty (Group w) := ⟨⟨0,by omega⟩⟩
  obtain ⟨c,_,h⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty (total (w := w) f)
  exact ⟨(c,0),h.symm⟩

theorem layout (key : Buffer) (heap : List Alloc) :
    Device (n := w*1*1) (machine w key heap) (kernel w).body :=
  device (d := (kernel w)) (x := w) (y := 1) (args := [key.addr]) (heap := heap) rfl

theorem atomic (h : Input w key heap f) (t : Id w) (v : ℕ) (hv : v < threshold w)
    {s : Thread} (hs : Abs s 206 [(152,u v),(4,u key.addr)]) :
    let P := machine w key heap
    let m := memory w key f
    Maximum.Path P t (bound w key) blank m m (halt P t) s blank v := by
  intro P m
  have dev := layout (w := w) key heap
  have hc := dev.code t
  have hw := dev.window t
  have := sizes w
  have := offsets w
  have := h.width
  have := Nat.mul_le_mul h.width h.width
  have small : v < 2^64 := by omega
  let ptr := addPtr key.addr (8*rowIndex w)
  have addr : (P.env t).bytes (.sp .global) 8 8 ptr.toNat = some (bound w key).locs :=
    Buffer.atomicAddress (Buffer.address (i := (rowIndex w)) (w := 8) h.target h.admit rfl
      (.inr rfl) (by omega) t)
  obtain ⟨b,go,hb⟩ := straight (P := P) (t := t) (R := blank) (M := m) (N := m)
    hs hc hw 1 [] [(223,ptr),(152,u v)] rfl
    (Immediate.add (k := 8*rowIndex w) (by omega) rfl ⟨rfl,rfl,trivial⟩)
  refine Maximum.Path.before go ?_
  suffices step : Maximum.Path P t (bound w key) blank m m (halt P t) b blank (max v 0) by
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
    have test : (if (u v).toNat < threshold w then (1:UInt64) else 0) = 1 := by
      rw [toNat_ofNat_lt small,ite_eq_left hv]
    obtain ⟨a,computeFlag,ha⟩ := straight (P := P) (t := t) (R := blank) (M := m) (N := m)
      after hc hw 1 [] [(225,1)] rfl (by
        refine Immediate.step (k := threshold w) (x := u v) (v := 1) (by omega) rfl ?_ ⟨rfl,trivial⟩
        change some (if (u v).toNat < (u (threshold w)).toNat then (1:UInt64) else 0) = _
        rw [toNat_ofNat_lt (by omega : threshold w < 2^64),test])
    obtain ⟨z,jump,hz⟩ := taken (P := P) (t := t) (R := blank) (M := m) (N := m)
      (dest := 212) (p := 225) (v := 1) ha hc rfl rfl (by decide)
    obtain ⟨_,path,done⟩ := stop (computeFlag.before jump) hz hc rfl
    exact .plain path done

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

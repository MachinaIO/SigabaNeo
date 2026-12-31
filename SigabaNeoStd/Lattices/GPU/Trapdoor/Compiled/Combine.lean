import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Remainder
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Memory
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeCombine
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Public

/-!
# Recombining the split public product on the device

The base 256 profile launches four blocks of 256 threads. Each one
combines the NTT elements at i and 1024+i and writes one 32-bit result.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Combine
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Transform

theorem merge (x y : ZMod 2013265921) :
    (modQ (wide (u y.val) 128 + u x.val)).toNat = (Transform.merge 256 x y).val := by
  have hx := x.val_lt
  have hy := y.val_lt
  have h : 2^Decision.shift 256 = 128 := by decide
  rw [modQ_eq, wide, toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt (show y.val < 2^32 by omega)]
  change (u (y.val * 128) + u x.val).toNat % 2013265921 = _
  rw [← UInt64.ofNat_add, UInt64.toNat_ofNat', Nat.add_comm (y.val*128),
    Transform.merge, ZMod.val_natCast, h, Nat.mod_mod]

theorem next {i : ℕ} (h : i < 1024) : low32 (u i + 1024) = u (i+1024) := by
  change low32 (u i + u 1024) = _
  rw [← UInt64.ofNat_add, low32_ofNat (by omega)]

abbrev Id := Threads 4 1
abbrev Values := ℕ → ZMod 2013265921

variable {src dst : Buffer} {heap : List Alloc} {lo hi : Values}

def launch (src dst : Buffer) (heap : List Alloc) := grid 4 1 [src.addr,dst.addr] heap
def writes (dst : Buffer) (t : Id) := dst.field 4 (index t)
def values (lo hi : Values) (i : ℕ) := (Transform.merge 256 (lo i) (hi i)).val

structure Input (src dst : Buffer) (heap : List Alloc) (lo hi : Values) : Prop where
  admit : (launch src dst heap).Admits combine_kernel
  source : src.Fits heap (4*2048)
  target : dst.Fits heap (4*1024)
  apart : src.slot ≠ dst.slot
  left : ∀ i < 1024, src.initialized ((launch src dst heap).init combine_kernel) 4 i (lo i).val
  right : ∀ i < 1024, src.initialized ((launch src dst heap).init combine_kernel) 4 (i+1024) (hi i).val

private theorem lane (h : Input src dst heap lo hi) (t : Id) :
    Done ((launch src dst heap).prog combine_kernel) t dst.outside
      (writes dst) (dst.image 4 (values lo hi)) := by
  let P := (launch src dst heap).prog combine_kernel
  have h₀ : Param 4 1 combine_kernel [src.addr,dst.addr] heap t dst.outside 262144 src.addr :=
    arg0 (a := src) (n₁ := "_ZN6sigaba4mp1214combine_kernelEPKjPj_param_0")
      (rest := [param "_ZN6sigaba4mp1214combine_kernelEPKjPj_param_1" 1]) t
      (h.source.ptr h.admit (by decide)) (fun _ _ _ nh => by cases nh) rfl rfl
  have h₁ : Param 4 1 combine_kernel [src.addr,dst.addr] heap t dst.outside 524288 dst.addr :=
    arg1 (a := dst) (n₁ := "_ZN6sigaba4mp1214combine_kernelEPKjPj_param_0")
      (n₂ := "_ZN6sigaba4mp1214combine_kernelEPKjPj_param_1") (rest := []) t
      (h.target.ptr h.admit (by decide)) (fun _ _ _ nh => by cases nh) rfl rfl
  have hb : index t < 1024 := index_bound (by decide) t
  have hi' : index t < 2^32 := by omega
  have a := Buffer.load (R := dst.outside) h.source h.admit rfl (.inl rfl) (by omega) t
    (fun _ => Buffer.disjoint h.apart) (h.left _ hb)
  have b := Buffer.load (R := dst.outside) h.source h.admit rfl (.inl rfl) (by omega) t
    (fun _ => Buffer.disjoint h.apart) (h.right _ hb)
  have c := Buffer.store (i := index t) h.target h.admit rfl (.inl rfl) (by omega)
    t (values lo hi)
  have ha := (lo (index t)).val_lt
  have hy := (hi (index t)).val_lt
  rw [← toNat_ofNat_lt (by omega : (lo (index t)).val < 2^64)] at a
  rw [← toNat_ofNat_lt (by omega : (hi (index t)).val < 2^64)] at b
  rw [show values lo hi (index t) = _ from (merge _ _).symm] at c
  unfold addPtr at a b c
  rw [← stride hi' (by decide : 4 < 2^32), ← mad t hi'] at a c
  rw [← stride (by omega : index t + 1024 < 2^32) (by decide : 4 < 2^32),
    ← next hb, ← mad t hi'] at b
  have hs : Abs (P.env t).start 0 (Compiled.entry t false false) :=
    start (d := combine_kernel) (args := [src.addr,dst.addr]) (heap := heap) t
      (by decide) (by decide) rfl
  have hc : (P.env t).code = combine_kernel.body := rfl
  have hw : (P.env t).window = 0 :=
    window (args := [src.addr,dst.addr]) (heap := heap) combine_kernel t
  have wr : written [writes dst t] = writes dst t := by funext l; simp [written,blank]
  have free : ∀ l, written [writes dst t] l → ¬dst.outside l := by
    rw [wr]
    exact fun _ h => Buffer.apart h
  obtain ⟨z,run,hz⟩ := block (P := P) (t := t) (R := dst.outside)
    (C := combine_kernel.body) (M := P.init) (N := dst.image 4 (values lo hi))
    hs hc hw 26 [u src.addr,u dst.addr,u (lo (index t)).val,u (hi (index t)).val]
    [writes dst t] [] rfl free ⟨h₀,h₁,a,b,c,trivial⟩
  rw [wr] at run
  exact done run hz hc rfl (fun _ => Or.inl)

theorem execute (h : Input src dst heap lo hi) :
    Completed ((launch src dst heap).prog combine_kernel) (writes dst)
      (dst.image 4 (values lo hi)) := by
  apply complete (C := combine_kernel.body) (fun _ => rfl) (by decide) _ _ (lane h)
  · exact fun _ _ hh => Buffer.apart hh
  · intro u v _ hu hv
    exact lane_unique (Buffer.unique hu hv) (by
      have := row_bound (by decide) u
      have := row_bound (by decide) v
      omega)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Combine

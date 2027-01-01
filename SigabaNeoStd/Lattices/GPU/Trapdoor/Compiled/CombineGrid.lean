import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Combine
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Immediate
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Read

/-!
# The combine entry of every profile with two components

`nvcc` emits the same instructions for `combine_kernel` in `cuda/mp12.cu`
for every profile that splits a proposal. The 64-bit shift by `scale` is a
widening multiplication of the 32-bit high product by `2^scale`, and that
immediate is the only one that depends on the profile. Four blocks of 256
lanes combine the words at `i` and `1024+i` and write one reduced word.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Combine.Grid
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Transform

private def scale (base : ℕ) : PInstr → PInstr
  | (g,.alu (.mulWide 32 false) d [.reg r,.imm 128]) =>
    (g,.alu (.mulWide 32 false) d [.reg r,.imm (2^Decision.shift base)])
  | i => i

/-- The entry of a profile whose split is at `Decision.shift base` bits. -/
def kernel (base : ℕ) : KDecoded :=
  { combine_kernel with body := combine_kernel.body.map (scale base) }

/-- The byte profile is the certified decoding of `Reference/combine.ptx`. -/
theorem bytes : kernel 256 = combine_kernel := by rfl

theorem bytes_decoded : decodeEntry combineArt = some (kernel 256) :=
  bytes ▸ combine_ptx_decoded

/-- The reduced sum of the low word and the shifted high word. -/
theorem merge (base : ℕ) (x y : ZMod 2013265921) :
    (modQ (wide (u y.val) (u (2^Decision.shift base)) + u x.val)).toNat =
      (Transform.merge base x y).val := by
  have hx := x.val_lt
  have hy := y.val_lt
  have hs : 2^Decision.shift base ≤ 2^30 :=
    Nat.pow_le_pow_right (by decide) (Decision.shift_le base)
  rw [modQ_eq,wide,toNat_ofNat_lt (by omega : y.val < 2^64),
    toNat_ofNat_lt (by omega : 2^Decision.shift base < 2^64),
    Nat.mod_eq_of_lt (show y.val < 2^32 by omega),
    Nat.mod_eq_of_lt (show 2^Decision.shift base < 2^32 by omega)]
  change (u (y.val*2^Decision.shift base) + u x.val).toNat % 2013265921 = _
  rw [← UInt64.ofNat_add,UInt64.toNat_ofNat',Nat.add_comm (y.val*2^Decision.shift base),
    Transform.merge,ZMod.val_natCast,Nat.mod_mod]

variable {base : ℕ} {src dst : Buffer} {heap : List Alloc} {lo hi : Values}

abbrev machine (base : ℕ) (src dst : Buffer) (heap : List Alloc) :=
  (launch src dst heap).prog (kernel base)

/-- Words written by the launch. -/
def values (base : ℕ) (lo hi : Values) (i : ℕ) := (Transform.merge base (lo i) (hi i)).val

/-- Two source polynomials and one destination polynomial in distinct allocations. -/
structure Placement (base : ℕ) (src dst : Buffer) (heap : List Alloc) : Prop where
  admit : (launch src dst heap).Admits (kernel base)
  source : src.Fits heap (4*2048)
  target : dst.Fits heap (4*1024)
  apart : src.slot ≠ dst.slot

structure Input (base : ℕ) (src dst : Buffer) (heap : List Alloc) (lo hi : Values) : Prop
    extends Placement base src dst heap where
  left : ∀ i < 1024, src.initialized (machine base src dst heap).init 4 i (lo i).val
  right : ∀ i < 1024, src.initialized (machine base src dst heap).init 4 (i+1024) (hi i).val

private theorem lane (h : Input base src dst heap lo hi) (t : Id) :
    Done (machine base src dst heap) t dst.outside
      (writes dst) (dst.image 4 (values base lo hi)) := by
  let P := machine base src dst heap
  let N := dst.image 4 (values base lo hi)
  let s := Decision.shift base
  have hs : 2^s ≤ 2^30 := Nat.pow_le_pow_right (by decide) (Decision.shift_le base)
  have h₀ : Param 4 1 (kernel base) [src.addr,dst.addr] heap t dst.outside 262144 src.addr :=
    arg0 (a := src) (n₁ := "_ZN6sigaba4mp1214combine_kernelEPKjPj_param_0")
      (rest := [param "_ZN6sigaba4mp1214combine_kernelEPKjPj_param_1" 1]) t
      (h.source.ptr h.admit (by decide)) (fun _ _ _ nh => by cases nh) rfl rfl
  have h₁ : Param 4 1 (kernel base) [src.addr,dst.addr] heap t dst.outside 524288 dst.addr :=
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
    t (values base lo hi)
  have ha := (lo (index t)).val_lt
  have hy := (hi (index t)).val_lt
  rw [← toNat_ofNat_lt (by omega : (lo (index t)).val < 2^64)] at a
  rw [← toNat_ofNat_lt (by omega : (hi (index t)).val < 2^64)] at b
  rw [show values base lo hi (index t) = _ from (merge base _ _).symm] at c
  unfold addPtr at a b c
  rw [← stride hi' (by decide : 4 < 2^32), ← mad t hi'] at a
  rw [← stride (by omega : index t + 1024 < 2^32) (by decide : 4 < 2^32),
    ← next hb, ← mad t hi'] at b
  have start : Abs (P.env t).start 0 (Compiled.entry t false false) :=
    Compiled.start (d := kernel base) (args := [src.addr,dst.addr]) (heap := heap) t
      (by decide) (by decide) rfl
  have code : (P.env t).code = (kernel base).body := rfl
  have win : (P.env t).window = 0 :=
    window (args := [src.addr,dst.addr]) (heap := heap) (kernel base) t
  have offset : wide (low32 (u (t.1.val%4)*256+u t.2.val)) (u 4) = u (4*index t) := by
    rw [mad t hi']
    exact stride hi' (by decide)
  obtain ⟨z₁,run₁,hz₁⟩ := straight (P := P) (t := t) (R := dst.outside)
    (M := P.init) (N := N)
    start code win 15 [u src.addr,u dst.addr,u (lo (index t)).val,u (hi (index t)).val]
    [(5,u dst.addr),(11,u (4*index t)),(13,u (lo (index t)).val),(17,u (hi (index t)).val)] rfl
    ⟨h₀,h₁,a,b,rfl,congrArg some offset,rfl,rfl,trivial⟩
  have wr : written [writes dst t] = writes dst t := by funext l; simp [written,blank]
  have free : ∀ l, written [writes dst t] l → ¬dst.outside l := by
    rw [wr]
    exact fun _ h => Buffer.apart h
  obtain ⟨z₂,run₂,hz₂⟩ := block (P := P) (t := t) (R := dst.outside)
    (M := P.init) (N := N)
    hz₁ code win 11 [] [writes dst t] [] rfl free
    (Immediate.step (k := 2^s) (x := u (hi (index t)).val)
      (v := wide (u (hi (index t)).val) (u (2^s))) (by omega) rfl rfl ⟨c,trivial⟩)
  have run := run₁.before run₂
  rw [wr] at run
  exact done run hz₂ code rfl (fun _ => Or.inl)

theorem execute (h : Input base src dst heap lo hi) :
    Completed (machine base src dst heap) (writes dst) (dst.image 4 (values base lo hi)) := by
  apply complete (C := (kernel base).body) (fun _ => rfl) rfl _ _ (lane h)
  · exact fun _ _ hh => Buffer.apart hh
  · intro u v _ hu hv
    exact lane_unique (Buffer.unique hu hv) (by
      have := row_bound (by decide) u
      have := row_bound (by decide) v
      omega)

/-- Every word of the destination after the launch. -/
theorem read (h : Input base src dst heap lo hi) :
    ∃ z, Result (machine base src dst heap) z ∧ ∀ i : Fin 1024,
      dst.initialized z.mem 4 i.val (Transform.merge base (lo i.val) (hi i.val)).val := by
  obtain ⟨z,ho⟩ := execute h
  refine ⟨z,ho.finished,fun i => ?_⟩
  obtain ⟨t,he⟩ := covers (x := 4) i.isLt
  exact ho.read (i := i.val) (show values base lo hi i.val < 2^(8*4) from
    (Transform.merge _ _ _).val_lt.trans (by decide)) ⟨t,by rw [writes,he]; exact fun _ => id⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Combine.Grid

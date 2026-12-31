import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Memory
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeLift
import SigabaNeoStd.Lattices.GPU.Trapdoor.Lifting

/-!
# Primary and auxiliary residues produced by lift_kernel

The one-component path loads the low four bytes of each signed 64-bit
proposal coefficient and uses an arithmetic right shift to form both masks.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lift
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery Lifting

def reduceWord (x : UInt64) (p : ℕ) : UInt64 :=
  low32 (low32 (asr32 x 31 &&& u p) + x)

theorem mask (x : ℤ) :
    asr32 (u (u32 x)) 31 = if word x < 0 then u (2^32-1) else 0 := by
  have hx : u32 x < 2^32 := by unfold u32; omega
  rw [asr32,toNat_ofNat_lt (by omega)]
  change u (ofInt 32 (word x / 2^31)) = _
  have hl : -(2:ℤ)^31 ≤ word x := by unfold word i32; split <;> omega
  have hh : word x < 2^31 := by unfold word i32; split <;> omega
  split
  · rw [show word x / 2^31 = -1 by omega]; rfl
  · rw [show word x / 2^31 = 0 by omega]; rfl

theorem reduced (x : ℤ) {p : ℕ} (hp : p < 2^32) :
    (reduceWord (u (u32 x)) p).toNat = residue (word x) p := by
  have hx : u32 x < 2^32 := by unfold u32; omega
  have hword : u32 (word x) = u32 x := by unfold word i32 u32; split <;> omega
  have cut : u (2^32-1) &&& u p = u p := by
    apply UInt64.toNat_inj.mp
    rw [UInt64.toNat_and,toNat_ofNat_lt (by decide), toNat_ofNat_lt (by omega),Nat.and_comm,
      Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt hp]
  rw [reduceWord,mask,residue,hword]
  split
  · rw [cut,low32_ofNat hp,low32_toNat,← UInt64.ofNat_add,toNat_ofNat_lt (by omega)]
    omega
  · simp only [UInt64.zero_and,show low32 0 = 0 by rfl,UInt64.zero_add,
      low32_ofNat hx,toNat_ofNat_lt (by omega : u32 x < 2^64)]

abbrev Id := Threads 668 1

-- a[1] starts 11 * 31 polynomials into Work.
def launch (src dst : Buffer) (heap : List Alloc) := grid 668 1 [src.addr,dst.addr] heap
def writes (dst : Buffer) (t : Id) (l : Loc) :=
  dst.field 4 (index t) l ∨ dst.field 4 (index t+349184) l

def values (p : ℕ → ℤ) (i : ℕ) :=
  if i < 349184 then residue (word (p i)) q else residue (word (p (i-349184))) aux

structure Placement (src dst : Buffer) (heap : List Alloc) : Prop where
  admit : (launch src dst heap).Admits lift_kernel
  source : src.Fits heap (8*171008)
  target : dst.Fits heap (4*(349184+171008))
  apart : src.slot ≠ dst.slot

structure Input (src dst : Buffer) (heap : List Alloc) (p : ℕ → ℤ) : Prop
    extends Placement src dst heap where
  data : ∀ i < 171008, src.initialized ((launch src dst heap).init lift_kernel) 8 i
    ((p i % 2^64).toNat)

variable {src dst : Buffer} {heap : List Alloc} {p : ℕ → ℤ}

private theorem low {i : ℕ} (h : Input src dst heap p) (hi : i < 171008) :
    src.initialized ((launch src dst heap).init lift_kernel) 4 (2*i) (u32 (p i)) := by
  refine ⟨by unfold u32; omega,?_⟩
  intro j hj
  rw [show 4*(2*i) = 8*i by omega,(h.data i hi).2 _ (by omega)]
  interval_cases j <;> simp [u32,bits] <;> omega

private theorem lane (h : Input src dst heap p) (t : Id) :
    Done ((launch src dst heap).prog lift_kernel) t dst.outside
      (writes dst) (dst.image 4 (values p)) := by
  let P := (launch src dst heap).prog lift_kernel
  have h₀ : Param 668 1 lift_kernel [src.addr,dst.addr] heap t dst.outside 262144 src.addr :=
    arg0 (a := src) (n₁ := "_ZN6sigaba4mp1211lift_kernelEPKNS0_8ProposalEPNS0_4WorkE_param_0")
      (rest := [param "_ZN6sigaba4mp1211lift_kernelEPKNS0_8ProposalEPNS0_4WorkE_param_1" 1]) t
      (h.source.ptr h.admit (by decide)) (fun _ _ _ nh => by cases nh) rfl rfl
  have h₁ : Param 668 1 lift_kernel [src.addr,dst.addr] heap t dst.outside 524288 dst.addr :=
    arg1 (a := dst) (n₁ := "_ZN6sigaba4mp1211lift_kernelEPKNS0_8ProposalEPNS0_4WorkE_param_0")
      (n₂ := "_ZN6sigaba4mp1211lift_kernelEPKNS0_8ProposalEPNS0_4WorkE_param_1") (rest := []) t
      (h.target.ptr h.admit (by decide)) (fun _ _ _ nh => by cases nh) rfl rfl
  have hb : index t < 171008 := index_bound (by decide) t
  have hi : index t < 2^32 := by omega
  have a := Buffer.load (R := dst.outside) h.source h.admit rfl (.inl rfl) (by omega)
    t (fun _ => Buffer.disjoint h.apart) (low h hb)
  have c := Buffer.store (i := index t) h.target h.admit rfl (.inl rfl) (by omega) t (values p)
  have d := Buffer.store (i := index t+349184) h.target h.admit rfl (.inl rfl) (by omega)
    t (values p)
  have hn : u32 (p (index t)) < 2^64 := by unfold u32; omega
  rw [← toNat_ofNat_lt hn,show 4*(2*index t) = 8*index t by omega] at a
  rw [values,ite_eq_left (by omega : index t < 349184),← reduced _ (by decide)] at c
  rw [values,ite_eq_right (by omega : ¬index t+349184 < 349184),Nat.add_sub_cancel,
    ← reduced _ (by decide), Nat.mul_add, addPtr,
    show u (4*index t+4*349184) = u (4*index t) + u (4*349184) from UInt64.ofNat_add _ _,
    ← UInt64.add_assoc] at d
  unfold addPtr at a c
  rw [← stride hi (by decide : 4 < 2^32), ← mad t hi] at c d
  rw [← stride hi (by decide : 8 < 2^32), ← mad t hi] at a
  have hs : Abs (P.env t).start 0 (Compiled.entry t false false) :=
    start (d := lift_kernel) (args := [src.addr,dst.addr]) (heap := heap) t
      (by decide) (by decide) rfl
  have hc : (P.env t).code = lift_kernel.body := rfl
  have hw : (P.env t).window = 0 :=
    window (args := [src.addr,dst.addr]) (heap := heap) lift_kernel t
  let ws := [dst.field 4 (index t),dst.field 4 (index t+349184)]
  have wr : written ws = writes dst t := by funext l; simp [written,ws,blank,writes]
  have free : ∀ l, written ws l → ¬dst.outside l := by
    rw [wr]
    exact fun _ e => e.elim Buffer.apart Buffer.apart
  obtain ⟨z,run,hz⟩ := block (P := P) (t := t) (R := dst.outside)
    (C := lift_kernel.body) (M := P.init) (N := dst.image 4 (values p))
    hs hc hw 20 [u src.addr,u dst.addr,u (u32 (p (index t)))] ws [] rfl free
    ⟨h₀,h₁,a,c,d,trivial⟩
  rw [wr] at run
  exact done run hz hc rfl (fun _ => Or.inl)

theorem execute (h : Input src dst heap p) :
    Completed ((launch src dst heap).prog lift_kernel) (writes dst)
      (dst.image 4 (values p)) := by
  apply complete (C := lift_kernel.body) (fun _ => rfl) (by decide) _ _ (lane h)
  · exact fun _ _ e => e.elim Buffer.apart Buffer.apart
  · intro u v _ hu hv
    have := row_bound (by decide) u
    have := row_bound (by decide) v
    have := index_bound (by decide) u
    have := index_bound (by decide) v
    apply lane_unique _ (by omega)
    rcases hu with h|h <;> rcases hv with g|g <;> have := Buffer.unique h g <;> omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lift

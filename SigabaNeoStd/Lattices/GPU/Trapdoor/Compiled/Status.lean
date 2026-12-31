import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Center32
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeFinish

/-!
# Status and sign extension in the one-prime finish kernel
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Finish
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery

theorem plus (p : ℤ) (x : ZMod 2013265921) :
    (u ((p % 2^64).toNat) + center (u x.val)).toNat = ((p + centered x.val) % 2^64).toNat := by
  rw [UInt64.toNat_add, center_eq, toNat_ofNat_lt (by omega)]
  omega

abbrev Id := Threads 668 1

def launch (draw work out : Buffer) (heap : List Alloc) :=
  grid 668 1 [draw.addr,work.addr,out.addr] heap

structure Data where
  status : ℕ
  proposal : ℕ → ℤ
  upper : ℕ → ZMod 2013265921

def Data.value (f : Data) (i : ℕ) :=
  if f.status = 0 then ((f.proposal i + centered (f.upper i).val) % 2^64).toNat else 0

def reads (out : Buffer) (l : Loc) := out.outside l ∨ out.field 4 342016 l

def writes (out : Buffer) (f : Data) (t : Id) (l : Loc) :=
  (f.status ≠ 0 ∨ index t < 139264) ∧ out.field 8 (index t) l

structure Placement (draw work out : Buffer) (heap : List Alloc) : Prop where
  admit : (launch draw work out heap).Admits finish_kernel
  source : draw.Fits heap (8*171008)
  input : work.Fits heap (4*139264)
  target : out.Fits heap (8*171008+4)
  apart : draw.slot ≠ out.slot ∧ work.slot ≠ out.slot

structure Input (draw work out : Buffer) (heap : List Alloc) (f : Data) : Prop
    extends Placement draw work out heap where
  status : out.initialized ((launch draw work out heap).init finish_kernel) 4 342016 f.status
  proposal : f.status = 0 → ∀ i < 139264,
    draw.initialized ((launch draw work out heap).init finish_kernel) 8 i
      ((f.proposal i % 2^64).toNat)
  product : f.status = 0 → ∀ i < 139264,
    work.initialized ((launch draw work out heap).init finish_kernel) 4 i (f.upper i).val

variable {draw work out : Buffer} {heap : List Alloc} {f : Data}

abbrev machine (draw work out : Buffer) (heap : List Alloc) :=
  (launch draw work out heap).prog finish_kernel

def test (x : ℕ) : UInt64 := if x = 0 then 1 else 0

def after (draw work out : Buffer) (f : Data) (t : Id) : SymRegs :=
  [(15,addPtr out.addr (8*index t)),(13,u (index t)),(12,test f.status),
   (9,u (index t)),(4,u work.addr),(3,u draw.addr)]

private theorem statusTest {s : ℕ} (hs : s < 2^32) :
    (if (u s).toNat % 2^32 = 0 then (1:UInt64) else 0) = test s := by
  rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt hs]
  rfl

theorem boot (h : Input draw work out heap f) (t : Id) (M : Mem) :
    let P := machine draw work out heap
    ∃ z, Lane P t (reads out) P.init M (P.env t).start z blank ∧
      Abs z 13 (after draw work out f t) := by
  intro P
  let args := [draw.addr,work.addr,out.addr]
  have ro : ∀ n i, reads out (.byte n none i) := fun _ _ => .inl (fun _ nh => by cases nh)
  have h₀ : Param 668 1 finish_kernel args heap t (reads out) 262144 draw.addr :=
    arg0 (a := draw) (n₁ := "_ZN6sigaba4mp1213finish_kernelEPKNS0_8ProposalEPKNS0_4WorkEPNS0_6OutputE_param_0")
      (rest := [param "_ZN6sigaba4mp1213finish_kernelEPKNS0_8ProposalEPKNS0_4WorkEPNS0_6OutputE_param_1" 1,
        param "_ZN6sigaba4mp1213finish_kernelEPKNS0_8ProposalEPKNS0_4WorkEPNS0_6OutputE_param_2" 2]) t
      (h.source.ptr h.admit (by decide)) ro rfl rfl
  have h₁ : Param 668 1 finish_kernel args heap t (reads out) 524288 work.addr :=
    arg1 (a := work) (n₁ := "_ZN6sigaba4mp1213finish_kernelEPKNS0_8ProposalEPKNS0_4WorkEPNS0_6OutputE_param_0")
      (n₂ := "_ZN6sigaba4mp1213finish_kernelEPKNS0_8ProposalEPKNS0_4WorkEPNS0_6OutputE_param_1")
      (rest := [param "_ZN6sigaba4mp1213finish_kernelEPKNS0_8ProposalEPKNS0_4WorkEPNS0_6OutputE_param_2" 2]) t
      (h.input.ptr h.admit (by decide)) ro rfl rfl
  have h₂ : Param 668 1 finish_kernel args heap t (reads out) 786432 out.addr :=
    arg2 (a := out) (n₁ := "_ZN6sigaba4mp1213finish_kernelEPKNS0_8ProposalEPKNS0_4WorkEPNS0_6OutputE_param_0")
      (n₂ := "_ZN6sigaba4mp1213finish_kernelEPKNS0_8ProposalEPKNS0_4WorkEPNS0_6OutputE_param_1")
      (n₃ := "_ZN6sigaba4mp1213finish_kernelEPKNS0_8ProposalEPKNS0_4WorkEPNS0_6OutputE_param_2") (rest := []) t
      (h.target.ptr h.admit (by decide)) ro rfl rfl
  have hs : Abs (P.env t).start 0 (Compiled.entry t true false) :=
    start (d := finish_kernel) (args := args) (heap := heap) t (by decide) (by decide) rfl
  have hc : (P.env t).code = finish_kernel.body := rfl
  have hw : (P.env t).window = 0 := window (args := args) (heap := heap) finish_kernel t
  have hv : f.status < 2^32 := h.status.1
  have hr := Buffer.load (R := reads out) h.target h.admit rfl (.inl rfl) (by decide)
    t (fun _ e => .inr e) h.status
  rw [← toNat_ofNat_lt (by omega : f.status < 2^64)] at hr
  have hi : index t < 2^32 := (index_bound (by decide) t).trans (by decide)
  let pos := low32 (u (t.1.val % 668) * 256 + u t.2.val)
  have addr : u out.addr + wide pos (u 8) = addPtr out.addr (8*index t) := by
    rw [show pos = _ from mad t hi, stride hi (by decide : 8 < 2^32)]
    rfl
  have val : low32 pos = u (index t) := by rw [show pos = _ from mad t hi,low32_ofNat hi]
  exact straight hs hc hw 13 [u draw.addr,u work.addr,u out.addr,u f.status]
    (after draw work out f t) rfl
    ⟨h₀,h₁,h₂,hr,congrArg some addr,congrArg some val,congrArg some (statusTest hv),
      congrArg some (mad t hi),rfl,rfl,trivial⟩

theorem free (t : Id) (l : Loc) (h : out.field 8 (index t) l) : ¬reads out l := by
  rintro (he|he)
  · exact Buffer.apart h he
  · obtain ⟨j,hj,hj'⟩ := h
    obtain ⟨k,hk,hk'⟩ := he
    have := (Loc.heap.inj (hj'.symm.trans hk')).2
    have := index_bound (by decide) t
    omega

theorem loads {i : ℕ} (h : Input draw work out heap f) (hf : f.status = 0)
    (hi : i < 139264) (t : Id) :
    let P := machine draw work out heap
    Load (P.env t) (reads out) P.init (.sp .global) 4 (u work.addr + shl64 (u i) 2).toNat
      (u (f.upper i).val).toNat ∧
    Load (P.env t) (reads out) P.init (.sp .global) 8 (u draw.addr + shl64 (u i) 3).toNat
      (u ((f.proposal i % 2^64).toNat)).toNat := by
  have hx := (f.upper i).val_lt
  have two : shl64 (u i) 2 = u (4*i) := by
    rw [shl64,toNat_ofNat_lt (by omega),Nat.shiftLeft_eq]
    change u (i * 4 % 2^64) = _
    rw [Nat.mod_eq_of_lt (by omega),Nat.mul_comm i 4]
  have three : shl64 (u i) 3 = u (8*i) := shl64_ofNat (by omega)
  have eq : (u ((f.proposal i % 2^64).toNat)).toNat = (f.proposal i % 2^64).toNat :=
    toNat_ofNat_lt (by omega)
  rw [two,three, toNat_ofNat_lt (by omega : (f.upper i).val < 2^64), eq]
  exact ⟨Buffer.load h.input h.admit rfl (.inl rfl) (by omega)
      t (fun _ e => .inl (Buffer.disjoint h.apart.2 e)) (h.product hf i hi),
    Buffer.load h.source h.admit rfl (.inr rfl) (by omega)
      t (fun _ e => .inl (Buffer.disjoint h.apart.1 e)) (h.proposal hf i hi)⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Finish

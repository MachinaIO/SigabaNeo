import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Vector
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Masks
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeInitDigits

/-!
# Launch and aligned input of init_digits_kernel
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery

namespace Init

def launch (draw work : Buffer) (heap : List Alloc) := grid 124 1 [draw.addr,work.addr] heap

abbrev machine (draw work : Buffer) (heap : List Alloc) :=
  (launch draw work heap).prog init_digits_kernel

structure Input (draw work : Buffer) (heap : List Alloc) (v : ℕ → ℤ) : Prop where
  admit : (launch draw work heap).Admits init_digits_kernel
  source : draw.Fits heap (16*(85760+31744))
  target : work.Fits heap (4*698368)
  aligned : draw.addr % 16 = 0
  apart : draw.slot ≠ work.slot
  data : ∀ i < 31744, let M := (machine draw work heap).init
    draw.initialized M 8 (2*(85760+i)) (word64 (v i)).toNat ∧
    draw.initialized M 8 (2*(85760+i)+1) (word64 (v i / 2^64)).toNat

variable {draw work : Buffer} {heap : List Alloc} {v : ℕ → ℤ}

def fetched (work : Buffer) (v : ℕ → ℤ) (i : ℕ) : SymRegs :=
  [(19,u (address i 0)),(5,u work.addr),(13,word64 (v i)),(17,low32 (word64 (v i)))]

theorem boot (h : Input draw work heap v) (t : Id) (M : Mem) :
    let P := machine draw work heap
    ∃ z, Lane P t work.outside P.init M (P.env t).start z blank ∧
      Abs z 16 (fetched work v (index t)) := by
  intro P
  let args := [draw.addr,work.addr]
  have h₀ : Param 124 1 init_digits_kernel args heap t work.outside 262144 draw.addr :=
    arg0 (a := draw) (n₁ := "_ZN6sigaba4mp1218init_digits_kernelEPKNS0_8ProposalEPNS0_4WorkE_param_0")
      (rest := [param "_ZN6sigaba4mp1218init_digits_kernelEPKNS0_8ProposalEPNS0_4WorkE_param_1" 1]) t
      (h.source.ptr h.admit (by decide)) (fun _ _ _ nh => by cases nh) rfl rfl
  have h₁ : Param 124 1 init_digits_kernel args heap t work.outside 524288 work.addr :=
    arg1 (a := work) (n₁ := "_ZN6sigaba4mp1218init_digits_kernelEPKNS0_8ProposalEPNS0_4WorkE_param_0")
      (n₂ := "_ZN6sigaba4mp1218init_digits_kernelEPKNS0_8ProposalEPNS0_4WorkE_param_1") (rest := []) t
      (h.target.ptr h.admit (by decide)) (fun _ _ _ nh => by cases nh) rfl rfl
  have hb : index t < 31744 := index_bound (by decide) t
  have hi : index t < 2^32 := by omega
  have hs : Abs (P.env t).start 0 (Compiled.entry t false false) :=
    start (d := init_digits_kernel) (args := args) (heap := heap) t (by decide) (by decide) rfl
  have hc : (P.env t).code = init_digits_kernel.body := rfl
  have hw : (P.env t).window = 0 := window (args := args) (heap := heap) init_digits_kernel t
  obtain ⟨lo,up⟩ := h.data (index t) hb
  have hr := Buffer.loadPair (R := work.outside) (i := 85760+index t)
    h.source h.admit rfl h.aligned (by omega) t (fun _ _ => Buffer.disjoint h.apart) lo up
  rw [addPtr,show 16*(85760+index t) = 16*index t+1372160 by omega,
    show u (16*index t+1372160) = u (16*index t) + u 1372160 from UInt64.ofNat_add _ _,
    ← UInt64.add_assoc,← stride hi (by decide : 16 < 2^32),← mad t hi] at hr
  have idx := align hb
  rw [← mad t hi] at idx
  exact straight hs hc hw 16 [u draw.addr,u work.addr,word64 (v (index t)),
      word64 (v (index t) / 2^64)] (fetched work v (index t)) rfl
    ⟨h₀,h₁,rfl,hr,congrArg some idx,rfl,rfl,rfl,trivial⟩

theorem free {i n : ℕ} (l : Loc) (h : span work i n l) : ¬work.outside l := by
  obtain ⟨_,_,e⟩ := h
  exact e.elim Buffer.apart Buffer.apart

end Init

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits

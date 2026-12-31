import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Vector
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Masks
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.InitKernel

/-!
# Launch and aligned input of init_digits_kernel
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery WorkLayout

namespace Init

def launch (w : ℕ) (draw work : Buffer) (heap : List Alloc) := grid (4*w) 1 [draw.addr,work.addr] heap

abbrev machine (base w : ℕ) (draw work : Buffer) (heap : List Alloc) :=
  (launch w draw work heap).prog (kernel base w)

structure Input (base w : ℕ) (draw work : Buffer) (heap : List Alloc) (v : ℕ → ℤ) : Prop where
  width : w ≤ 60
  admit : (launch w draw work heap).Admits (kernel base w)
  source : draw.Fits heap (16*(imageIndex w+w*1024))
  target : work.Fits heap (4*(2*pitch base w))
  aligned : draw.addr % 16 = 0
  apart : draw.slot ≠ work.slot
  data : ∀ i < w*1024, let M := (machine base w draw work heap).init
    draw.initialized M 8 (2*(imageIndex w+i)) (word64 (v i)).toNat ∧
    draw.initialized M 8 (2*(imageIndex w+i)+1) (word64 (v i / 2^64)).toNat

variable {base w : ℕ} {draw work : Buffer} {heap : List Alloc} {v : ℕ → ℤ}

def fetched (work : Buffer) (v : ℕ → ℤ) (i : ℕ) : SymRegs :=
  [(5,u work.addr),(13,word64 (v i)),(14,word64 (v i / 2^64)),
    (15,shrw 32 (u i) 10),(16,low32 (u i &&& 1023))]

theorem boot (h : Input base w draw work heap v) (t : Id w) (M : Mem) :
    let P := machine base w draw work heap
    ∃ z, Lane P t work.outside P.init M (P.env t).start z blank ∧
      Abs z 13 (fetched work v (index t)) := by
  intro P
  let args := [draw.addr,work.addr]
  have h₀ : Param (4*w) 1 (kernel base w) args heap t work.outside 262144 draw.addr :=
    arg0 (a := draw) (n₁ := "_ZN6sigaba4mp1218init_digits_kernelEPKNS0_8ProposalEPNS0_4WorkE_param_0")
      (rest := [param "_ZN6sigaba4mp1218init_digits_kernelEPKNS0_8ProposalEPNS0_4WorkE_param_1" 1]) t
      (h.source.ptr h.admit (by unfold imageIndex; omega)) (fun _ _ _ nh => by cases nh) rfl rfl
  have h₁ : Param (4*w) 1 (kernel base w) args heap t work.outside 524288 work.addr :=
    arg1 (a := work) (n₁ := "_ZN6sigaba4mp1218init_digits_kernelEPKNS0_8ProposalEPNS0_4WorkE_param_0")
      (n₂ := "_ZN6sigaba4mp1218init_digits_kernelEPKNS0_8ProposalEPNS0_4WorkE_param_1") (rest := []) t
      (h.target.ptr h.admit (by have := proposal_le base w; omega)) (fun _ _ _ nh => by cases nh) rfl rfl
  have hb : index t < w*1024 := WorkLayout.index_lt t
  have hi : index t < 2^32 := by have := h.width; omega
  have hs : Abs (P.env t).start 0 (Compiled.entry t false false) :=
    start (d := (kernel base w)) (args := args) (heap := heap) t (by have := h.width; omega) (by decide) rfl
  have hc : (P.env t).code = (kernel base w).body := rfl
  have hw : (P.env t).window = 0 := window (args := args) (heap := heap) (kernel base w) t
  obtain ⟨lo,up⟩ := h.data (index t) hb
  have hr := Buffer.loadPair (R := work.outside) (i := imageIndex w+index t)
    h.source h.admit rfl h.aligned (by omega) t (fun _ _ => Buffer.disjoint h.apart) lo up
  rw [addPtr,show 16*(imageIndex w+index t) = 16*index t+16*imageIndex w by omega,
    show u (16*index t+16*imageIndex w) = u (16*index t) + u (16*imageIndex w) from
      UInt64.ofNat_add _ _,← UInt64.add_assoc,← stride hi (by decide : 16 < 2^32),← mad t hi] at hr
  have read : ReadVector (P.env t) work.outside P.init (.sp .global) 8
      (off (u draw.addr + wide (low32 (u (t.1.val % (4*w)) * 256 + u t.2.val)) 16)
        (16*imageIndex w)).toNat [word64 (v (index t)),word64 (v (index t) / 2^64)] := by
    rw [off_eq]
    exact hr
  exact straight hs hc hw 13 [u draw.addr,u work.addr,word64 (v (index t)),
      word64 (v (index t) / 2^64)] (fetched work v (index t)) rfl
    ⟨h₀,h₁,rfl,read,rfl,rfl,rfl,congrArg some (congrArg (fun x => shrw 32 x 10) (mad t hi)),
      congrArg some (congrArg (fun x => low32 (x &&& 1023)) (mad t hi)),trivial⟩

theorem free {i n : ℕ} (l : Loc) (h : span base w work i n l) : ¬work.outside l := by
  obtain ⟨_,_,e⟩ := h
  exact e.elim Buffer.apart Buffer.apart

end Init

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits

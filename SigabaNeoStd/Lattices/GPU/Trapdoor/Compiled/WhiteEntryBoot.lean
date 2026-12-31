import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteEntryLayout
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordSteps

/-!
# Instructions 0 to 24 of `white_kernel`

Instructions 0 to 11 load the two pointers and derive the warp and the lane
of the thread. The guard at instruction 12 sends warps from 1336 on to the
final `ret` at instruction 2256. An entered lane computes the mask of the
lower lanes and its two tape offsets, clears the loop registers and reaches
the head of the round loop at instruction 25.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Entry
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {p : Params} {R : WriteSet} {N : Mem}

/-- Pointer arguments that fit a native register, on at most `2^24` blocks. -/
structure Bounded (p : Params) : Prop where
  blocks : p.blocks ≤ 2^24
  coins : p.coins.addr < 2^64
  draw : p.draw.addr < 2^64

/-- Registers that every lane holds from the guard on. -/
def frame (t : Id p) : SymRegs :=
  [(5,u p.draw.addr),(6,u p.coins.addr),(8,u (lane t)),(12,u (warp t)),(13,u (warp t*128))]

def guarded (t : Id p) : SymRegs := (14,if Active t then 0 else 1)::frame t

/-- Registers of an entered lane at the head of the first round. -/
def entered (t : Id p) : SymRegs :=
  (19,u (2^lane t-1))::(21,u (warp t*840+lane t))::(22,u (warp t*840+768))::
    (23,0)::(24,0)::(25,0)::(26,0)::frame t

theorem exit_code : white_kernel.body[2256]? = some (none,.exit) := rfl

theorem readCoins (h : Bounded p) (ro : ∀ n i, R (.byte n none i)) (t : Id p) :
    NativeParam 64 p.blocks 1 1 white_kernel p.args p.heap t R 262144 p.coins.addr :=
  arg0 (a := p.coins) (n₁ := "_ZN6sigaba4mp1212white_kernelEPKmPNS0_8ProposalE_param_0")
    (rest := [param "_ZN6sigaba4mp1212white_kernelEPKmPNS0_8ProposalE_param_1" 1,
      ⟨"__local_depot1",.local,786432,144,4,[]⟩]) t h.coins ro rfl rfl

theorem readDraw (h : Bounded p) (ro : ∀ n i, R (.byte n none i)) (t : Id p) :
    NativeParam 64 p.blocks 1 1 white_kernel p.args p.heap t R 524288 p.draw.addr :=
  arg1 (a := p.draw) (n₁ := "_ZN6sigaba4mp1212white_kernelEPKmPNS0_8ProposalE_param_0")
    (n₂ := "_ZN6sigaba4mp1212white_kernelEPKmPNS0_8ProposalE_param_1")
    (rest := [⟨"__local_depot1",.local,786432,144,4,[]⟩]) t h.draw ro rfl rfl

theorem thread_small (h : Bounded p) (t : Id p) : thread t < 2^30 := by
  have := thread_lt t
  have := h.blocks
  omega

theorem warp_small (h : Bounded p) (t : Id p) : warp t < 2^25 := by
  have := thread_small h t
  unfold warp
  omega

theorem mask_eq : ∀ l < 32, 2^32-1-4294967295 <<< l % 2^32 = 2^l-1 := by decide

theorem laneWord (t : Id p) : low32 (u t.2.val &&& UInt64.ofNat 31) = u (lane t) := by
  have hl : t.2.val < 64 := t.2.isLt
  rw [lane_eq,low32]
  congr 1
  rw [UInt64.toNat_and,toNat_ofNat_lt (by omega)]
  change (t.2.val &&& (2^5-1)) % 2^32 = _
  rw [Nat.and_two_pow_sub_one_eq_mod]
  omega

theorem threadWord (h : Bounded p) (t : Id p) :
    low32 (u t.1.val * 64 + u t.2.val) = u (thread t) := by
  have := thread_small h t
  change low32 (u t.1.val * u 64 + u t.2.val) = _
  rw [← UInt64.ofNat_mul,← UInt64.ofNat_add,low32_ofNat (by unfold thread at this; omega)]
  rfl

theorem warpWord (h : Bounded p) (t : Id p) :
    shrw 32 (u (thread t)) (UInt64.ofNat 5) = u (warp t) := by
  have := thread_small h t
  rw [shrw,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  change u (thread t >>> 5) = _
  rw [Nat.shiftRight_eq_div_pow]
  rfl

theorem scaledWord (h : Bounded p) (t : Id p) :
    shl32 (u (warp t)) (UInt64.ofNat 7) = u (warp t*128) := by
  have := warp_small h t
  rw [shl32,toNat_ofNat_lt (by omega)]
  change u (warp t <<< 7 % 2^32) = _
  rw [Nat.shiftLeft_eq,Nat.mod_eq_of_lt (by omega)]

theorem guardWord (h : Bounded p) (t : Id p) :
    (if (UInt64.ofNat 171007).toNat % 2^32 < (u (warp t*128)).toNat % 2^32 then (1 : UInt64)
      else 0) = if Active t then 0 else 1 := by
  have := warp_small h t
  rw [toNat_ofNat_lt (show warp t*128 < 2^64 by omega),
    Nat.mod_eq_of_lt (show warp t*128 < 2^32 by omega)]
  change (if 171007 < warp t*128 then (1 : UInt64) else 0) = _
  by_cases a : Active t
  · rw [ite_eq_left a,ite_eq_right (by unfold Active at a; omega)]
  · rw [ite_eq_right a,ite_eq_left (by unfold Active at a; omega)]

/-- Instructions 0 to 11, up to the guard. -/
theorem boot (h : Bounded p) (ro : ∀ n i, R (.byte n none i)) (t : Id p) :
    ∃ z, Lane (machine p) t R (machine p).init N ((machine p).env t).start z blank ∧
      Abs z 12 (guarded t) := by
  have hw := warpWord h t
  have hg := guardWord h t
  rw [← scaledWord h t,← hw,← threadWord h t] at hg
  rw [← threadWord h t] at hw
  have hs := scaledWord h t
  rw [← hw] at hs
  exact straight (R := R) (N := N) (start (h.blocks.trans (by decide)) t) (code t) (window t) 12
    [u p.coins.addr,u p.draw.addr] (guarded t) rfl
    ⟨readCoins h ro t,readDraw h ro t,congrArg some hg,rfl,rfl,congrArg some (laneWord t),
      congrArg some hw,congrArg some hs,trivial⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Entry

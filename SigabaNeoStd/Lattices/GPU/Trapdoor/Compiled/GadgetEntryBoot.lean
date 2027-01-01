import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetEntryLayout
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordSteps

/-!
# Instructions 0 to 11 of `gadget_kernel`

Instructions 0 to 3 load the proposal, target, coin and output pointers. The
workspace pointer is not read here. Instructions 4 to 10 copy two pointers,
form the global thread index and compare it with 8191. The guard at
instruction 11 sends every thread from 8192 on to the final `exit` at
instruction 132 without touching memory.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Entry
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {p : Params} {R : WriteSet} {N : Mem}

/-- Pointer arguments that fit a native register, on at most `2^24` blocks. -/
structure Bounded (p : Params) : Prop where
  base : p.base < 2^32
  width : 1 ≤ p.width ∧ p.width ≤ 60
  blocks : p.blocks ≤ 2^24
  draw : p.draw.addr < 2^64
  target : p.target.addr < 2^64
  coins : p.coins.addr < 2^64
  out : p.out.addr < 2^64

/-- Registers that every lane holds from the guard on: the three special
registers, the target, coin, output and proposal pointers, the copy of
`tid.x` and the global thread index. -/
def frame (t : Id p) : SymRegs :=
  [(0,64),(1,u t.1.val),(2,u t.2.val),(4,u p.target.addr),(5,u p.coins.addr),(7,u p.out.addr),
    (8,u p.draw.addr),(11,u t.2.val),(12,u (thread t))]

def guarded (t : Id p) : SymRegs := (13,if Active t then 0 else 1)::frame t

set_option maxRecDepth 100000 in
theorem exit_code {p : Params} : (kernel p.base p.width).body[132]? = some (none,.exit) := rfl

private abbrev name (i : String) :=
  "_ZN6sigaba4mp1213gadget_kernelEPKNS0_8ProposalEPKjPKmPNS0_4WorkEPNS0_6OutputE_param_" ++ i

private def depots : List Var :=
  [⟨"__local_depot1",.local,1572864,144,4,[]⟩]

theorem readDraw (h : Bounded p) (ro : ∀ n i, R (.byte n none i)) (t : Id p) :
    NativeParam 64 p.blocks 1 1 (kernel p.base p.width) p.args p.heap t R 262144 p.draw.addr :=
  arg0 (a := p.draw) (n₁ := name "0")
    (rest := param (name "1") 1 :: param (name "2") 2 :: param (name "3") 3 ::
      param (name "4") 4 :: depots) t h.draw ro rfl rfl

theorem readTarget (h : Bounded p) (ro : ∀ n i, R (.byte n none i)) (t : Id p) :
    NativeParam 64 p.blocks 1 1 (kernel p.base p.width) p.args p.heap t R 524288 p.target.addr :=
  arg1 (a := p.target) (n₁ := name "0") (n₂ := name "1")
    (rest := param (name "2") 2 :: param (name "3") 3 :: param (name "4") 4 :: depots)
    t h.target ro rfl rfl

theorem readCoins (h : Bounded p) (ro : ∀ n i, R (.byte n none i)) (t : Id p) :
    NativeParam 64 p.blocks 1 1 (kernel p.base p.width) p.args p.heap t R 786432 p.coins.addr :=
  arg2 (a := p.coins) (n₁ := name "0") (n₂ := name "1") (n₃ := name "2")
    (rest := param (name "3") 3 :: param (name "4") 4 :: depots) t h.coins ro rfl rfl

/-- The parameter load of the workspace pointer. -/
theorem readWork (work : p.work.addr < 2^64) (ro : ∀ n i, R (.byte n none i)) (t : Id p) :
    NativeParam 64 p.blocks 1 1 (kernel p.base p.width) p.args p.heap t R 1048576 p.work.addr := by
  have hd : ((kernel p.base p.width).vars 0).vars = param (name "0") 0 :: param (name "1") 1 ::
      param (name "2") 2 :: param (name "3") 3 :: param (name "4") 4 :: depots := rfl
  refine pointer (a := p.work) (name := name "3") t work ro rfl ?_
  intro j al hj hp hj'
  unfold Vars.locate
  rw [hd]
  simp [param,depots,hp,hj',
    show ¬1048576+j < 262144+8 by omega,
    show ¬1048576+j < 524288+8 by omega,
    show ¬1048576+j < 786432+8 by omega,
    show 1048576+j < 1048576+8 by omega]

theorem readOut (h : Bounded p) (ro : ∀ n i, R (.byte n none i)) (t : Id p) :
    NativeParam 64 p.blocks 1 1 (kernel p.base p.width) p.args p.heap t R 1310720 p.out.addr := by
  have hd : ((kernel p.base p.width).vars 0).vars = param (name "0") 0 :: param (name "1") 1 ::
      param (name "2") 2 :: param (name "3") 3 :: param (name "4") 4 :: depots := rfl
  refine pointer (a := p.out) (name := name "4") t h.out ro rfl ?_
  intro j al hj hp hj'
  unfold Vars.locate
  rw [hd]
  simp [param,depots,hp,hj',
    show ¬1310720+j < 262144+8 by omega,
    show ¬1310720+j < 524288+8 by omega,
    show ¬1310720+j < 786432+8 by omega,
    show ¬1310720+j < 1048576+8 by omega,
    show 1310720+j < 1310720+8 by omega]

/-- Evaluate one symbolic ALU instruction of the decoded sampler. -/
theorem alu {t : Id p} {R : WriteSet} {M N : Mem} {s : Thread} {ρ : SymRegs} {pc : ℕ}
    {o : AluOp} {dst : ℕ} {as : List (Src ℕ)} {xs : List UInt64} {w : UInt64}
    (hi : (kernel p.base p.width).body[pc]? = some (none,.alu o dst as))
    (operands : sources ρ as = some xs) (hv : eval o xs = some w) (hs : Abs s pc ρ) :
    ∃ a, Lane (machine p) t R M N s a blank ∧ Abs a (pc+1) ((dst,w)::ρ) := by
  have hc : ((machine p).env t).code[s.pc]? = some (none,.alu o dst as) := by
    rw [Entry.code t,hs.2.1]
    exact hi
  obtain ⟨val,unspec,arity⟩ := eval_ok hv
  obtain ⟨vals,len⟩ := sources_ok (P := machine p) (t := t) hs (Entry.window t) operands
  have step := ptx_step_alu hs.1 hc (len.trans arity) vals unspec
  rw [val] at step
  exact ⟨_,Lane.pure (fun sc => by cases sc <;> simp [reached,hc]) step,hs.set dst w⟩

theorem thread_small (h : Bounded p) (t : Id p) : thread t < 2^30 := by
  have := thread_lt t
  have := h.blocks
  omega

theorem threadWord (h : Bounded p) (t : Id p) :
    low32 (u t.1.val * 64 + u t.2.val) = u (thread t) := by
  have := thread_small h t
  change low32 (u t.1.val * u 64 + u t.2.val) = _
  rw [← UInt64.ofNat_mul,← UInt64.ofNat_add,low32_ofNat (by unfold thread at this; omega)]
  rfl

theorem guardWord (h : Bounded p) (t : Id p) :
    (if (UInt64.ofNat 8191).toNat % 2^32 < (u (thread t)).toNat % 2^32 then (1 : UInt64)
      else 0) = if Active t then 0 else 1 := by
  have := thread_small h t
  rw [toNat_ofNat_lt (show thread t < 2^64 by omega),
    Nat.mod_eq_of_lt (show thread t < 2^32 by omega)]
  change (if 8191 < thread t then (1 : UInt64) else 0) = _
  by_cases a : Active t
  · rw [ite_eq_left a,ite_eq_right (by rw [active_iff] at a; omega)]
  · rw [ite_eq_right a,ite_eq_left (by rw [active_iff] at a; omega)]

/-- Instructions 0 to 10, up to the guard. -/
theorem boot (h : Bounded p) (ro : ∀ n i, R (.byte n none i)) (t : Id p) :
    ∃ z, Lane (machine p) t R (machine p).init N ((machine p).env t).start z blank ∧
      Abs z 11 (guarded t) := by
  have hg := guardWord h t
  rw [← threadWord h t] at hg
  exact straight (R := R) (N := N) (start (h.blocks.trans (by decide)) t) (code t) (window t) 11
    [u p.draw.addr,u p.target.addr,u p.coins.addr,u p.out.addr] (guarded t) rfl
    ⟨readDraw h ro t,readTarget h ro t,readCoins h ro t,readOut h ro t,congrArg some hg,rfl,rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,congrArg some (threadWord h t),trivial⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Entry

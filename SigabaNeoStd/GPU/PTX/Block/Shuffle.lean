import SigabaNeoStd.GPU.PTX.Block.WarpRegs

namespace PtxSym.Block.Warp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! Shuffle and vote instructions from the same register snapshot. -/

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

def send (pc : ℕ) (x : Value) : Offers := fun k => some ⟨pc,x k⟩

theorem send.ok (x : Value) (s : Thread) {pc : ℕ} (hp : s.pc = pc) : MeetOk s (send pc x) = true := by
  simp [MeetOk,Offers.all,send,hp]

def payload (x : Value) : Value := fun k => x k % 2^32

def select (md : ShflMode) (b c : Value) (k : Fin 32) := shflSrc md k (b k) (c k)

def shuffled (md : ShflMode) (x b c : Value) : Value :=
  fun k => payload x ⟨(select md b c k).1 % 32,Nat.mod_lt _ (by decide)⟩

def valid (md : ShflMode) (b c : Value) : Value := fun k => if (select md b c k).2 then 1 else 0

variable {e : Env Reg Loc} {s : Thread} {pc : ℕ} {ρ : Bank}
  {d p a b c m : Reg} {md : ShflMode} {x bv cv mask : Value}

theorem shuffle (h : Holds e s pc ρ)
    (hc : e.code[pc]? = some (none,.shfl md d p (.reg a) (.reg b) (.reg c) (.reg m)))
    (hx : find ρ a = some x) (hb : find ρ b = some bv)
    (hv : find ρ c = some cv) (hm : find ρ m = some mask) (hf : mask e.lane % 2^32 = full) :
    ∃ z, Exchange .warp e s (send pc (payload x)) z ∧ Holds e z (pc+1)
      ((p,valid md bv cv)::(d,shuffled md x bv cv)::ρ) := by
  have hz := ((h.set d (shuffled md x bv cv)).set p (valid md bv cv)).resume
  refine ⟨_,⟨h.safe,?_,fun _ h => (h trivial).elim,?_,?_⟩,hz⟩
  · rw [reached,h.line,hc]
    simp only [TState.val,h.get _ _ hm,Option.map_some]
    exact congrArg some hf
  · simp [offered,h.line,hc,TState.val,h.get _ _ hx,send,payload]
  · have ok := send.ok (payload x) s h.line
    simp only [exchangeStep,fullStep,h.line,hc,Lachesis.step,Instr.step,h.safe,Guard.eval,TState.val,
      h.get _ _ hx,h.get _ _ hb,h.get _ _ hv]
    change mask e.lane % 4294967296 = full at hf
    simp [meetStep,Instr.mask,TState.val,h.get _ _ hm,hf,ok]
    rfl

def predicate (x : Value) (neg : Bool) : Value := fun k => if ((x k != 0) != neg) then 1 else 0

theorem vote {mode : VoteMode} {neg : Bool}
    (h : Holds e s pc ρ) (hc : e.code[pc]? = some (none,.vote mode d (.reg a) neg (.reg m)))
    (hx : find ρ a = some x) (hm : find ρ m = some mask) (hf : mask e.lane % 2^32 = full) :
    let o := send pc (predicate x neg)
    ∃ z, Exchange .warp e s o z ∧ Holds e z (pc+1) ((d,fun _ => voteOf mode o)::ρ) := by
  intro o
  have hz := (h.set d (fun _ => voteOf mode o)).resume
  refine ⟨_,⟨h.safe,?_,fun _ h => (h trivial).elim,?_,?_⟩,hz⟩
  · rw [reached,h.line,hc]
    simp only [TState.val,h.get _ _ hm,Option.map_some]
    exact congrArg some hf
  · simp [offered,h.line,hc,TState.val,h.get _ _ hx,o,send,predicate]
  · have ok : MeetOk s o = true := send.ok _ _ h.line
    simp only [exchangeStep,fullStep,h.line,hc,Lachesis.step,Instr.step,h.safe,Guard.eval,TState.val,h.get _ _ hx]
    change mask e.lane % 4294967296 = full at hf
    simp [meetStep,Instr.mask,TState.val,h.get _ _ hm,hf,ok]
    rfl

end PtxSym.Block.Warp

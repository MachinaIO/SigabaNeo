import SigabaNeoStd.Circuit.Bridge.Action

/-! Shift the newest output bit into a bounded register on a write.
A halted machine keeps all registers unchanged, including the output. -/
namespace SigabaNeo.Fixed.Simulation
open SigabaNeo.Circuit.Direct Block
set_option autoImplicit false
set_option maxHeartbeats 600000
open Turing MultiTapeTM Feature
noncomputable section
variable {k n m T : Nat} {Q : Type} {bs : List Bool} {c : Cfg k Bool Q bs} {x : Bus}

variable [Fintype Q] [DecidableEq Q]

def writeOutput (tm : MultiTapeTM k Bool Q) (n T m : Nat) :=
  let old := wire (actions k Q + regs k n T Q)
  let shifted := pair 1 (emits tm (·.getD false)) old
  seq (pair 1 (emits tm Option.isSome) (pair m shifted old)) (mux m)

theorem write_correct (tm : MultiTapeTM k Bool Q) (h : WithInput n T m x c)
    (i : Nat) (hi : i<m) :
    (writeOutput tm n T m).run (ready k n T m Q x) i =
      stream (tm.step c).output.reverse i := by
  have old (j : Nat) (hj : j<m) :
      (wire (actions k Q+regs k n T Q)).run (ready k n T m Q x) j =
        stream c.output.reverse j := by
    rw [wire_at,Nat.add_assoc,ready,append_right,h.emitted j hj]
  rw [writeOutput,seq_run,mux_bit _ _ hi,pair_run,pair_run,append_left (by decide : 0<1),
    emits_bit tm h Option.isSome rfl,append_right,Nat.add_assoc,append_right,
    append_left hi,append_right,old i hi,output_step]
  cases he : emitted tm c with
  | none => simp
  | some b =>
    change (if true then _ else _) = _
    rw [ite_eq_left rfl,pair_run]
    cases i with
    | zero =>
      rw [append_left (by decide : 0<1),emits_bit tm h (·.getD false) rfl,he]
      simp [stream,List.getD]
    | succ i =>
      rw [Nat.add_comm i 1,append_right,old _ (by omega)]
      simp [stream,List.getD,add_comm 1 i]

def cycle (tm : MultiTapeTM k Bool Q) (n T m : Nat) :=
  Block.bind (actions k Q) (enabled k n T m Q)
    (bank (basic n T) (calculate tm n T) (writeOutput tm n T m))

theorem cycle_correct (tm : MultiTapeTM k Bool Q) (h : WithInput n T m x c) :
    Encodes n T m ((cycle tm n T m).run x) (tm.step c) := by
  rw [cycle,bind_run]
  constructor
  · intro φ hφ
    rw [bank_at _ _ _ _ _ hφ]
    exact calculate_iff tm h hφ
  · intro i hi
    rw [regs,bank_tail]
    exact write_correct tm h i hi

def initial (tm : MultiTapeTM k Bool Q) (n T : Nat) :=
  bank (basic n T) (fun φ => lit (decide (φ.Holds (tm.initCfg [])))) (constant 0)

theorem initial_correct (tm : MultiTapeTM k Bool Q) (n T m : Nat) (bs : List Bool) (x : Bus) :
    Encodes n T m ((initial tm n T).run x) (tm.initCfg bs) := by
  constructor
  · intro φ hφ
    rw [initial,bank_at _ _ _ _ _ hφ,lit_bit,decide_eq_true_eq]
    rcases mem_basic.mp hφ with ⟨q,rfl⟩ | ⟨j,_,rfl⟩ | ⟨i,z,_,rfl⟩ | ⟨i,z,s,_,rfl⟩ | ⟨o,rfl⟩ <;>
      simp
  · intro i _
    rw [initial,regs,bank_tail,constant_run]
    simp [stream,List.getD]

end

end SigabaNeo.Fixed.Simulation

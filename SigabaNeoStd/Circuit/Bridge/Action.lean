import SigabaNeoStd.Circuit.Bridge.Read

/-! Evaluate the machine's local transition equations. Every enabled instruction
is computed once and shared across the registers and output logic. -/
namespace SigabaNeo.Fixed.Simulation
open SigabaNeo.Circuit.Direct Block
set_option autoImplicit false
set_option maxHeartbeats 600000
open Turing MultiTapeTM Feature
noncomputable section
variable {k n m T : Nat} {Q : Type} {bs : List Bool} {c : Cfg k Bool Q bs} {x : Bus}


variable [Fintype Q] [DecidableEq Q]

def actions (k : Nat) (Q : Type) [Fintype Q] := (situations : List (Situation k Q)).length

def enabled (k n T m : Nat) (Q : Type) [Fintype Q] [DecidableEq Q] :=
  bank (situations : List (Situation k Q)) (situation n T m) (constant 0)

def ready (k n T m : Nat) (Q : Type) [Fintype Q] [DecidableEq Q] (x : Bus) :=
  append (actions k Q) ((enabled k n T m Q).run x) x

theorem ready_at (h : WithInput n T m x c) (y : Situation k Q) :
    ready k n T m Q x (situations.idxOf y) ↔ (sit y).Holds c := by
  have hy := mem_situations y
  rw [ready,actions,append_left (List.idxOf_lt_length_iff.mpr hy),enabled,bank_at _ _ _ _ _ hy]
  exact situation_iff h y

def flag (n T : Nat) : Feature k Q → Block
  | .sit y => wire (situations.idxOf y)
  | φ => wire (actions k Q + (basic n T).idxOf φ)

theorem flag_basic (h : WithInput n T m x c) (φ : Feature k Q) (hφ : φ ∈ basic n T) :
    (flag n T φ).run (ready k n T m Q x) 0 ↔ φ.Holds c := by
  have he := h.basicAt φ hφ
  rcases mem_basic.mp hφ with ⟨q,rfl⟩ | ⟨j,_,rfl⟩ | ⟨i,z,_,rfl⟩ | ⟨i,z,s,_,rfl⟩ | ⟨o,rfl⟩ <;>
    simp only [flag,wire_at,Nat.add_zero,ready,append_right,he]

def calculate (tm : MultiTapeTM k Bool Q) (n T : Nat) (φ : Feature k Q) :=
  someOf (stepTerms tm n T φ) fun term => each term fun l => polarity l.2 (flag n T l.1)

theorem calculate_iff (tm : MultiTapeTM k Bool Q) (h : WithInput n T m x c)
    {φ : Feature k Q} (hφ : φ ∈ basic n T) :
    (calculate tm n T φ).run (ready k n T m Q x) 0 ↔ φ.Holds (tm.step c) := by
  rw [calculate,someOf_iff,holds_step_iff_exists_stepTerms tm h.length h.bounds hφ]
  apply exists_congr
  intro term
  apply and_congr_right
  intro hc
  rw [each_iff,Term.Holds]
  apply forall_congr'
  intro l
  apply forall_congr'
  intro hl
  rw [polarity_iff]
  refine iff_congr ?_ Iff.rfl
  rcases mem_basic_of_mem_stepTerms tm hφ hc hl with hm | ⟨y,rfl⟩
  · exact flag_basic h _ hm
  · rw [flag,wire_at,Nat.add_zero]
    exact ready_at h y

def emitted (tm : MultiTapeTM k Bool Q) {bs : List Bool} (c : Cfg k Bool Q bs) : Option Bool :=
  c.state.bind fun q => (tm.tr q c.inputSymbol c.workTapeSymbols).output

omit [Fintype Q] [DecidableEq Q] in
theorem output_step (tm : MultiTapeTM k Bool Q) (c : Cfg k Bool Q bs) :
    (tm.step c).output = c.output ++ (emitted tm c).toList := by
  cases hc : c.state with
  | some q => rw [tm.step_of_state hc,Action.apply_output,emitted,hc];rfl
  | none => rw [tm.step_of_halt hc,emitted,hc];simp

def emits (tm : MultiTapeTM k Bool Q) (test : Option Bool → Bool) :=
  someOf ((situations : List (Situation k Q)).filter fun y => test (tm.actionOf y).output)
    fun y => wire (situations.idxOf y)

theorem emits_bit (tm : MultiTapeTM k Bool Q) (h : WithInput n T m x c)
    (test : Option Bool → Bool) (h0 : test none = false) :
    (emits tm test).run (ready k n T m Q x) 0 = test (emitted tm c) := by
  apply Bool.eq_iff_iff.mpr
  simp only [emits,someOf_iff,List.mem_filter,mem_situations,true_and,wire_at,Nat.add_zero,
    ready_at h,emitted]
  cases hc : c.state with
  | some q => simp [holds_sit_iff_eq hc,Cfg.situation,actionOf]
  | none => simp [not_holds_sit hc,h0]

end

end SigabaNeo.Fixed.Simulation

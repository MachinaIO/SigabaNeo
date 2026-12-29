import SigabaNeoStd.Circuit.Bridge.Step
import SigabaNeoStd.Circuit.Direct.Arrays

/-! Unroll the public clock with a single shared state per time step.
The final permutation restores the original emission order. -/
namespace SigabaNeo.Fixed.Simulation
open SigabaNeo.Circuit.Direct Block
set_option autoImplicit false
set_option maxHeartbeats 600000
open Turing MultiTapeTM Feature
noncomputable section
variable {k n m T : Nat} {Q : Type} {bs : List Bool} {c : Cfg k Bool Q bs} {x : Bus}

variable [Fintype Q] [DecidableEq Q]

theorem Encodes.attach {y : Bus} (h : Encodes n T m y c) (hl : bs.length=n)
    (hx : ∀ i < n, x i = stream bs i) (hb : ∀ i, |c.workTapePos i| ≤ (T : ℤ)) :
    WithInput n T m (append (regs k n T Q+m) y (Pin.read x ∘ pins 0)) c := by
  refine ⟨⟨?_,?_⟩,hl,?_,hb⟩
  · intro φ hφ
    have hi : (basic n T).idxOf φ < regs k n T Q := List.idxOf_lt_length_iff.mpr hφ
    rw [append_left (Nat.lt_of_lt_of_le hi (Nat.le_add_right _ _))]
    exact h.basicAt φ hφ
  · intro i hi
    rw [append_left (Nat.add_lt_add_left hi _),h.emitted i hi]
  · intro i hi
    simp only [append_right,pin_read,Nat.zero_add,hx i hi]

def compute (tm : MultiTapeTM k Bool Q) (n T m : Nat) :=
  fold T (regs k n T Q+m) (initial tm n T) (fun _ => pins 0) (cycle tm n T m)

theorem compute_correct (tm : MultiTapeTM k Bool Q) (T m : Nat) (hl : bs.length=n)
    (hx : ∀ i < n, x i = stream bs i) :
    Encodes n T m ((compute tm n T m).run x) (tm.runFrom (tm.initCfg bs) T) := by
  apply fold_invariant T _ (initial tm n T) _ (cycle tm n T m) x
    (fun t y => Encodes n T m y (tm.runFrom (tm.initCfg bs) t))
  · exact initial_correct tm n T m bs x
  intro j hj y hy
  rw [runFrom_succ]
  apply cycle_correct tm
  exact hy.attach hl hx (fun i => (abs_workTapePos_runFrom_le _ j i).trans (by omega))

def simulate (tm : MultiTapeTM k Bool Q) (n T m : Nat) :=
  seq (compute tm n T m) (wires fun i => .input (regs k n T Q + (m-1-i)))

theorem simulate_correct (tm : MultiTapeTM k Bool Q) {out : List Bool} {S : Nat}
    (hc : tm.ComputesInTimeAndSpace bs out T S)
    (hl : bs.length=n) (ho : out.length=m) (hx : ∀ i < n, x i = stream bs i) :
    ∀ i < m, (simulate tm n T m).run x i = stream out i := by
  intro i hi
  have he := (compute_correct tm T m hl hx).emitted (m-1-i) (by omega)
  rw [(hc.runFrom_of_le le_rfl).2] at he
  rw [simulate,seq_run,wires_run,Function.comp_apply,Pin.read,he]
  have hu : m-1-i < out.reverse.length := by simp [ho];omega
  have hi' : i<out.length := by omega
  simp only [stream,List.getD,List.getElem?_eq_getElem hu,List.getElem?_eq_getElem hi',
    Option.getD_some,List.getElem_reverse]
  congr 1
  omega

theorem initial_free (tm : MultiTapeTM k Bool Q) (n T : Nat) :
    (initial tm n T).work = 0 := by
  unfold initial bank
  induction (basic n T : List (Feature k Q)) with
  | nil => rfl
  | cons φ xs ih =>
    simp only [work,schedule,Schedule.count,lit,List.foldr_cons,List.length_nil,Nat.zero_add] at *
    exact ih

theorem simulate_work (tm : MultiTapeTM k Bool Q) (n T m : Nat) :
    (simulate tm n T m).work = T*(cycle tm n T m).work := by
  have h := initial_free tm n T
  simp only [simulate,compute,work,schedule,Schedule.count,List.length_nil,Nat.add_zero] at *
  rw [h,Nat.zero_add]

end

end SigabaNeo.Fixed.Simulation

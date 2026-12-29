import SigabaNeoStd.Circuit.Bridge.ToCircuit

/-! Bound the size of the unrolled circuit by the clock, interface sizes and
the size of the local transition relation. A term has at most three literals. -/
namespace SigabaNeo.Fixed.Simulation
open SigabaNeo.Circuit.Direct Block Turing MultiTapeTM Feature
set_option autoImplicit false
set_option maxHeartbeats 600000

variable {α : Type} {k n T m b : Nat} {Q : Type}

private theorem work_and (a b : Block) : (band a b).work = a.work+b.work+2 := rfl

private theorem work_or (a b : Block) : (bor a b).work = a.work+b.work+3 := by
  change (a.work+1)+(b.work+1)+1 = _
  omega

private theorem some_bound {ks : List α} {f : α → Block} (h : ∀ i ∈ ks, (f i).work ≤ b) :
    (someOf ks f).work ≤ ks.length * (b+3) := by
  induction ks with
  | nil => exact Nat.zero_le _
  | cons i ks ih =>
    change (bor (f i) (someOf ks f)).work ≤ _
    rw [work_or,List.length_cons,Nat.succ_mul]
    have hu := h i List.mem_cons_self
    have hv := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    omega

private theorem each_bound {ks : List α} {f : α → Block} (h : ∀ i ∈ ks, (f i).work ≤ b) :
    (each ks f).work ≤ ks.length * (b+2) := by
  induction ks with
  | nil => exact Nat.zero_le _
  | cons i ks ih =>
    change (band (f i) (each ks f)).work ≤ _
    rw [work_and,List.length_cons,Nat.succ_mul]
    have hu := h i List.mem_cons_self
    have hv := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    omega

private theorem bank_bound {ks : List α} {f : α → Block} (tail : Block)
    (h : ∀ i ∈ ks, (f i).work ≤ b) :
    (bank ks f tail).work ≤ ks.length * b + tail.work := by
  induction ks with
  | nil => exact Nat.le_add_left _ _
  | cons i ks ih =>
    change (f i).work + (bank ks f tail).work ≤ _
    rw [List.length_cons,Nat.succ_mul]
    have hu := h i List.mem_cons_self
    have hv := ih (fun j hj => h j (List.mem_cons_of_mem _ hj))
    omega

/-- Number of rows in the machine's dense transition table. -/
def rows (states k : Nat) := states * 3^(k+1)

def signals (states k n T : Nat) :=
  (states+1) + (n+2) + k*(2*T+1) + k*(2*T+1)*3 + 4

def testWork (k n T : Nat) := (n+2)*6 + k*((2*T+1)*5 + 2) + 4

def stepBound (states k n T m : Nat) :=
  let r := rows states k
  r * testWork k n T + (signals states k n T * ((4*r+2)*12) + (6*r + m*4))

variable [Fintype Q] [DecidableEq Q]

theorem local_rows (k : Nat) (Q : Type) [Fintype Q] :
    Fintype.card (Situation k Q) = rows (Fintype.card Q) k := by
  simp only [Situation,rows,Fintype.card_prod,Fintype.card_option,Fintype.card_bool,
    Fintype.card_fun,Fintype.card_fin,pow_succ]
  rw [Nat.mul_comm (3^k)]

private theorem situation_bound (y : Situation k Q) (n T m : Nat) :
    (situation n T m y).work ≤ testWork k n T := by
  have hi : (inputIs k n T m Q y.2.1).work ≤ (n+2)*6 := by
    apply (some_bound (ks:=List.range (n+2)) (b:=3) (f:=fun j =>
        band (atReg n T (.inPos j : Feature k Q))
          (matchInput (regs k n T Q+m) n j y.2.1)) ?_).trans
    · rw [List.length_range]
    · intro i _
      rw [work_and]
      unfold matchInput
      split
      · exact Nat.le_succ _
      · cases y.2.1 with
        | none => exact Nat.le_succ _
        | some b => cases b <;> first | exact le_rfl | exact Nat.le_succ _
  have hw (i : Fin k) : (workIs n T Q i (y.2.2 i)).work ≤ (2*T+1)*5 := by
    unfold workIs
    apply le_trans (some_bound (b:=2) (fun _ _ => le_rfl))
    rw [length_windowList]
  have he := each_bound (ks:=List.finRange k) (f:=fun i => workIs n T Q i (y.2.2 i)) (fun i _ => hw i)
  rw [List.length_finRange] at he
  rw [situation,work_and,work_and]
  change 0+(_+_+2)+2 ≤ _
  unfold testWork
  omega

private theorem calculate_bound (tm : MultiTapeTM k Bool Q) (n T : Nat) (φ : Feature k Q) :
    (calculate tm n T φ).work ≤ (4*Fintype.card (Situation k Q)+2)*12 := by
  unfold calculate
  apply le_trans (some_bound (b:=9) ?_)
  · exact Nat.mul_le_mul_right _ (length_stepTerms_le tm φ)
  intro a ha
  apply le_trans (each_bound (b:=1) ?_)
  · exact Nat.mul_le_mul_right _ (length_le_three_of_mem_stepTerms tm ha)
  intro l _
  rcases l with ⟨φ,b⟩
  cases b <;> cases φ <;> first | exact le_rfl | exact Nat.zero_le _

private theorem emit_bound (tm : MultiTapeTM k Bool Q) (f : Option Bool → Bool) :
    (emits tm f).work ≤ Fintype.card (Situation k Q)*3 := by
  unfold emits
  apply le_trans (some_bound (b:=0) (fun _ _ => le_rfl))
  exact Nat.mul_le_mul_right _ (List.length_filter_le _ _ |>.trans_eq length_situations)

theorem cycle_bound (tm : MultiTapeTM k Bool Q) (n T m : Nat) :
    (cycle tm n T m).work ≤ stepBound (Fintype.card Q) k n T m := by
  have hr := bank_bound (ks:=situations) (f:=situation n T m (k:=k) (Q:=Q))
    (constant 0) (fun y _ => situation_bound y _ _ _)
  have hb := bank_bound (ks:=basic n T) (f:=calculate tm n T)
    (writeOutput tm n T m) (fun φ _ => calculate_bound tm n T φ)
  have hu := emit_bound tm Option.isSome
  have hv := emit_bound tm (·.getD false)
  dsimp only [stepBound,signals]
  rw [← local_rows]
  rw [length_situations] at hr
  rw [length_basic] at hb
  change (enabled k n T m Q).work + 0 + (bank (basic n T) (calculate tm n T)
    (writeOutput tm n T m)).work ≤ _
  apply Nat.add_le_add hr
  apply hb.trans
  apply Nat.add_le_add_left
  change (emits tm Option.isSome).work+((emits tm (·.getD false)).work+0+0)+m*4 ≤ _
  omega

end SigabaNeo.Fixed.Simulation

namespace SigabaNeo.Fixed.Machine
open Simulation

/-- The bound depends on the local transition table and public lengths,
independently of the number of possible input and random strings. -/
theorem compiled_work_le {Γ Δ : List Ty} (m : Machine Γ Δ) :
    m.compiled.work ≤ m.time * stepBound (Nat.card m.State) m.tapes
      (total Γ+m.coins) m.time (total Δ) := by
  let _ := m.finite
  let _ := Fintype.ofFinite m.State
  let _ := Classical.typeDecidableEq m.State
  rw [compiled_work,Nat.card_eq_fintype_card]
  exact Nat.mul_le_mul_left _ (cycle_bound _ _ _ _)

end SigabaNeo.Fixed.Machine

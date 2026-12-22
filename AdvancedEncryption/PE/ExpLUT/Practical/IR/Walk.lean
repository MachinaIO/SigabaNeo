import PE.ExpLUT.Practical.IR.Branches

/-! A bounded write-once table with a prefix-indexed read interface. -/
namespace ExpLUTIR
set_option autoImplicit false


namespace Micro
variable {S : Type} {L : S → S → Type} {V : S → Type}

/-- Total kernels have no aborting transition. -/
def Chain.compute (impl : {i j : S} → L i j → V i → V j)
    {i j : S} : Chain L i j → V i → V j
  | .stop, x => x
  | .step cmd rest, x => rest.compute impl (impl cmd x)

variable {A B C : Type}

/-- A later sweep may use a cache indexed by the current node,
while its mutable row can refer only to earlier nodes. -/
abbrev Sweep (n : Nat) (A : Type) := (i : Fin n) → (Fin i.val → A) → A

def sweep {n : Nat} (step : Sweep n A) : (k : Nat) → k ≤ n → Fin k → A
  | 0, _ => Fin.elim0
  | k+1, h =>
    let m := sweep step k (Nat.le_of_succ_le h)
    let x := step ⟨k,h⟩ m
    fun j => if e : j.val < k then m ⟨j.val,e⟩ else x

def materialize {n : Nat} (step : Sweep n A) := sweep step n (Nat.le_refl _)

def earlier {n : Nat} (m : Fin n → A) (i : Fin n) (j : Fin i.val) : A :=
  m ⟨j.val,Nat.lt_trans j.isLt i.isLt⟩

theorem current {n : Nat} (step : Sweep n A) (i : Fin n) :
    materialize step i = step i (earlier (materialize step) i) := by
  have aux (k : Nat) (h : k ≤ n) (j : Fin k) :
      sweep step k h j = step ⟨j.val,Nat.lt_of_lt_of_le j.isLt h⟩ (earlier (sweep step k h) j) := by
    induction k with
    | zero => exact Fin.elim0 j
    | succ k ih =>
      by_cases hj : j.val < k
      · rw [sweep]
        dsimp only
        rw [dite_eq_left hj, ih _ ⟨j.val,hj⟩]
        apply congrArg (step _)
        funext l
        simp only [earlier,dite_eq_left (Nat.lt_trans l.isLt hj)]
      · have ej : j.val = k := by omega
        obtain ⟨j,jh⟩ := j
        dsimp only at ej
        subst j
        simp only [sweep,Nat.lt_irrefl,dite_false]
        apply congrArg (step _)
        funext l
        simp only [earlier,dite_eq_left l.isLt]
  exact aux n (Nat.le_refl _) i

/-- A cached pass is exact when the local consumer agrees whenever
all earlier cells agree. -/
theorem sound {n : Nat} (step : Sweep n A) (value : Fin n → A)
    (h : ∀ i, step i (earlier value i) = value i) :
    materialize step = value := by
  have aux (k : Nat) (hk : k ≤ n) (i : Fin k) :
      sweep step k hk i = value ⟨i.val,Nat.lt_of_lt_of_le i.isLt hk⟩ := by
    induction k with
    | zero => exact Fin.elim0 i
    | succ k ih =>
      rw [sweep]
      dsimp only
      split
      · exact ih _ _
      · have q : i.val = k := by omega
        have eq : sweep step k (Nat.le_of_succ_le hk) = earlier value ⟨k,hk⟩ :=
          funext (ih _)
        rw [eq,h]
        exact congrArg value (Fin.ext q.symm)
  exact funext (aux n (Nat.le_refl _))

def sweepOf (ops : Branches A) (spec : (i : Nat) → Edge i) (n : Nat) : Sweep n A :=
  fun i m => (spec i.val).eval ops m

theorem materialize_eq (ops : Branches A) (spec : (i : Nat) → Edge i) (n : Nat) :
    materialize (sweepOf ops spec n) = fill ops spec n := by
  have aux (k : Nat) (h : k ≤ n) :
      sweep (sweepOf ops spec n) k h = fill ops spec k := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [sweep,ih,fill]
      rfl
  exact aux n (Nat.le_refl _)

end Micro

end ExpLUTIR

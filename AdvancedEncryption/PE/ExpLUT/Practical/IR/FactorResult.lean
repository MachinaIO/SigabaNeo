import PE.ExpLUT.Practical.IR.Rescale

/-! The complete flat factor and slot computations, including all success conditions and every final matrix coordinate. -/
namespace ExpLUT.LDL

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

set_option linter.unusedSimpArgs true

def Success (n : Nat) (x : Square) :=
  Complete n x ∧ ∀ k < n, ScaleOK n k (pivots x n)

def resultMatrix (n : Nat) (x : Square) := scaledAt (pivots x n)

variable {a : Matrix} {n i j k : Nat} {x : Square}

theorem start_scale (h : Stores n a x) : Frontier n x 0 0 a := by
  constructor
  · intro r hr t ht; rw [h r hr t ht,ite_eq_right (by omega)]
  · intros; omega

/-- The flag is characterized in both directions. No success or
invertibility hypothesis is needed to run the program. -/
theorem physical_factor (h : Stores n a x) :
    Reaches (Success n x) (fun m => ∀ i < n, ∀ j < n, m (i*n+j) = resultMatrix n x i j)
      (factorSpec n a) := by
  have e := physical_ldl h
  have s := scan (rescale n) (fun k => ScaleOK n k (pivots x n))
    (fun k => Frontier n (pivots x n) k 0) n 0 (ldlSpec n a)
    (fun ok => start_scale (e.result ok)) (fun i _ hi _ h => scale_sweep (by omega) h)
  rw [Nat.zero_add] at s
  refine s.weaken ?_ ?_
  · rw [e.status]
    exact ⟨fun q => ⟨q.1,fun i hi => q.2 i (Nat.zero_le _) hi⟩,
      fun q => ⟨q.1,fun i _ => q.2 i⟩⟩
  · intro m z i hi j hj
    rcases Nat.lt_or_ge i j with lt|ge
    · rw [z.upper i hi j lt hj (Or.inl hi),resultMatrix,scaledAt,ite_eq_left lt]
    · exact (z.lower i hi j ge).trans (ite_eq_left (Or.inl hj))

theorem compiled_result {p : ExpLUTIR.Micro.Elimination n} (h : Stores n a x) :
    Reaches (Success n x) (fun m => ∀ i < n, ∀ j < n, m (i*n+j) = resultMatrix n x i j)
      (value (compile p a)) := by
  rw [compile_value]
  exact physical_factor h

def gramMatrix (s : Slot) (i j : Nat) :=
  value (s.entry (value s.forward) i j)

theorem slot_stores (s : Slot) (init : Matrix) :
    Stores s.rows (value (s.matrix (value s.forward) init)) (gramMatrix s) := by
  intro i hi j hj
  rw [s.matrix_value _ _ hi (by omega),ite_eq_left hj]
  rfl

theorem slot_result (s : Slot) (init : Matrix) :
    Reaches (Success s.rows (gramMatrix s)) (fun m =>
      ∀ i < s.rows, ∀ j < s.rows, m (i*s.rows+j) = resultMatrix s.rows (gramMatrix s) i j)
      (value (s.program init)).2 := by
  rw [s.result]
  exact physical_factor (slot_stores s init)

theorem slot_publish (s : Slot) (init : Matrix) :
    (s.publish init).isSome ↔ Success s.rows (gramMatrix s) := by
  have e := (slot_result s init).status
  unfold Slot.publish
  cases hp : value (s.program init) with
  | mk t v =>
    rw [hp] at e
    simp only [e,Option.isSome_iff_exists]
    split <;> simp_all

end ExpLUT.LDL

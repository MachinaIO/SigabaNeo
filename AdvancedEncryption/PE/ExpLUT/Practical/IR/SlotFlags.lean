import PE.ExpLUT.Practical.IR.FactorResult

/-! The sticky real Gram diagonal detects all failed Fourier components. No side condition about trap buffer validity is needed. -/
namespace ExpLUT.LDL

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

set_option linter.unusedSimpArgs true


variable {x y : Q}

theorem minus_clear (h : (computeQ .minus x y).bad = false) :
    x.bad = false ∧ y.bad = false :=
  Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp h).1

theorem times_clear (h : (computeQ .times x y).bad = false) :
    x.bad = false ∧ y.bad = false :=
  Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp h).1

theorem plus_clear (h : (computeQ .plus x y).bad = false) :
    x.bad = false ∧ y.bad = false :=
  Bool.or_eq_false_iff.mp (Bool.or_eq_false_iff.mp h).1

theorem initial_clear {n : Nat} {w : Square} (c : Complete n w) (i : Nat) (hi : i < n) :
    (w i i).re.bad = false := by
  have p := (c i hi).positive
  simp only [Q.positive,Bool.and_eq_true,Bool.not_eq_true'] at p
  have d : (pivots w i i i).re.bad = false := p.1.1
  suffices h : ∀ j ≤ i, (pivots w j i i).re.bad = false → (w i i).re.bad = false from h i (Nat.le_refl _) d
  intro j
  induction j with
  | zero => exact fun _ h => h
  | succ j ih =>
    intro hj h
    rw [pivots,afterPivot,ite_eq_right (by omega),ite_eq_left (show j < i from hj)] at h
    simp only [ite_true] at h
    apply ih (by omega)
    simp only [diagonal,rank,correction] at h
    exact (minus_clear h).1

theorem accumulate_clear (f : Nat → Program C) {n : Nat}
    (h : (value (accumulate f n)).re.bad = false) (i : Nat) (hi : i < n) :
    (value (f i)).re.bad = false := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [accumulate,value_seq,value_seq] at h
    obtain ⟨l,r⟩ := plus_clear (x:=(value (accumulate f n)).re) (y:=(value (f n)).re) h
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with lt|eq
    · exact ih l lt
    · exact eq.symm ▸ r

theorem product_clear (u v : C) (h : (value (product u v)).re.bad = false) :
    u.valid := by
  have e := minus_clear (x:=computeQ .times u.re v.re) (y:=computeQ .times u.im v.im) h
  have l := (times_clear (x:=u.re) (y:=v.re) e.1).1
  have r := (times_clear (x:=u.im) (y:=v.im) e.2).1
  simp [C.valid,l,r]

/-- Every diagonal dot product checks the real part of a squared
norm. Its sticky flag observes both components of every operand. -/
theorem forward_clear (s : Slot) (h : Complete s.rows (gramMatrix s))
    (i : Nat) (hi : i < s.rows) (j : Nat) (hj : j < s.cols) :
    (value s.forward (i*s.cols+j)).valid := by
  have d := initial_clear h i hi
  rw [gramMatrix,Slot.entry,value_seq,value_seq] at d
  let g := value (s.dot (value s.forward) i i)
  have e := minus_clear (x:=if i=i then s.diagonal else zero)
    (y:=computeQ .times g.re s.alpha) d
  have good := (times_clear (x:=g.re) (y:=s.alpha) e.2).1
  unfold g Slot.dot at good
  exact product_clear _ _ (accumulate_clear _ good j hj)

end ExpLUT.LDL

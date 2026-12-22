import PE.ExpLUT.Practical.IR.SlotCode

/-! Reusable forward loop rule for scalar memory programs and a row-major byte addressing lemma. -/
namespace ExpLUT.LDL

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

set_option linter.unusedSimpArgs true

abbrev Square := Nat → Nat → C

/-- Only the lower triangle is consumed. In particular, the initial
upper triangle may be arbitrary. -/
def Stores (n : Nat) (a : Matrix) (x : Square) :=
  ∀ i < n, ∀ j ≤ i, a (i*n+j) = x i j

/-- A range invariant with a separate test at the current index. A
failure prevents every later transition, including flag resets. -/
structure Reaches (test : Prop) (post : Matrix → Prop) (r : State) : Prop where
  status : r.ok = true ↔ test
  result : r.ok = true → post r.matrix

variable {a : Matrix} {n i j k : Nat} {x : Square}

theorem Reaches.weaken {t t' : Prop} {P P' : Matrix → Prop} {s : State}
    (r : Reaches t P s) (ht : t ↔ t') (h : ∀ a, P a → P' a) :
    Reaches t' P' s :=
  ⟨r.status.trans ht,fun ok => h _ (r.result ok)⟩

theorem scan (step : Nat → Matrix → State) (ready : Nat → Prop)
    (inv : Nat → Matrix → Prop) (count start : Nat) (s : State)
    (base : s.ok = true → inv start s.matrix)
    (one : ∀ i, start ≤ i → i < start+count → ∀ a, inv i a →
      Reaches (ready i) (inv (i+1)) (step i a)) :
    Reaches (s.ok = true ∧ ∀ i, start ≤ i → i < start+count → ready i)
      (inv (start+count)) (traverse step count start s) := by
  induction count generalizing start s with
  | zero =>
    exact ⟨⟨fun h => ⟨h,fun i lo hi => False.elim (by omega)⟩,And.left⟩,base⟩
  | succ count ih =>
    rw [traverse]
    split
    next ok =>
      have head := one start (by omega) (by omega) _ (base ok)
      have tail := ih (start+1) (step start s.matrix) head.result
        (fun i lo hi => one i (by omega) (by omega))
      rw [show start+count.succ = start+1+count by omega]
      apply tail.weaken _ (fun _ => id)
      rw [head.status]
      constructor
      · rintro ⟨h,t⟩
        refine ⟨ok,fun i lo hi => ?_⟩
        rcases Nat.eq_or_lt_of_le lo with rfl|lt
        · exact h
        · exact t _ lt hi
      · exact fun h => ⟨h.2 _ (Nat.le_refl _) (by omega),fun j lo hi => h.2 j (by omega) hi⟩
    next bad => exact ⟨⟨fun h => False.elim (bad h),And.left⟩,fun h => False.elim (bad h)⟩

theorem scan_from (step : Nat → Matrix → State) (ready : Nat → Prop)
    (inv : Nat → Matrix → Prop) (stop start : Nat) (le : start ≤ stop)
    (s : State) (base : s.ok = true → inv start s.matrix)
    (one : ∀ i, start ≤ i → i < stop → ∀ a, inv i a →
      Reaches (ready i) (inv (i+1)) (step i a)) :
    Reaches (s.ok = true ∧ ∀ i, start ≤ i → i < stop → ready i)
      (inv stop) (traverse step (stop-start) start s) := by
  have r := scan step ready inv (stop-start) start s base
    (fun i lo hi => one i lo (by omega))
  rw [Nat.add_sub_of_le le] at r
  exact r

theorem get_put {r t : Nat} (a : Matrix) (z : C) (lt : j < n) (lt' : t < n) :
    put a (i*n+j) z (r*n+t) = if r = i ∧ t = j then z else a (r*n+t) := by
  have unique : r*n+t = i*n+j ↔ r = i ∧ t = j := by
    constructor
    · intro eq
      have y : t = j := by
        have q := congrArg (· % n) eq
        simpa [Nat.mul_comm _ n,Nat.mul_add_mod,Nat.mod_eq_of_lt lt,Nat.mod_eq_of_lt lt'] using q
      have z := Nat.add_right_cancel (eq.trans (congrArg (i*n+·) y.symm))
      exact ⟨Nat.eq_of_mul_eq_mul_right (by omega) z,y⟩
    · rintro ⟨rfl,rfl⟩; rfl
  simp only [put,unique]

def diagonal (z : C) := C.mk z.re zero

theorem update_ok (n i j : Nat) (a : Matrix) (z : C) :
    (update n i j a z).ok = z.valid := by
  unfold update write
  dsimp only
  cases e : z.valid <;> simp
  split <;> rfl

theorem update_lower {r t : Nat} (hi : i < n) (hj : j ≤ i)
    (hr : r < n) (ht : t ≤ r) (a : Matrix) (z : C) (ok : z.valid = true) :
    (update n i j a z).matrix (r*n+t) =
      if r = i ∧ t = j then (if i = j then diagonal z else z) else a (r*n+t) := by
  simp only [update,write,ok,Bool.not_true,Bool.false_eq_true,ite_false]
  split
  next h => dsimp only; rw [get_put _ _ (by omega) (by omega)]; rfl
  next h =>
    dsimp only
    rw [get_put _ _ (by omega) (by omega),ite_eq_right (by omega),
        get_put _ _ (by omega) (by omega)]

end ExpLUT.LDL

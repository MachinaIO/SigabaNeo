import PE.ExpLUT.Practical.Source.ExactCap.Schur

/-! Exact executable spectral test at one frequency, including the semidefinite boundary. -/
namespace AdvancedEncryption.ExpLUT.Practical.Source.ExactCap
open Cslib.Probability PreimageSampling SpectralSampler
open ConcreteSpectral FinitePE FixedPoint BlockSampler
open scoped ComplexConjugate ENNReal
set_option maxHeartbeats 1900000
set_option maxRecDepth 3800
variable {n m a k : ℕ} {p : Params}

abbrev Rect (n m : ℕ) := Fin n → Fin m → Pair
abbrev Square (n : ℕ) := Rect n n

/-- Materialize each entry once before the next elimination step. -/
@[noinline] def store (f : Rect n m) : Vector (Vector Pair m) n :=
  Vector.ofFn fun i => Vector.ofFn (f i)

def fetch (a : Vector (Vector Pair m) n) : Rect n m := fun i j => a[i.val][j.val]

theorem fetch_store (f : Rect n m) : fetch (store f) = f := by
  funext i j
  simp [fetch,store]

def div (x : Pair) (q : ℚ) : Pair := (x.1/q,x.2/q)

def rest (A : Square (n+1)) : Square n := fun i j => A i.succ j.succ

def step (A : Square (n+1)) (d : ℚ) : Square n :=
  fun i j => A i.succ j.succ - div (qm (A i.succ 0) (A 0 j.succ)) d

/-- No square roots or tolerances. A nonzero off-diagonal in a row
whose diagonal is zero is an immediate failure. -/
def check : (n : ℕ) → Square n → Bool
  | 0,_ => true
  | n+1,A =>
    let d := (A 0 0).1
    if d < 0 then false
    else if d = 0 then
      decide (∀ i : Fin n, A 0 i.succ = 0) && check n (rest A)
    else check n (fetch (store (step A d)))

noncomputable section
open LDL

def toC (f : Square n) : Mat n := fun i j => incl (f i j)

theorem incl_zero (x : Pair) : incl x = 0 ↔ x = 0 := by
  obtain ⟨a,b⟩ := x
  simp [incl,Complex.ext_iff,Prod.ext_iff]

theorem incl_div (x : Pair) (d : ℚ) : incl (div x d) = incl x / (d:ℂ) := by
  have he : div x d = qm x (d⁻¹,0) := by
    simp [div,qm,div_eq_mul_inv]
  have hf (y : ℚ) : incl (y,0) = (y:ℂ) := by
    apply Complex.ext <;> simp [incl]
  rw [he,incl_qm,hf,Rat.cast_inv,div_eq_mul_inv]

theorem toC_step (A : Square (n+1)) (d : ℚ) :
    toC (step A d) = schur (toC A) (d:ℝ) := by
  funext i j
  simp only [toC,step,schur,map_sub,incl_div,incl_qm,Complex.ofReal_ratCast]

theorem check_iff (A : Square n) (ha : Herm (toC A)) :
    check n A = true ↔ Nonnegative (toC A) := by
  induction n with
  | zero =>
    rw [check]
    exact iff_of_true rfl (fun x => by simp [form])
  | succ n ih =>
    let d := (A 0 0).1
    have hd : (toC A 0 0).re = (d:ℝ) := rfl
    rw [check]
    by_cases hn : d < 0
    · rw [ite_eq_left hn]
      exact iff_of_false (by decide) fun h =>
        (show (d:ℝ) < 0 by exact_mod_cast hn).not_ge (hd ▸ corner_nonneg h)
    rw [ite_eq_right hn]
    by_cases hz : d = 0
    · have hz' : (toC A 0 0).re = 0 := by rw [hd,hz,Rat.cast_zero]
      rw [ite_eq_left hz,Bool.and_eq_true,decide_eq_true_eq,ih (rest A) (tail_herm ha),zero ha hz']
      exact and_congr (forall_congr' fun i => (incl_zero _).symm) Iff.rfl
    have hp := (lt_of_le_of_ne (not_lt.mp hn) (Ne.symm hz))
    have hp' : 0 < (d:ℝ) := by exact_mod_cast hp
    have he : Herm (toC (step A d)) := by rw [toC_step];exact schur_herm ha _
    rw [ite_eq_right hz,fetch_store,ih _ he,toC_step,positive ha hd hp']

#print axioms check_iff
end

end AdvancedEncryption.ExpLUT.Practical.Source.ExactCap

import PE.ExpLUT.Practical.Source.ExactCap.Spectrum

/-! Cache the power recurrence and reduce the exact rational embedding to integer dot products. -/
namespace AdvancedEncryption.ExpLUT.Practical.Source.ExactCap
open Cslib.Probability PreimageSampling SpectralSampler
open ConcreteSpectral FinitePE FixedPoint BlockSampler
open scoped ComplexConjugate ENNReal
set_option maxHeartbeats 1900000
set_option maxRecDepth 3800
variable {n m a k : ℕ} {p : Params}

/-- The power table is materialized in recurrence order once for each
root constant. No exponentiation by a complex library is used. -/
def powers (w : Pair) (n : ℕ) :=
  (List.replicate n ()).scanl (fun a _ => qt a w) (1,0)

theorem power_at (w : Pair) (n i : ℕ) (hi : i < (powers w n).length) :
    (powers w n)[i] = qp w i := by
  unfold powers at hi ⊢
  induction i with
  | zero => rw [List.getElem_scanl_zero,qp]
  | succ i ih =>
    rw [List.getElem_succ_scanl,qp,← ih (Nat.lt_trans (Nat.lt_succ_self _) hi)]

def table (w : Pair) (n : ℕ) :=
  let a := (powers w n).toArray
  Vector.ofFn fun t : Fin (2*n) =>
    let j := t.val % (n/2)
    qm (qi (t.val / (n/2))) (a[j]?.getD 0)

def root (v : Vector Pair (2*n)) (j i : Fin n) :=
  v[((2*j.val+1)*i.val)%(2*n)]'(Nat.mod_lt _ (Nat.mul_pos (by decide)
    (lt_of_le_of_lt (Nat.zero_le _) i.isLt)))

theorem root_at (w : Pair) (j i : Fin n) :
    root (table w n) j i = qr w n j i := by
  let t := ((2*j.val+1)*i.val)%(2*n)
  have h : t%(n/2) < (powers w n).length := by
    simp only [powers,List.length_scanl,List.length_replicate]
    by_cases hn : n/2 = 0
    · have he : n = 1 := by have := j.isLt;omega
      have hj : j.val = 0 := by omega
      have hi : i.val = 0 := by omega
      simp [t,hj,hi]
    exact Nat.lt_succ_of_le ((Nat.mod_lt _ (Nat.pos_of_ne_zero hn)).le.trans (Nat.div_le_self _ _))
  simp only [root,table,Vector.getElem_ofFn,List.getElem?_toArray]
  rw [List.getElem?_eq_getElem h,Option.getD_some,power_at]
  rfl

/-- A root is exactly on the 64-bit lattice even after the quadrant
rotation. Multiplication by a sampled integer is therefore exact. -/
def onGrid (x : ℚ) := ∃ z : ℤ, x = z / 2^64

theorem round_grid (x : ℚ) : onGrid (qtr x) := ⟨_,rfl⟩

theorem add_grid {x y : ℚ} (hx : onGrid x) (hy : onGrid y) : onGrid (x+y) := by
  obtain ⟨a,rfl⟩ := hx
  obtain ⟨b,rfl⟩ := hy
  exact ⟨a+b,by rw [Int.cast_add,add_div]⟩

theorem neg_grid {x : ℚ} (hx : onGrid x) : onGrid (-x) := by
  obtain ⟨a,rfl⟩ := hx
  exact ⟨-a,by rw [Int.cast_neg,neg_div]⟩

theorem lattice (w : Pair) (b : ℕ) :
    onGrid (qp w b).1 ∧ onGrid (qp w b).2 := by
  cases b with
  | zero => exact ⟨⟨2^64,by norm_num [qp]⟩,⟨0,by norm_num [qp]⟩⟩
  | succ _ =>
    simp only [qp,qt,sub_eq_add_neg]
    exact ⟨add_grid (round_grid _) (neg_grid (round_grid _)),add_grid (round_grid _) (round_grid _)⟩

theorem quadrant {x : Pair} (h : onGrid x.1 ∧ onGrid x.2) (b : ℕ) :
    onGrid (qm (qi b) x).1 ∧ onGrid (qm (qi b) x).2 := by
  induction b with
  | zero => simpa [qi,qm] using h
  | succ b ih =>
    have he : qm (qi (b+1)) x = (-(qm (qi b) x).2,(qm (qi b) x).1) := by
      simp [qi,qm]
      constructor <;> ring
    rw [he]
    exact ⟨neg_grid ih.2,ih.1⟩

theorem scaled {x : ℚ} (h : onGrid x) (t : ℤ) :
    qtr (x*t) = ((⌊x*2^64⌋*t : ℤ) : ℚ) / 2^64 := by
  obtain ⟨a,rfl⟩ := h
  have h₁ : ((a:ℚ)/2^64)*2^64 = a := div_mul_cancel₀ _ (by norm_num)
  have h₂ : ((a:ℚ)/2^64)*t*2^64 = ((a*t:ℤ):ℚ) := by
    rw [mul_right_comm,h₁,Int.cast_mul]
  unfold qtr
  simp only [h₁,h₂,Int.floor_intCast,← Int.cast_neg,neg_neg,ite_self]

#print axioms root_at
#print axioms scaled

end AdvancedEncryption.ExpLUT.Practical.Source.ExactCap

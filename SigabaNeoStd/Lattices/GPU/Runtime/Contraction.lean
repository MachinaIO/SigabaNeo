import SigabaNeoStd.Lattices.GPU.Runtime.Windows

/-! The same sliding product works on coefficients of arbitrary width.
For a d-digit coefficient the stride is 2d. Reversing the low half of the
left slot and shifting the right slot by d-1 aligns every diagonal of the
product. Adjacent coefficient windows share their input bytes. -/

namespace SigabaNeo.Lattices.GPU.Runtime
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX SigabaNeo.Fixed PtxSym
set_option autoImplicit false
set_option maxHeartbeats 1300000
set_option maxRecDepth 6000

namespace Contraction
open Digits

variable {d t i j z w : ℕ}

def radix : ℕ := 2^16

/-- Split a contraction at equal-length row boundaries. -/
theorem sum_rows {α : Type} [AddCommMonoid α] (n m : ℕ) (f : ℕ → α) :
    (∑ k ∈ Finset.range (n*m), f k) =
      ∑ i ∈ Finset.range n, ∑ j ∈ Finset.range m, f (i*m+j) := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.succ_mul,Finset.sum_range_add,ih,Finset.sum_range_succ]

def left (d : ℕ) (x : ℕ → ℕ) :=
  flatten (d+d) fun i z => if z < d then digit radix (x i) (d-1-z) else 0

def right (d : ℕ) (y : ℕ → ℕ) :=
  flatten (d+d) fun i z =>
    if d-1 ≤ z ∧ z < d+d-1 then digit radix (y i) (z-(d-1)) else 0

theorem left_at (x : ℕ → ℕ) (j : ℕ) (hz : z < d+d) :
    left d x (j*(d+d)+z) % radix =
      if z < d then digit radix (x j) (d-1-z) else 0 := by
  rw [left,flatten_at _ _ hz]
  split <;> simp [digit]

def shifted (d y a w : ℕ) :=
  if a ≤ w ∧ w-a < d then digit radix y (w-a) else 0

theorem right_at (y : ℕ → ℕ) (j : ℕ) (hw : w < d+d) (hz : z < d) :
    right d y (j*(d+d)+(w+z)) % radix = shifted d (y j) (d-1-z) w := by
  by_cases lo : w+z < d+d
  · rw [right,flatten_at _ _ lo,shifted]
    split_ifs with a b
    · rw [show w+z-(d-1) = w-(d-1-z) by omega,digit,Nat.mod_mod]
    · omega
    · omega
    · exact Nat.zero_mod _
  · have eq : j*(d+d)+(w+z) = (j+1)*(d+d)+(w+z-(d+d)) := by rw [Nat.succ_mul]; omega
    rw [eq,right,flatten_at _ _ (show w+z-(d+d) < d+d by omega),shifted,
      ite_eq_right (by omega),ite_eq_right (by omega),Nat.zero_mod]

theorem sum_shifted (a : ℕ) (ha : a < d) (y : ℕ) (hy : y < radix^d) :
    (∑ w ∈ Finset.range (d+d), shifted d y a w * radix^w) = y * radix^a := by
  let ok := fun w : ℕ => a ≤ w ∧ w-a < d
  calc
    _ = ∑ w ∈ (Finset.range (d+d)).filter ok, digit radix y (w-a) * radix^w := by
      rw [Finset.sum_filter]; simp only [shifted,ite_mul,zero_mul]
    _ = ∑ k ∈ Finset.range d, digit radix y k * radix^k * radix^a := by
      refine Finset.sum_bij' (fun w _ => w-a) (fun k _ => k+a) ?_ ?_ ?_ ?_ ?_
      · exact fun w h => Finset.mem_range.mpr (Finset.mem_filter.mp h).2.2
      · intro k hk
        have h := Finset.mem_range.mp hk
        exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),by unfold ok; omega⟩
      · exact fun w h => Nat.sub_add_cancel (Finset.mem_filter.mp h).2.1
      · exact fun k _ => Nat.add_sub_cancel _ _
      · intro w hw
        rw [Nat.mul_assoc,← pow_add,Nat.sub_add_cancel (Finset.mem_filter.mp hw).2.1]
    _ = _ := by rw [← Finset.sum_mul]; exact congrArg (· * radix^a) (join hy)

theorem diagonal (x y : ℕ → ℕ) (i j : ℕ) (hz : z < d+d) (hy : y (i+j) < radix^d) :
    (∑ w ∈ Finset.range (d+d),
      left d x (j*(d+d)+z) % radix *
      (right d y (i*(d+d)+w+(j*(d+d)+z)) % radix) * radix^w) =
      (if z < d then digit radix (x j) (d-1-z) * radix^(d-1-z) else 0) * y (i+j) := by
  simp only [left_at x j hz]
  split
  · rename_i h
    have corr : ∀ w < d+d, right d y (i*(d+d)+w+(j*(d+d)+z)) % radix =
        shifted d (y (i+j)) (d-1-z) w := by
      intro w hw
      rw [show i*(d+d)+w+(j*(d+d)+z) = (i+j)*(d+d)+(w+z) by rw [Nat.add_mul];omega]
      exact right_at y _ hw h
    simp only [Nat.mul_assoc,← Finset.mul_sum]
    conv_rhs => rw [Nat.mul_comm (radix^(d-1-z)) _]
    congr 1
    refine Eq.trans ?_ (sum_shifted _ (by omega) _ hy)
    exact Finset.sum_congr rfl fun w hw => congrArg (· * radix^w) (corr w (Finset.mem_range.mp hw))
  · simp

theorem product (x y : ℕ → ℕ) (i j : ℕ) (hx : x j < radix^d) (hy : y (i+j) < radix^d) :
    (∑ z ∈ Finset.range (d+d), ∑ w ∈ Finset.range (d+d),
      left d x (j*(d+d)+z) % radix *
      (right d y (i*(d+d)+w+(j*(d+d)+z)) % radix) * radix^w) = x j * y (i+j) := by
  let f := fun z => if z < d then digit radix (x j) (d-1-z) * radix^(d-1-z) else 0
  refine Eq.trans (b := ∑ z ∈ Finset.range (d+d), f z * y (i+j))
    (Finset.sum_congr rfl fun z hz => diagonal _ _ _ _ (Finset.mem_range.mp hz) hy) ?_
  rw [← Finset.sum_mul,Finset.sum_range_add,
    Finset.sum_eq_zero (f := fun z => f (d+z)) (fun z _ => ite_eq_right (by omega)),Nat.add_zero]
  apply congrArg (· * y (i+j))
  refine Eq.trans ?_ (join hx)
  unfold pack
  rw [← Finset.sum_range_reflect (fun k => digit radix (x j) k * radix^k) d]
  exact Finset.sum_congr rfl fun z hz => ite_eq_left (Finset.mem_range.mp hz)

def windows {l : List Artifact} (h : HasImages l) (g n t bits : ℕ) (x y : ℕ → ℕ → ℕ) :
    Checked l (ℕ → ℕ → ℕ) :=
  let d := width bits 16
  (Arrays.windows h g (n*(d+d)) (t*(d+d)) (left d ∘ x) (right d ∘ y)).map
    fun out r => read radix (d+d) (out r)

theorem value {l : List Artifact} (h : HasImages l) {g n r : ℕ} (t bits : ℕ)
    (x y : ℕ → ℕ → ℕ) (hr : r < g) (hi : i < n) (hx : ∀ j < t, x r j < 2^bits)
    (hy : ∀ j < t, y r (i+j) < 2^bits) :
    (windows h g n t bits x y).value r i = ∑ j ∈ Finset.range t, x r j * y r (i+j) := by
  let d := width bits 16
  have size : 2^bits ≤ radix^d := enough bits (by decide)
  simp only [windows,Checked.value_map,Digits.read,Digits.pack]
  refine Eq.trans (b := ∑ w ∈ Finset.range (d+d),
    Arrays.slide (t*(d+d)) (left d (x r)) (right d (y r)) (i*(d+d)+w) * radix^w) ?_ ?_
  · exact Finset.sum_congr rfl fun w hw =>
      congrArg (· * radix^w) (Arrays.value_windows h _ (left d ∘ x) (right d ∘ y) hr
        (within hi (Finset.mem_range.mp hw)))
  · simp only [Arrays.slide,sum_rows t (d+d),Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.sum_comm]
    have hj' := Finset.mem_range.mp hj
    exact product (x r) (y r) i j ((hx j hj').trans_le size) ((hy j hj').trans_le size)

end Contraction
end SigabaNeo.Lattices.GPU.Runtime

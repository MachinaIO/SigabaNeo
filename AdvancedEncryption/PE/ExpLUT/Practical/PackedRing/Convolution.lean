import PE.ExpLUT.Practical.PackedRing.Two
import PE.ExpLUT.Practical.PreimageSampling

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
abbrev IP := Fin N → ℤ
abbrev Family := Fin 30 → IP

def mapped (m : ℕ) (a : IP) : PolyM m := (Int.castRingHom (ZMod m)) ∘ a
def smallSigned (m : ℕ) (a : IP) : Row := fun i => if h : i < N then signed m (a ⟨i,h⟩) else 0
def smallSlots (m : ℕ) (A : Family) := fun j => cudaForward m (smallSigned m (A j))
def slotProduct (m : ℕ) (A B : Family) : Row := fun i =>
  dotWord m (fun j => smallSlots m A j i) (fun j => smallSlots m B j i)
def smallProduct (m : ℕ) (A B : Family) := cudaInverse m (slotProduct m A B)
def stackInt (A B : Family) : IP := ∑ j, negacyclicMul (A j) (B j)

def Bounded (A : Family) (u : ℤ) := ∀ j i, |A j i| ≤ u

theorem small_signed (hm : Valid m) {a : IP} (ha : ∀ i, |a i| ≤ 1000000) :
    Coeff m (smallSigned m a) (mapped m a) := by
  intro i
  simp only [smallSigned,dite_eq_left i.isLt,Fin.eta,mapped,Function.comp_apply,Int.coe_castRingHom]
  exact signed_rep hm (by have := abs_le.mp (ha i);omega)

theorem mapped_dot (m : ℕ) (A B : Family) :
    mapped m (stackInt A B) = ∑ j, negacyclicMul (mapped m (A j)) (mapped m (B j)) := by
  simp only [mapped,← map_negacyclicMul]
  funext i
  simp only [Function.comp_apply,stackInt,Finset.sum_apply,map_sum]

theorem slot_product (hm : Valid m) {A B : Family} (ha : Bounded A 48) (hb : Bounded B 1000000) :
    Slots m (slotProduct m A B) (mapped m (stackInt A B)) := by
  rw [mapped_dot]
  intro i
  rw [ntt_sum]
  simp only [ntt_mul hm]
  exact dot_rep hm (fun j => (small_signed (a := A j) hm (fun k =>
    (ha j k).trans (by decide))).cuda hm i)
    (fun j => (small_signed hm (hb j)).cuda hm i) (by decide)

theorem abs_convolution {a b : IP} (ha : ∀ i, |a i| ≤ 48) (hb : ∀ i, |b i| ≤ 1000000)
    (i : Fin N) : |negacyclicMul a b i| ≤ 48*1000000*32768 := by
  change |∑ j, rotMatrix a i j * b j| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _j : Fin N, (48*1000000:ℤ) := by
      refine Finset.sum_le_sum (fun j _ => ?_)
      rw [abs_mul]
      apply mul_le_mul _ (hb j) (abs_nonneg _) (by decide)
      rw [rotMatrix,Matrix.of_apply]
      split
      · exact ha _
      · rw [abs_neg];exact ha _
    _ = _ := by simp [N]

theorem capacity {A B : Family} (ha : Bounded A 48) (hb : Bounded B 1000000) (i : Fin N) :
    |stackInt A B i| ≤ 48*1000000*30*32768 := by
  rw [stackInt,Finset.sum_apply]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum
    (fun j _ => abs_convolution (ha j) (hb j) i)).trans (by simp))

def signedConvolution (A B : Family) : IP := fun i =>
  lift2 (smallProduct q0 A B i) (smallProduct q1 A B i)

theorem signed_convolution {A B : Family} (ha : Bounded A 48) (hb : Bounded B 1000000) :
    signedConvolution A B = stackInt A B := by
  funext i
  have hf {m : ℕ} (hm : Valid m) :
      Rep m (smallProduct m A B i) (stackInt A B i:ZMod m) :=
    (slot_product hm ha hb).cuda hm i
  exact lift2_exact (hf q01.2.2.1) (hf q01.2.2.2.1) (capacity ha hb i)

theorem preimage_stack {T : Fin calendar.mBar → Family} {z : Family}
    (hT : ∀ r, Bounded (T r) 48) (hz : Bounded z 1000000) (r : Fin calendar.mBar) :
    mapped calendar.q (signedConvolution (T r) z) =
    (PreimageSampling.stack (p := calendar) (fun i j => mapped calendar.q (T i j))
      (fun j => mapped calendar.q (z j))).1 r := by
  rw [signed_convolution (hT r) hz,mapped_dot]
  rfl

theorem signed_add {A B : Family} (ha : Bounded A 48) (hb : Bounded B 1000000)
    {x : ℤ} (hx : |x| < 2^61) (i : Fin N) :
    |x+signedConvolution A B i| < 2^63 := by
  rw [signed_convolution ha hb]
  apply (abs_add_le _ _).trans_lt
  have := capacity ha hb i;omega

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing

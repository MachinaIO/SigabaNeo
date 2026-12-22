import PE.ExpLUT.Practical.PackedSampler.Reorder

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

def passes (inv : Bool) (x : RowC) (k : ℕ) :=
  ascending (stageRoots N 14 inv) (reorder inv x) k

def finish (inv : Bool) (x : RowC) : RowC := fun i =>
  if inv then ((x i).times (tableC N 14 (i%N)).star).over (Q.int N) else x i

def fft (inv : Bool) (x : RowC) := finish inv (passes inv x 15)

theorem span_shift (f : ℕ → RowC) (x y : RowC)
    (h : ∀ i<2^k, x (b+i) = y (a+i)) (j : ℕ) :
    spans f x k b j = spans f y k a j := by
  induction k generalizing a b j with
  | zero => simpa [spans] using h 0 (by decide)
  | succ k ih =>
    rw [pow_succ] at h
    have ht : ∀ i<2^k, x (b+2^k+i) = y (a+2^k+i) := by
      intro i hi;rw [Nat.add_assoc,Nat.add_assoc];exact h _ (by omega)
    rw [spans,spans,ih (a:=a) (b:=b) (fun i hi => h i (by omega)),ih ht]

/-- One complete device launch sequence acts independently on each row. -/
theorem fft_eq (inv : Bool) (x : RowC) (r : ℕ) (y : Coeff → C)
    (h : ∀ i : Coeff, x (r*N+i.val) = y i) (j : Coeff) :
    fft inv x (r*N+j.val) = sequential 14 inv y j := by
  let z := fun i => if inv then fetch y i else (fetch y i).times (tableC N 14 i)
  have ha (i : ℕ) (hi : i<2^15) :
      reorder inv x (r*N+i) = swapSweep 15 z (2^15) (0+i) := by
    have hr : rev 15 i < N := rev_lt hi
    rw [zero_add,swaps_complete z hi,reorder_at inv x r hi,twist,h ⟨_,hr⟩,
      show (r*N+rev 15 i)%N=rev 15 i by unfold N at *;omega]
    simp only [z,fetch,dite_eq_left hr]
  have he : passes inv x 15 (r*N+j.val) =
      ascending (stageRoots N 14 inv) (swapSweep 15 z (2^15)) 15 j := by
    rw [passes,FastWords.span_order _ _ (show 2^15 ∣ r*N from dvd_mul_left _ _) j.isLt,
      span_shift _ _ _ ha,← FastWords.span_order _ _ (dvd_zero _) j.isLt,Nat.zero_add]
  rw [fft,finish,he,show (r*N+j.val)%N=j.val by have := j.isLt;unfold Coeff N at *;omega]
  rfl

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler

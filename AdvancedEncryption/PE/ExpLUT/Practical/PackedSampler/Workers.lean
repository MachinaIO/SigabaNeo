import PE.ExpLUT.Practical.PackedSampler.Pivot

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

/-- Closed form for threadIdx.x + step * blockDim.x, with an
optional lower cutoff. This includes the k=264 empty trailing range. -/
def worker (base lane round : ℕ) := base+lane+round*256

theorem owns (h : b≤ i) :
    worker b ((i-b)%256) ((i-b)/256)=i ∧ (i-b)%256<256 := by
  unfold worker;omega

theorem unique (hl : l<256) (ht : t<256) (h : worker b l r=worker b t s) :
    l=t ∧ r=s := by unfold worker at h;omega

theorem assignment (hb : b≤ i) (_hi : i<M*M) (hl : l<256) :
    worker b l r=i ↔ l=(i-b)%256 ∧ r=(i-b)/256 := by
  unfold worker;omega

theorem square_range (hs : s<tile) (hi : i<M) (hj : j<M) :
    squareAddr s i j < tile*M*M ∧ squareAddr s i j/(M*M)=s ∧
    squareAddr s i j/M%M=i ∧ squareAddr s i j%M=j := by
  unfold M tile at *;unfold squareAddr M;omega

theorem slot_separate (hs : s<tile) (ht : t<tile)
    (hi : i<M) (hj : j<M) (ha : a<M) (hb : b<M)
    (h : squareAddr s i j=squareAddr t a b) :
    s=t ∧ i=a ∧ j=b := by
  have h₁ := square_range hs hi hj
  have h₂ := square_range ht ha hb
  rw [h] at h₁;omega

/-- All update reads of the published column and pivot are disjoint
from *all* update writes. Only the lane owning i modifies row i. -/
theorem update_separate (hi : k < i) (hj : k<j) (_ha : k<a)
    (hl : l<256) (ht : t<256)
    (hu : i=worker (k+1) l r) (hv : b=worker (k+1) t s) :
    (i,j)≠(b,k) ∧ (i,j)≠(a,k) ∧ (i,j)≠(k,k) ∧
    ((i,j)=(b,a) → l=t ∧ r=s ∧ j=a) := by
  simp only [Prod.mk.injEq,ne_eq]
  unfold worker at *;omega

theorem divide_separate (hi : k < i) (hl : l<256) (ht : t<256)
    (hu : i=worker (k+1) l r) (hv : j=worker (k+1) t s) :
    (i,k) ≠ (k,k) ∧ ((i,k)=(j,k) → l=t ∧ r=s) := by
  simp only [Prod.mk.injEq,ne_eq];unfold worker at *;omega

theorem scale_separate (hl : l<256) (ht : t<256)
    (hu : i=worker 0 l r) (hv : j=worker 0 t s) (hne : l≠t) :
    (a,i) ≠ (b,j) ∧ (a,i) ≠ (j,j) := by
  simp only [Prod.mk.injEq,ne_eq];unfold worker at *;omega

theorem uniform_pivot (x : Square) (k : ℕ) (f : Fin 256 → ℕ) (h : ∀ t, f t=k) :
    (∀ t, (x (f t) (f t)).re.positive) ∨ (∀ t, ¬(x (f t) (f t)).re.positive) := by
  by_cases hp : (x k k).re.positive
  · left;intro t;rw [h];exact hp
  · right;intro t;rw [h];exact hp

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler

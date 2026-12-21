import PE.ExpLUT.Practical.Source.Spectrum

namespace AdvancedEncryption.ExpLUT.Practical.Source
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix
noncomputable section
set_option maxHeartbeats 2000000
variable {ι κ : Type} [Fintype ι] [Fintype κ]

open PreimageSampling SpectralSampler ConcreteTV
variable {p : Params}
open ConcreteSpectral FinitePE FixedPoint
open scoped ComplexConjugate

def mirrorIdx {n : ℕ} (i j : Fin n) : Fin n :=
  if h : j.val ≤ i.val then ⟨i.val-j.val,by omega⟩ else ⟨n+i.val-j.val,by omega⟩

def mirrorPerm {n : ℕ} (i : Fin n) : Equiv.Perm (Fin n) :=
  Function.Involutive.toPerm (mirrorIdx i) (by
    intro j
    by_cases h : j.val ≤ i.val
    · simp only [mirrorIdx,dite_eq_left h]; split <;> apply Fin.ext <;> dsimp at * <;> omega
    · simp only [mirrorIdx,dite_eq_right h]; split <;> apply Fin.ext <;> dsimp at * <;> omega)

variable {d : ℕ}

theorem rot_ft (hn : p.n = 2*2^d) (f : Vec p) (j i : Fin p.n) :
    (∑ t, idealRoots p d j t * ((Cslib.rotMatrix f i t:ℝ):ℂ)) =
      conj (ft (p := p) (idealRoots p d) f j) * idealRoots p d j i := by
  rw [ft,map_sum,Finset.sum_mul]
  conv_rhs => rw [← Equiv.sum_comp (mirrorPerm i)]
  refine Finset.sum_congr rfl fun t _ => ?_
  change _ = conj (idealRoots p d j (mirrorIdx i t) * _) * _
  let u := idealRoots p d j (mirrorIdx i t)
  have hu : ‖u‖ = 1 := by simp [u,idealRoots,norm_pow,unit_root]
  have hp : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; norm_num)
  apply mul_left_cancel₀ hp
  rw [map_mul, Complex.conj_ofReal]
  change _ = u * (conj u * _ * _)
  rw [← mul_assoc u (conj u * _), ← mul_assoc u (conj u), mul_comm u (conj u), unimodular u hu, one_mul]
  change _ = (f (mirrorIdx i t):ℂ) * _
  unfold u
  simp only [ordinal hn,Cslib.rotMatrix, Matrix.of_apply,mirrorIdx]
  split <;> simp only [← mul_assoc,← pow_add,Complex.ofReal_neg]
  · rw [Nat.sub_add_cancel (by omega)]
    ring
  · rw [Nat.sub_add_cancel (by omega),pow_add,freq_antiperiod hn]
    ring

def trapRow (T : Trap p) (a : Fin p.mBar) (k : Fin p.tau) (i : Fin p.n) :=
  ((T a k i).valMinAbs:ℝ)

abbrev Coefs (p : Params) := Fin p.tau → CV p.mBar

def exactBlock (T : Trap p) (d : ℕ) (j : Fin p.n) : Coefs p :=
  fun k a => ft (p := p) (idealRoots p d) (trapRow T a k) j

def resp (V : Coefs p) (x : CV p.mBar) (k : Fin p.tau) :=
  ∑ a, conj (V k a) * x a

def upperV (w : Spectrum p) (j : Fin p.n) (a : Fin p.mBar) := w (.inl a) j
def lowerV (w : Spectrum p) (j : Fin p.n) (k : Fin p.tau) := w (.inr k) j
def slice (w : Spectrum p) (j : Fin p.n) (a : SpectralSampler.Row p) := w a j

theorem slice_en (w : Spectrum p) (j : Fin p.n) :
    energy (slice w j) = energy (upperV w j) + energy (lowerV w j) := Fintype.sum_sum_type _

theorem rotate_stack (T : Trap p) (y : Coordinate p → ℝ) (k : Fin p.tau) (t : Fin p.n) :
    ((operator T)ᵀ *ᵥ y) (k,t) =
      (∑ a : Fin p.mBar, ∑ i, Cslib.rotMatrix (trapRow T a k) i t * y (.inl a,i)) + y (.inr k,t) := by
  rw [mulVec,dotProduct,Fintype.sum_prod_type,Fintype.sum_sum_type]
  simp [operator, BoxGaussian.entry, ite_mul,ite_and]
  rfl

theorem exact_stack (hn : p.n = 2*2^d) (T : Trap p) (y : Coordinate p → ℝ) (j : Fin p.n) (k : Fin p.tau) :
    ft (p := p) (idealRoots p d) (fun t => ((operator T)ᵀ *ᵥ y) (k,t)) j =
      resp (p := p) (exactBlock T d j) (upperV (ftRows (idealRoots p d) y) j) k +
      lowerV (ftRows (idealRoots p d) y) j k := by
  rw [ft]
  simp only [rotate_stack,Complex.ofReal_add,Complex.ofReal_sum,Complex.ofReal_mul,
    mul_add,Finset.sum_add_distrib]
  congr 1
  unfold resp exactBlock upperV ftRows
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_comm]
  conv_rhs => rhs; unfold ft
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_assoc, ← rot_ft hn, Finset.sum_mul]
  exact Finset.sum_congr rfl fun t _ => by ring

def stacked (V : Coefs p) (w : Spectrum p) (j : Fin p.n) :=
  resp (p := p) V (upperV w j) + lowerV w j

theorem stack_energy (hn : p.n = 2*2^d) (T : Trap p) (y : Coordinate p → ℝ) :
    (∑ j, energy (stacked (exactBlock T d j) (ftRows (idealRoots p d) y) j)) =
    p.n*(((operator T)ᵀ *ᵥ y) ⬝ᵥ ((operator T)ᵀ *ᵥ y)) := by
  unfold energy
  rw [Finset.sum_comm,dotProduct,Fintype.sum_prod_type,Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  simp only [stacked,Pi.add_apply,← exact_stack hn]
  exact plancherel_sq hn (fun i => ((operator T)ᵀ *ᵥ y) (k,i))

theorem exact_pair (hn : p.n = 2*2^d) (T : Trap p) (j : Fin p.n) :
    exactBlock T d j.rev = fun k i => conj (exactBlock T d j k i) := by
  funext k i; simp [exactBlock,ft,reverse_root hn]

end
end AdvancedEncryption.ExpLUT.Practical.Source

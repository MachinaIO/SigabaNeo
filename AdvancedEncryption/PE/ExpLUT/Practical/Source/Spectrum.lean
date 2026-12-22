import PE.ExpLUT.Practical.Source.Reflection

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

variable {I : Input p} {P : Profile p} {d : ℕ} {e t : ℝ}

def ftRows (R : Fin p.n → Fin p.n → ℂ) (x : Coordinate p → ℝ) : Spectrum p :=
  fun a => ft (p := p) R (fun k => x (a,k))

def es (w : Spectrum p) := ∑ a, energy (w a)
def flip (w : Spectrum p) : Spectrum p := fun a => reflect (p := p) (w a)

theorem es_pos (w : Spectrum p) : 0 ≤ es w := Finset.sum_nonneg fun _ _ => en_pos _

theorem es_freq (w : Spectrum p) :
    es w = ∑ j, energy (fun a => w a j) := Finset.sum_comm

theorem es_sub (u v : Spectrum p) : es (u-v) ≤ 2*es u + 2*es v := by
  unfold es; rw [Finset.mul_sum,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => en_sub _ _

theorem es_change {x y : Spectrum p} {a b : ℝ} (ha : 0 < a) (hb : es y ≤ b)
    (he : es (x-y) ≤ a^2*b) :
    |es x - es y| ≤ (2*a+a^2)*b := by
  let f (w : Spectrum p) (k : Coordinate p) := w k.1 k.2
  have h (w : Spectrum p) : es w = energy (f w) := by
    rw [energy,Fintype.sum_prod_type]; rfl
  rw [h] at hb he
  rw [h,h]
  exact en_change ha hb he

theorem flip_sub (x y : Spectrum p) : flip (x-y) = flip x - flip y := by
  funext a j; simp [flip,reflect]

theorem es_flip (w : Spectrum p) : es (flip w) = es w := by
  unfold es
  refine Finset.sum_congr rfl fun a _ => ?_
  simp only [flip,energy,reflect,Complex.norm_conj]
  exact Equiv.sum_comp Fin.revPerm (fun j => ‖w a j‖^2)

theorem flip_err (x y : Spectrum p) :
    es (x-flip x) ≤ 8*es (x-y) + 2*es (y-flip y) := by
  let a := x-y
  have he : x-flip x = (a-flip a) - (flip y-y) := by unfold a; rw [flip_sub]; abel
  rw [he]
  have ht : es (flip y-y) = es (y-flip y) := by simp [es,energy,norm_sub_rev]
  refine (es_sub _ _).trans ?_
  rw [ht]
  have hh := es_sub a (flip a)
  rw [es_flip] at hh
  change _ ≤ 8*es a + _
  linarith

theorem exact_flip (hn : p.n = 2*2^d) (y : Coordinate p → ℝ) :
    flip (ftRows (idealRoots p d) y) = ftRows (idealRoots p d) y := by
  funext a j; simp [flip,reflect,ftRows,ft,reverse_root hn]

theorem exact_rows (hn : p.n = 2*2^d) (y : Coordinate p → ℝ) :
    es (ftRows (idealRoots p d) y) = p.n*(y ⬝ᵥ y) := by
  rw [dotProduct,Fintype.sum_prod_type,Finset.mul_sum]
  exact Finset.sum_congr rfl fun a _ => plancherel_sq hn (fun k => y (a,k))

theorem rows_error (hs : RowError P d t) (y : Coordinate p → ℝ) :
    es (ftRows P.roots y - ftRows (idealRoots p d) y) ≤ t^2*(p.n*(y ⬝ᵥ y)) := by
  rw [dotProduct,Fintype.sum_prod_type,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_le_sum fun a _ => ?_
  have he := Finset.sum_le_sum (s := Finset.univ) fun j _ => row_apply hs (fun i => y (a,i)) j
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,mul_left_comm] at he
  exact he

theorem adj_entry (P : Profile p) (w : Spectrum p) (a : SpectralSampler.Row p) (k : Fin p.n) :
    whiteAdj P w (perm p (a,k)) = (adj (p := p) P.roots (w a) k).re := by
  have hf (b : SpectralSampler.Row p) (j : Fin p.n) :
      forward P (Pi.single (perm p (a,k)) 1) b j = if b = a then P.roots j k else 0 := by
    have hp (b : SpectralSampler.Row p) (l : Fin p.n) :
        index b l = perm p (a,k) ↔ b = a ∧ l = k := by
      change perm p (b,l) = perm p (a,k) ↔ _; rw [Equiv.apply_eq_iff_eq,Prod.mk.injEq]
    simp [forward,Pi.single_apply,hp,ite_and]
    split <;> simp_all [apply_ite Complex.ofReal,mul_ite]
  simp only [whiteAdj,pairSum,hf,mul_ite,mul_zero,apply_ite Complex.re,Complex.zero_re,
    Finset.sum_ite_eq',Finset.mem_univ,ite_true,adj,Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ => by simp [Complex.mul_re]; ring

theorem frame (ht : Table P d e) (hs : RowError P d t) (hp : 0 < t) (w : Spectrum p) :
    frameLoss P w ≤ (2*t+3*t^2)*(p.n*es w)+p.n*es (w-flip w) := by
  unfold frameLoss
  rw [dotProduct,← Equiv.sum_comp (perm p),Fintype.sum_prod_type,Finset.sum_comm
    (f := fun j a => ‖w a j‖^2)]
  simp only [adj_entry,← sq]
  change |(∑ a, ∑ i, (adj (p := p) P.roots (w a) i).re^2) - p.n*es w| ≤ _
  unfold es
  rw [Finset.mul_sum,← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum,
    ← Finset.sum_add_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun a _ => real_adj ht hs hp (w a))

theorem back_raw (I : Input p) (P : Profile p) (y : Coordinate p → ℝ) :
    back I P (ftRows P.roots y) = (p.n:ℂ) • back I P (pull P y) := by
  have h (a j) : ftRows P.roots y a j = (p.n:ℂ)*pull P y a j := by
    have hn : (p.n:ℂ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt (Nat.zero_le j.val |>.trans_lt j.isLt))
    simp only [ftRows,ft,pull,Finset.mul_sum,Complex.ofReal_div,Complex.ofReal_natCast]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  funext a j
  cases a <;> simp only [back,Sum.elim_inl,Sum.elim_inr,top,bot,left,h,Pi.smul_apply,
    smul_eq_mul,Finset.mul_sum,mul_add] <;> simp only [mul_left_comm _ (p.n:ℂ)]

theorem transpose_raw (I : Input p) (P : Profile p) (y : Coordinate p → ℝ) :
    whiteAdj P (back I P (ftRows P.roots y)) = (p.n:ℝ) • ((matrix I P)ᵀ *ᵥ y) := by
  rw [transpose_eq,back_raw]
  funext k
  simp only [whiteAdj,pairSum,Pi.smul_apply,smul_eq_mul,map_mul,map_natCast,
    mul_assoc,Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.mul_re]

end
end AdvancedEncryption.ExpLUT.Practical.Source

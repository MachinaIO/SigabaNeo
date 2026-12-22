import PE.ExpLUT.Practical.CircuitFast.GuardWires

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast
open EncNet Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
open FinitePE PreimageSampling SpectralSampler FixedPoint
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
variable {d : ℕ}
namespace Guard
open Source Source.ExactCap
variable {p : Params}

/-- Unreduced fractions. Keep denominators positive even on the inactive
side of a zero pivot, so both Schur branches are total Boolean circuits. -/
def RatNet (x : Trap p → ℚ) :=
  ∃ a b : Trap p → ℤ, IntNet a ∧ IntNet b ∧ (∀ t, 0 < b t) ∧
    ∀ t, x t = (a t:ℚ) / (b t:ℚ)

variable {x y : Trap p → ℚ}
theorem RatNet.const (z : ℚ) : RatNet (p:=p) (fun _ => z) := by
  refine ⟨_,_,IntNet.const z.num,IntNet.const z.den,fun _ => by exact_mod_cast z.den_pos,?_⟩
  intro t
  simpa only [Int.cast_natCast] using (Rat.num_div_den z).symm

theorem RatNet.cast {z : Trap p → ℤ} (a : IntNet z) : RatNet (fun t => (z t:ℚ)) :=
  ⟨_,_,a,IntNet.const 1,fun _ => by decide,fun _ => by simp⟩

theorem RatNet.add (a : RatNet x) (b : RatNet y) : RatNet (fun t => x t+y t) := by
  obtain ⟨i,j,f,g,h,c⟩ := a
  obtain ⟨k,l,u,v,w,e⟩ := b
  refine ⟨_,_,(f.mul v).add (u.mul g),g.mul v,fun t => mul_pos (h t) (w t),?_⟩
  intro t
  simp only [c t,e t,Int.cast_add,Int.cast_mul]
  have hj : (j t:ℚ) ≠ 0 := by exact_mod_cast (h t).ne'
  have hl : (l t:ℚ) ≠ 0 := by exact_mod_cast (w t).ne'
  field_simp

theorem RatNet.mul (a : RatNet x) (b : RatNet y) : RatNet (fun t => x t*y t) := by
  obtain ⟨i,j,f,g,h,c⟩ := a
  obtain ⟨k,l,u,v,w,e⟩ := b
  refine ⟨_,_,f.mul u,g.mul v,fun t => mul_pos (h t) (w t),?_⟩
  intro t
  simp only [c t,e t,Int.cast_mul,div_mul_div_comm]

theorem RatNet.neg (a : RatNet x) : RatNet (fun t => -x t) := by
  obtain ⟨i,j,f,g,h,c⟩ := a
  exact ⟨_,_,f.neg,g,h,fun t => by simp only [c t,Int.cast_neg,neg_div]⟩

theorem RatNet.sub (a : RatNet x) (b : RatNet y) : RatNet (fun t => x t-y t) := by
  simp only [sub_eq_add_neg]
  exact a.add b.neg

theorem RatNet.inv (a : RatNet x) : RatNet (fun t => (x t)⁻¹) := by
  obtain ⟨i,j,f,g,h,c⟩ := a
  refine ⟨_,_,g.mul f,IntNet.mux f.zero (IntNet.const 1) (f.mul f),?_,?_⟩
  · intro t
    by_cases e : i t = 0
    · simp [e]
    simpa only [e,decide_false, Bool.false_eq_true, ↓reduceIte] using mul_self_pos.mpr e
  intro t
  by_cases e : i t = 0
  · simp [c t,e]
  have l : (i t:ℚ) ≠ 0 := by exact_mod_cast e
  simp only [c t,inv_div,Int.cast_mul,decide_eq_true_eq,ite_eq_right e]
  field_simp

theorem RatNet.div (a : RatNet x) (b : RatNet y) : RatNet (fun t => x t/y t) := by
  simp only [div_eq_mul_inv]
  exact a.mul b.inv

theorem RatNet.lt (a : RatNet x) : BitNet (fun t => decide (x t < 0)) := by
  obtain ⟨i,j,f,g,h,c⟩ := a
  convert f.lt using 1
  funext t
  have l : (0:ℚ) < j t := by exact_mod_cast h t
  simp [c t, div_lt_iff₀ l]

theorem RatNet.zero (a : RatNet x) : BitNet (fun t => decide (x t = 0)) := by
  obtain ⟨i,j,f,g,h,c⟩ := a
  convert f.zero using 1
  funext t
  have l : (0:ℚ) < j t := by exact_mod_cast h t
  simp [c t, div_eq_zero_iff,l.ne']

end Guard

end
end ExpLUTSaved.KeyNet.Fast

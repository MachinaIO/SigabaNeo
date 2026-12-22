import PE.ExpLUT.Practical.FastWords.Prefix

namespace AdvancedEncryption.ExpLUT.Practical.FastWords
open AdvancedEncryption.ExpLUT.Practical.Stability
open Matrix Cslib.Probability AdvancedEncryption.ExpLUT.Practical.Convolution
open scoped ENNReal Matrix ComplexConjugate
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 6000
open FastTransform
open PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral FinitePE FixedPoint
variable {p : Params} {P : Profile p} {I : Input p} {m n d k : ℕ}
open BlockSampler BlockSampler.IntegerTable
variable {w : Inputs} {g : Geometry P} {x : Q}
variable {v : Compact.R p} {i : Tower p} {r : Fin p.n} {D : Draws p}

/-- For each reached call the arithmetic is valid before reading the draw.
A successful draw continues. An abort needs no later arithmetic. -/
def TailCalls (g : Geometry P) (w : Inputs) (v : Compact.R p) (i : Tower p) (r : Fin p.n)
    (z : Place p) : List (Place p) → Draws p → Q → Prop
  | [], D, x => Returned x v i r z D
  | j::js, D, x => Call P w v (i,r,j) D (digitWord x j) ∧
      ∀ a, Drew g v (i,r,j) D a → |a| ≤ 2^20 ∧
        TailCalls g w v i r z js (GPV.write (i,r,j) D a) (updateWord x j a)

def SampleG (g : Geometry P) (w : Inputs) (v : Compact.R p) (i : Tower p) (r : Fin p.n)
    (z : Place p) (js : List (Place p)) (D : Draws p) :=
  Call P w v (i,r,z) D (liftWord v i r) ∧ ∀ t, Drew g v (i,r,z) D t →
    |t| ≤ 99 ∧ TailCalls g w v i r z js (GPV.write (i,r,z) D t) (startWord v i r t)

theorem returned {z : Place p} (hz : z.val = 0) (h : D.a i z r = 0)
    (hx : Whole x (rest v D i r)) (ha : |rest v D i r| ≤ 2^20)
    (hd : ∀ j, j ≠ z → |D.a i j r| ≤ 2^20) :
    Returned x v i r z D := by
  obtain ⟨h₁,h₂,h₃⟩ := hx.last ha
  refine ⟨h₁,h₂,h₃.trans (finish_zero hz h).symm,?_⟩
  intro j
  by_cases hj : j = z
  · subst j; rwa [finish_zero hz h]
  · have he : j.val ≠ 0 := fun e => hj (Fin.ext (e.trans hz.symm))
    simpa [finishDigit,he] using hd j hj

theorem two_digits (l : Loaded w P) (h : Start D i r)
    {z u : Place p} (hz : z.val = 0) (hu : u.val = 1)
    (hb : p.betaG = 4096) (hq : p.qPrimes.get i < 2^24) :
    SampleG g w v i r z [u] D := by
  have hu' : u.val ≠ 0 := by omega
  have hzu : z ≠ u := fun e => by have := congrArg Fin.val e; omega
  refine ⟨lift_call g l hz,?_⟩
  intro t ht
  obtain ⟨ht',hr,hx⟩ := lift_ok hz h ht
  have hi := initial_digit (t := t) hz h
  rw [TailCalls]
  refine ⟨ht',digit_call g l hu' hx ?_,?_⟩
  · rw [hu,hb]; norm_num; omega
  intro a ha
  have hp : 0 < (p.qPrimes.get i : ℤ) ∧ (p.qPrimes.get i : ℤ) < 2^24 := by
    have := g.primes i;omega
  have he := digit_error hu' ha
  rw [rest_lift h hz] at he
  norm_num [GPV.normSq,hu,hb,Finset.sum_range_succ] at he
  obtain ⟨_,_,_,ha',_,hf⟩ := ConcreteRange.calendar_digits hp (canonical_range g v i r)
    (lift_error hz ht) he
  refine ⟨ha',?_⟩
  rw [TailCalls]
  have hf' : |rest v (GPV.write (i,r,z) D t) i r - a * (p.betaG:ℤ)^u.val| ≤ 2^20 := by
    rw [rest_lift h hz,hu,hb];norm_num;exact hf
  refine returned hz (by rw [other_digit hu' hzu,hi]) (update_ok g hu' (hi u) hx ha' (by omega))
    (by rwa [rest_digit hu' (hi u)]) ?_
  intro j _
  by_cases he : j = u
  · subst j; rwa [same_digit hu']
  · rw [other_digit hu' he,hi];norm_num

theorem three_digits (l : Loaded w P) (h : Start D i r)
    {z u b : Place p} (hz : z.val = 0) (hu : u.val = 1) (hb : b.val = 2)
    (hβ : p.betaG = 1024) : SampleG g w v i r z [b,u] D := by
  have hu' : u.val ≠ 0 := by omega
  have hb' : b.val ≠ 0 := by omega
  have hzu : z ≠ u := fun e => by have := congrArg Fin.val e; omega
  have hzb : z ≠ b := fun e => by have := congrArg Fin.val e; omega
  have hub : u ≠ b := fun e => by have := congrArg Fin.val e; omega
  refine ⟨lift_call g l hz,?_⟩
  intro t ht
  obtain ⟨ht',hr,hx⟩ := lift_ok hz h ht
  have hi := initial_digit (t := t) hz h
  rw [TailCalls]
  refine ⟨ht',digit_call g l hb' hx ?_,?_⟩
  · rw [hb,hβ]; norm_num; omega
  intro a₂ ha₂
  have he := digit_error hb' ha₂
  norm_num [GPV.normSq,hb,hβ,Finset.sum_range_succ] at he
  have hh : |a₂| ≤ 2^20 ∧
      |rest v (GPV.write (i,r,z) D t) i r - a₂ * (p.betaG:ℤ)^b.val| < 2^27 := by
    rw [hb,hβ];norm_num
    simp only [abs_le,abs_lt] at he hr ⊢
    omega
  have hy := update_ok g hb' (hi b) hx hh.1 (hh.2.trans (by norm_num))
  have hi' := other_digit (a := a₂) (D := GPV.write (i,r,z) D t)
    (r := r) (i := i) hb' hub
  rw [hi] at hi'
  rw [TailCalls]
  refine ⟨hh.1,digit_call g l hu' hy ?_,?_⟩
  · rw [rest_digit hb' (hi b),hu,hβ];norm_num
    have hm := hh.2
    rw [hβ] at hm
    norm_num at hm
    omega
  intro a₁ ha₁
  have hp : 0 < (p.qPrimes.get i : ℤ) ∧ (p.qPrimes.get i : ℤ) < 2^30 := by
    have := g.primes i;omega
  have he' := digit_error hu' ha₁
  rw [rest_digit hb' (hi b),rest_lift h hz] at he'
  rw [rest_lift h hz] at he
  norm_num [GPV.normSq,hu,hb,hβ,Finset.sum_range_succ] at he'
  obtain ⟨_,_,_,_,_,_,_,ha',_,hf⟩ := ConcreteRange.small_digits hp (canonical_range g v i r)
    (lift_error hz ht) he he'
  rw [TailCalls]
  have hf' : |rest v (GPV.write (i,r,b) (GPV.write (i,r,z) D t) a₂) i r -
      a₁ * (p.betaG:ℤ)^u.val| ≤ 2^20 := by
    rw [rest_digit hb' (hi b),rest_lift h hz,hu,hb,hβ];norm_num;exact hf
  refine ⟨ha',returned hz (by rw [other_digit hu' hzu,other_digit hb' hzb,hi])
    (update_ok g hu' hi' hy ha' (by omega)) (by rwa [rest_digit hu' hi']) ?_⟩
  intro j _
  by_cases huj : j = u
  · subst j; rwa [same_digit hu']
  rw [other_digit hu' huj]
  by_cases hbj : j = b
  · subst j; rw [same_digit hb'];exact hh.1
  · rw [other_digit hb' hbj,hi];norm_num

end
end AdvancedEncryption.ExpLUT.Practical.FastWords

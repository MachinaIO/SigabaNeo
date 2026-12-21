import PE.ExpLUT.Practical.FastWords.Complex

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

/-- Left-to-right accumulation in increasing index order. -/
def accumulate (x : C) (f : Fin n → C) (S : Finset (Fin n)) : C :=
  (S.sort (· ≤ ·)).foldl (fun v i => v.plus (f i)) x

theorem accumulate_rel {x : C} {a : ℂ} (h : Rel x a) {f : Fin n → C} {g : Fin n → ℂ}
    (S : Finset (Fin n)) (hf : ∀ i ∈ S, Rel (f i) (g i))
    (hh : ∀ s : Finset (Fin n), ‖a + ∑ i ∈ s, g i‖ < 2^64) :
    Rel (accumulate x f S) (a + ∑ i ∈ S, g i) := by
  have aux (l : List (Fin n)) (hd : l.Nodup) (hs : ∀ i ∈ l, i ∈ S) :
      Rel (l.foldr (fun i v => v.plus (f i)) x) (a + ∑ i ∈ l.toFinset, g i) := by
    induction l with
    | nil => simpa using h
    | cons i l ih =>
      rw [List.nodup_cons] at hd
      have u := ih hd.2 (fun j hj => hs j (by simp [hj]))
      have eq : a + ∑ k ∈ (i::l).toFinset, g k = (a + ∑ k ∈ l.toFinset, g k) + g i := by
        rw [List.toFinset_cons,Finset.sum_insert (by simpa using hd.1)]
        abel
      rw [eq,List.foldr_cons]
      exact u.plus (hf i (hs i (by simp))) (eq ▸ hh (i::l).toFinset)
  simpa [accumulate,List.foldr_reverse] using
    aux (S.sort (· ≤ ·)).reverse (by simp) (by simp)

theorem sum_rel {f : Fin n → C} {g : Fin n → ℂ} (hf : ∀ i, Rel (f i) (g i))
    (hh : ∀ s : Finset (Fin n), ‖∑ i ∈ s, g i‖ < 2^64) :
    Rel (accumulate c0 f Finset.univ) (∑ i, g i) := by
  simpa only [zero_add] using accumulate_rel rel0 Finset.univ
    (fun i _ => hf i) (fun s => by rw [zero_add];exact hh s)

end
end AdvancedEncryption.ExpLUT.Practical.FastWords

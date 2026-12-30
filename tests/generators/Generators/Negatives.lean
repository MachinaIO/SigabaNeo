import SigabaNeoStd.Benchmarks.Entropy
import BenchFamilies.AvoidWord

/-!
# What the acceptance predicates refuse (spec tests L07, L10)

Kernel-checked negative facts about the trusted acceptance predicates on the bootstrap families
(python/tests/test_benchmark.py builds this module and checks these theorems with the trusted
commands' axiom policy):

* L07 (cryptanalysis): a zero-gain program and a too-expensive one are refused, and a task whose
  refutation claim is not strict (`c = k`) is unsolvable, so its solver target is false.
-/

namespace Generators.Negatives

open SigabaNeo SigabaNeo.Benchmark BenchFamilies

private def sqrtScale (c : ℚ) (hc : 0 < c) : Size .bound :=
  .exponential c (1/2) 0 hc (Or.inl (by decide +kernel))

private def doubleIndex : Subst := ⟨2,1,0,by decide,by decide⟩

-- Both rational claims have the same powers. Their coefficients straddle sqrt(2).
example : (sqrtScale 1 (by decide +kernel)).covers doubleIndex (sqrtScale (7/5) (by decide +kernel)) := by decide +kernel
example : ¬ (sqrtScale 1 (by decide +kernel)).covers doubleIndex (sqrtScale (3/2) (by decide +kernel)) := by decide +kernel

example : Size.linearExponent.covers ⟨1,1,1,by decide,by decide⟩
    (Size.exponential 1 1 1 (by decide) (Or.inl (by decide +kernel))) := by decide +kernel

/-! ### L07: cryptanalysis -/

theorem zero_gain_refused (x : Word) (M : ℕ → Program) (ε : ℝ)
    (hM : ∀ n, (M n).run [] = PMF.pure (avoided x.bits)) :
    ¬ AttackWitness (avoidAttack.problem x) avoidAttackBound ε M := by
  intro h
  obtain ⟨n, hg, -⟩ := h.exists
  change 0 < (avoidProblem (avoided x.bits)).gain (M n) at hg
  simp [avoidProblem_gain_of_pure (hM n)] at hg

theorem expensive_refused (x : Word) (M : ℕ → Program) (ε : ℝ)
    (hc : ∀ᶠ n in Filter.atTop,
      avoidAttackBound.bound ε n * (avoidAttack.problem x n).gain (M n) < (M n).cost) :
    ¬ AttackWitness (avoidAttack.problem x) avoidAttackBound ε M := by
  intro h
  obtain ⟨_, ⟨_, hle⟩, hlt⟩ := (h.and_eventually hc).exists
  exact hlt.not_ge hle

noncomputable def notStrict : AttackAdapter :=
  { avoidAttack with refutes := fun _ => some avoidAttackBound }

theorem not_strict_unsolvable (x : Word) : ¬ notStrict.SolvableAttack x := fun h =>
  (lt_irrefl avoidAttackBound) (h.1 _ rfl)

/-- Hence its solver target is false for every descriptor. -/
theorem not_strict_target_false (bits : List Bool) : ¬ Target notStrict.family bits := by
  unfold Target
  cases hd : notStrict.family.decode bits with
  | none => exact id
  | some x => exact not_strict_unsolvable x

/-! ### L10: metadata earns no entropy -/

/-- A word with one extra bit of metadata, encoded as that bit followed by the word. -/
def flagEncode (x : Word × Bool) : List Bool := x.2 :: x.1.bits

def flagDecode : List Bool → Option (Word × Bool)
  | [] => none
  | b :: w => (Word.decode w).map (·, b)

theorem flagDecode_encode (x : Word × Bool) : flagDecode (flagEncode x) = some x := by
  obtain ⟨w, b⟩ := x
  simp [flagEncode, flagDecode, show Word.decode w.bits = some w from Word.decode_encode w]

/-- Attack tasks whose extra bit only chooses the asymptotic attack bound. -/
noncomputable def boundOnly : AttackAdapter :=
  { Task := Word × Bool, encode := flagEncode, decode := flagDecode,
    decode_encode := flagDecode_encode,
    problem := fun x _ => avoidProblem (avoided x.1.bits), bound := fun x => if x.2 then avoidAttackRefutes else avoidAttackBound,
    refutes := fun _ => none }

/-- The fixed word of the metadata-only generators. -/
def word1 : Word := ⟨[true], by simp [Word.maxLen]⟩

/-- A generator whose seed only sets metadata. -/
def metaGen (_ : Fin 1) (r : Seed 1) : Word × Bool := (word1, r 0)

theorem bound_only_not_certified : ¬ Certified boundOnly.family 1 1 1 metaGen :=
  boundOnly.not_certified_of_problem_const one_pos 0 fun _ _ => rfl

end Generators.Negatives

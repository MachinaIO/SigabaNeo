import SigabaNeoStd.Benchmarks.Entropy
import SigabaNeoStd.Benchmarks.Families.PerfectCipherDesign
import SigabaNeoStd.Benchmarks.Families.AvoidWordDesign
import SigabaNeoStd.Benchmarks.Families.AvoidWordAttack

/-!
# What the acceptance predicates refuse (spec tests L06, L07, L10)

Kernel-checked negative facts about the trusted acceptance predicates on the bootstrap families
(python/tests/test_benchmark.py builds this module and checks these theorems with the trusted
commands' axiom policy):

* L06 (design): a submission over the cap, one whose implementation violates the task's
  proposition, and one with an inflated premise are all refused; `Spec` alone does not solve a
  task.
* L07 (cryptanalysis): a zero-gain machine and a too-expensive one are refused, and a task whose
  refutation claim is not strict (`c = k`) is unsolvable, so its solver target is false.
* L10: a generator that varies only the cap (design) or only the bound `c` (attack) is not
  certified for any `h > 0`.
-/

namespace Generators.Negatives

open SigabaNeo SigabaNeo.Benchmark SigabaNeo.Benchmark.Fixture

/-! ### L06: design -/

/-- Even below a generous cap, the halting machine cannot claim a growing exact rate. -/
theorem inflated_cost_refused (x : Word) :
    ¬ Spec (avoidDesign.primitive x) avoidDesign.registry
      ⟨fun _ => haltImpl, fun _ => [], avoidDesignCap⟩ := by
  intro hs
  have ht : TightCost (fun _ => haltMachine.cost) avoidDesignCap := hs.2
  exact ht.not_bounded haltMachine.cost (Filter.Eventually.of_forall fun _ => le_rfl)

/-- In this fixture the one-time pad handles messages of length n at index n.
The test deliberately sets the cap one degree below the verified quadratic cost. -/
private def growingCipher : DesignAdapter :=
  { PerfectCipher.perfectCipher with
    params := fun _ n => Foundations.OTP.params n n
    prop := fun i t ps impl => (Foundations.Cipher ps).prop i t impl
    cap := fun _ => Growth.polynomial 1 (by decide) }

theorem spec_without_cap (x : growingCipher.Task) :
    let u := Foundations.OTP.linearLengthSubmission growingCipher.registry
    Spec (growingCipher.primitive x) growingCipher.registry u ∧
      ¬ growingCipher.AcceptDesign x u := by
  refine ⟨Foundations.OTP.linearLength_spec _, fun h => ?_⟩
  exact (by decide : ¬ ((Growth.polynomial 2 (by decide) : Growth) : CostRate) ≤
    ((Growth.polynomial 1 (by decide) : Growth) : CostRate)) h.2.2

/-- An implementation that violates the task's proposition (it outputs the forbidden word) is
refused whatever it claims, when it names no premise. -/
theorem wrong_implementation_refused (x : Word) (u : Submission (avoidDesign.primitive x)
    avoidDesign.registry) (hdeps : ∀ i, u.deps i = [])
    (hbad : ¬ avoidDesign.SemanticAccept x u.impl) : ¬ avoidDesign.AcceptDesign x u :=
  fun h => hbad fun i => h.1.1 i (by simp [hdeps i])

/-- A design family like `avoidDesign`, with one registered assumption at pinned polynomial degree three. -/
noncomputable def oneAssumption : Assumption := ⟨Unit, fun _ _ => avoidProblem [true], fun _ => Growth.polynomial 3 (by decide)⟩

noncomputable def withRegistry : DesignAdapter :=
  { avoidDesign with registry := Registry.of (fun _ : Unit => oneAssumption),
                     strength := Registry.initial (fun _ : Unit => oneAssumption) }

/-- A premise asking for degree four of an assumption pinned at degree three is invalid: the submission is
refused even if its `Spec` were proved. -/
theorem inflated_premise_refused (x : Word)
    (u : Submission (withRegistry.primitive x) withRegistry.registry)
    (hd : ⟨(), (), ⟨1, 1, 0, by decide, by decide⟩, Growth.polynomial 4 (by decide)⟩ ∈ u.deps ()) : ¬ withRegistry.AcceptDesign x u := fun h => by
  have hv := h.2.1 () _ hd
  exact (by decide +kernel : ¬ (Growth.polynomial 3 (by decide)).covers
    ⟨1, 1, 0, by decide, by decide⟩ (Growth.polynomial 4 (by decide))) hv

private def sqrtScale (c : ℚ) (hc : 0 < c) : Growth :=
  ⟨c, 1/2, 0, hc, Or.inl (by decide +kernel)⟩

private def doubleIndex : Subst := ⟨2,1,0,by decide,by decide⟩

-- Both rational claims have the same powers. Their coefficients straddle sqrt(2).
example : (sqrtScale 1 (by decide +kernel)).covers doubleIndex (sqrtScale (7/5) (by decide +kernel)) := by decide +kernel
example : ¬ (sqrtScale 1 (by decide +kernel)).covers doubleIndex (sqrtScale (3/2) (by decide +kernel)) := by decide +kernel

example : Growth.linearExponent.covers ⟨1,1,1,by decide,by decide⟩
    ⟨1,1,1,by decide,Or.inl (by decide +kernel)⟩ := by decide +kernel

/-! ### L07: cryptanalysis -/

theorem zero_gain_refused (x : Word) (M : ℕ → Machine) (ε : ℝ)
    (hM : ∀ n, (M n).run [] = PMF.pure x.bits) :
    ¬ AttackWitness (avoidAttack.problem x) avoidAttackBound ε M := by
  intro h
  obtain ⟨n, hg, -⟩ := h.exists
  change 0 < (avoidProblem x.bits).gain (M n) at hg
  simp [avoidProblem_gain_of_pure (hM n)] at hg

theorem expensive_refused (x : Word) (M : ℕ → Machine) (ε : ℝ)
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

/-- Design tasks whose extra bit only chooses the asymptotic cap. -/
def capOnly : DesignAdapter where
  Task := Word × Bool
  encode := flagEncode
  decode := flagDecode
  decode_encode := flagDecode_encode
  Alg := Unit
  sig := avoidSig
  Params := List Bool
  params x _ := x.1.bits
  encodeParams := id
  PropIndex := Unit
  target _ := Growth.linearExponent
  prop i _ p I := ∀ n, avoidProp i (p n) (I n)
  cost _ I := (I.machine ()).cost
  registry := emptyRegistry
  strength := emptyStrength
  cap x := if x.2 then Growth.linearExponent else avoidDesignCap

/-- Attack tasks whose extra bit only chooses the asymptotic attack bound. -/
noncomputable def boundOnly : AttackAdapter :=
  { Task := Word × Bool, encode := flagEncode, decode := flagDecode,
    decode_encode := flagDecode_encode,
    problem := fun x _ => avoidProblem x.1.bits, bound := fun x => if x.2 then avoidAttackRefutes else avoidAttackBound,
    refutes := fun _ => none }

/-- The fixed word of the metadata-only generators. -/
def word1 : Word := ⟨[true], by simp [Word.maxLen]⟩

/-- A generator whose seed only sets metadata. -/
def metaGen (_ : Fin 1) (r : Seed 1) : Word × Bool := (word1, r 0)

theorem cap_only_not_certified : ¬ Certified capOnly.family 1 1 1 metaGen :=
  capOnly.not_certified_of_params_const one_pos 0 (fun _ _ => rfl) (fun _ _ => rfl)

theorem bound_only_not_certified : ¬ Certified boundOnly.family 1 1 1 metaGen :=
  boundOnly.not_certified_of_problem_const one_pos 0 fun _ _ => rfl

end Generators.Negatives

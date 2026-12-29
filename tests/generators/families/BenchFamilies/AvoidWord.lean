import SigabaNeo.Trusted.Benchmark

/-!
# Bootstrap fixture family: "avoid a word" (attack)

BOOTSTRAP FIXTURE for the tests of the certified-generator gate (`python/tests/test_benchmark.py`),
not a research benchmark. It plays the part of a reviewed family: the gate requires a family
declared outside the workspace that holds the generators, so this package is built apart from them.
It is a synthetic search problem, not a registered assumption, and changes no strength.

A task is a word `w` (`Word`). Its problem, at every index, is the search problem with the single
instance `[]` whose solutions are the words other than `avoided w`, the zero word of length
`code w = encode w + 1` (`avoidProblem`). Every attack bound is degree one and every refutation
target is degree two.

* `haltProgram`: the circuit program with no algorithm. Its run fails at once and outputs the empty
  word (`haltProgram_run`); its cost is `1` (`haltProgram_cost`).
* `zerosProgram n`: the circuit with one output buffer of `κ` one-bit elements and an empty body, at
  `κ = n`. It outputs the zero word of length `n` (`zerosProgram_run`).
* `avoidAttack_solvable`: every task is solved by `haltProgram` (gain `1`, cost `1`).
* `avoidAttack_sameProblem`: two tasks are the same problem only if their words are equal (probe:
  `zerosProgram (code w)` has gain `0` on the task `w` and `1` on every other).
-/

namespace BenchFamilies

open SigabaNeo SigabaNeo.Benchmark SigabaNeo.Circuit

/-! ### Words -/

/-- The longest word of a task. -/
def Word.maxLen : ℕ := 128

/-- A bit word of at most `Word.maxLen` bits. -/
structure Word where
  /-- The bits. -/
  bits : List Bool
  /-- They are bounded. -/
  bounded : bits.length ≤ Word.maxLen

namespace Word

theorem ext' {x y : Word} (h : x.bits = y.bits) : x = y := by
  cases x; cases y; cases h; rfl

/-- The serialization: the bits themselves. -/
def encode (x : Word) : List Bool := x.bits

/-- Words of at most `maxLen` bits are tasks. -/
def decode (w : List Bool) : Option Word :=
  if h : w.length ≤ maxLen then some ⟨w, h⟩ else none

theorem decode_encode (x : Word) : decode (encode x) = some x := by
  simp [decode, encode, x.bounded]

end Word

/-! ### Two circuit programs -/

/-- The circuit with no algorithm. -/
def haltCircuit : Implementation := { name := "halt", buffers := [], algorithms := [] }

/-- The program whose run fails at once. -/
def haltProgram : Program := ⟨haltCircuit, "halt", 0⟩

/-- It outputs the empty word. -/
theorem haltProgram_run (x : List Bool) : haltProgram.run x = PMF.pure [] := by
  simp [Program.run, Program.runWith, Program.runOracle, haltProgram, haltCircuit,
    Implementation.algorithm?]

/-- Its cost: no work and an empty description. -/
theorem haltProgram_cost : haltProgram.cost = 1 := by decide

/-- The circuit that outputs its zero-initialized buffer of `κ` one-bit elements. -/
def zerosCircuit : Implementation :=
  { name := "zeros", buffers := [⟨"out", .kappa, .const 1⟩],
    algorithms := [⟨"zeros", [], ["out"], .seq []⟩] }

/-- The program that outputs the zero word of length `n`. -/
def zerosProgram (n : ℕ) : Program := ⟨zerosCircuit, "zeros", n⟩

theorem zerosProgram_run (n : ℕ) (x : List Bool) :
    (zerosProgram n).run x = PMF.pure (List.replicate n false) := by
  simp [Program.run, Program.runWith, Program.runOracle, zerosProgram, zerosCircuit,
    Implementation.algorithm?, Implementation.run, Program.shapes, Program.wordIn, guardM,
    Implementation.body, Node.expand, Node.inline, Node.inlineAll, Node.run, Node.runAll,
    Implementation.sizeEnv, Size.eval, Store.get, Implementation.widthOf,
    Implementation.resolve, Implementation.buffer?, Program.wordOf, Program.raw]
  have h0 : Component.bitsBE 1 0 = [false] := rfl
  congr 1
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, h0, ih]

/-! ### The family -/

/-- A positive code of a word, injective. -/
def code (w : List Bool) : ℕ := Encodable.encode w + 1

/-- The word a task forbids: the zero word of length `code w`. -/
def avoided (w : List Bool) : List Bool := List.replicate (code w) false

theorem avoided_injective : Function.Injective avoided := fun w v h => by
  have := congrArg List.length h
  simp only [avoided, List.length_replicate, code, Nat.add_right_cancel_iff] at this
  exact Encodable.encode_injective this

theorem avoided_ne_nil (w : List Bool) : avoided w ≠ [] := by
  simp [avoided, code]

/-- Output a word other than `v` (on the empty instance). -/
noncomputable def avoidProblem (v : List Bool) : Problem := .search (PMF.pure ([], {u | u ≠ v}))

/-- The bound `c` of every task. -/
def avoidAttackBound := Growth.polynomial 1 (by decide)

/-- The strength every task claims to refute. -/
def avoidAttackRefutes := Growth.polynomial 2 (by decide)

/-- The adapter of the family. -/
noncomputable def avoidAttack : AttackAdapter where
  Task := Word
  encode := Word.encode
  decode := Word.decode
  decode_encode := Word.decode_encode
  problem x _ := avoidProblem (avoided x.bits)
  bound _ := avoidAttackBound
  refutes _ := some avoidAttackRefutes

/-- The family "avoid a word" (attack). -/
noncomputable def avoidAttackFamily : Family := avoidAttack.family

/-- The same tasks with no refutation claim: another family, for the solver checks. -/
noncomputable def avoidBoundFamily : Family := { avoidAttack with refutes := fun _ => none }.family

/-- The gain on `avoidProblem v`: the probability of an output other than `v` on `[]`. -/
theorem avoidProblem_gain (v : List Bool) (P : Program) :
    (avoidProblem v).gain P = ((P.run []).toOuterMeasure {u | u ≠ v}).toReal := by
  simp only [avoidProblem, Problem.gain, Program.solveProb]
  rw [tsum_eq_single ([], {u | u ≠ v})]
  · rw [PMF.pure_apply_self, one_mul]
  · intro z hz
    rw [PMF.pure_apply_of_ne _ _ hz, zero_mul]

/-- The gain of a program with the point output `u`: `1` if `u ≠ v`, else `0`. -/
theorem avoidProblem_gain_of_pure {v u : List Bool} {P : Program} (hP : P.run [] = PMF.pure u) :
    (avoidProblem v).gain P = if u ≠ v then 1 else 0 := by
  rw [avoidProblem_gain, hP, PMF.toOuterMeasure_pure_apply]
  split_ifs <;> simp_all

/-- `haltProgram` has gain `1` on every task. -/
theorem avoidAttack_gain_halt (w : List Bool) :
    (avoidProblem (avoided w)).gain haltProgram = 1 := by
  rw [avoidProblem_gain_of_pure (haltProgram_run [])]
  simp [Ne.symm (avoided_ne_nil w)]

/-- Every task is solved by `haltProgram`: gain `1`, cost `1`, and the refutation claim is
strict. -/
theorem avoidAttack_solvable (x : Word) : avoidAttackFamily.Solvable x := by
  refine ⟨fun k hk => ?_, ?_⟩
  · cases hk
    show avoidAttackBound < avoidAttackRefutes
    decide
  · intro ε hε
    refine ⟨fun _ => haltProgram, Filter.Eventually.frequently ?_⟩
    filter_upwards [(avoidAttackBound.bound_top hε).eventually_ge_atTop 1] with n hn
    change 0 < (avoidProblem (avoided x.bits)).gain haltProgram ∧
      (haltProgram.cost : ℝ) ≤ avoidAttackBound.bound ε n *
        (avoidProblem (avoided x.bits)).gain haltProgram
    simpa [avoidAttack_gain_halt, haltProgram_cost] using hn

/-- Two tasks are the same problem only if their words are equal. -/
theorem avoidAttack_sameProblem {x y : Word} (h : avoidAttackFamily.SameProblem x y) : x = y := by
  have he := h 0 (zerosProgram (code x.bits))
  change (avoidProblem (avoided x.bits)).gain _ = (avoidProblem (avoided y.bits)).gain _ at he
  rw [avoidProblem_gain_of_pure (zerosProgram_run _ []),
    avoidProblem_gain_of_pure (zerosProgram_run _ [])] at he
  apply Word.ext'
  by_contra hne
  have hc : code y.bits ≠ code x.bits := fun h' =>
    hne (avoided_injective (by simp only [avoided, h'])).symm
  simp [avoided] at he
  exact hc he.symm

/-- The solver's target is the solvability of the decoded task. -/
theorem target_iff {F : Family} {bits : List Bool} {x : F.Task} (h : F.decode bits = some x) :
    Target F bits ↔ F.Solvable x := by
  unfold Target
  rw [h]

/-- The solver's target for a word of at most `Word.maxLen` bits. -/
theorem avoidAttack_target {bits : List Bool} (hlen : bits.length ≤ Word.maxLen) :
    Target avoidAttackFamily bits :=
  (target_iff (F := avoidAttackFamily) (x := ⟨bits, hlen⟩) (by simp [avoidAttackFamily,
    AttackAdapter.family, avoidAttack, Word.decode, hlen])).mpr (avoidAttack_solvable _)

end BenchFamilies

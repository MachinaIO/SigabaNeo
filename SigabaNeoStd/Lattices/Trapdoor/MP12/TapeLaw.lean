import SigabaNeoStd.Probability.Coins
import SigabaNeoStd.Lattices.Trapdoor.MP12.Tape
import SigabaNeoStd.Lattices.Trapdoor.MP12.VonNeumann
import SigabaNeoStd.Lattices.Trapdoor.MP12.Dyadic.Defs

/-!
# The law of the fixed tape of the finite scalar Gaussian

Reading a uniform tape of `tapeBits X` bits with `readTape X` gives exactly the
distribution `draw X (testLaw X) (retries X)`. The test `testLaw X v` is von Neumann's
comparison chain of `4*X` triples below `2^(2*X)` at the argument `v`.

The proof uses independent fields of a uniform tape for each exponential
test, the tests of one proposal and the bounded retry loop.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12.Dyadic

open Cslib Cslib.Probability SigabaNeo.Tape SigabaNeo.CoinBlocks
noncomputable section

/-! ### The tape of the finite Gaussian -/

/-- The exponential test at the argument `v`. It is von Neumann's chain of `4*X`
triples of uniform numbers below `2^(2*X)`. -/
def testLaw (X v : ℕ) : PMF Bool :=
  (VonNeumann.triples (2 ^ (2 * X)) (4 * X)).map (VonNeumann.run v (2 ^ (2 * X)))

theorem testLaw_accurate (X : ℕ) (hX : 224 ≤ X) : Accurate X (testLaw X) := fun v hv ↦
  VonNeumann.abs_map_run_triples_sub_exp_le X hX v hv

/-- A slice of `j` triples of `h` bits runs von Neumann's chain. -/
theorem evenRun_law (h m : ℕ) : ∀ j a : ℕ,
    (BitString.uniformList (j * tripleBits h)).map (evenRun h m j a) =
      (VonNeumann.triples (2 ^ h) j).map (VonNeumann.run m a)
  | 0, a => by
    simp [evenRun, PMF.pure_map]
  | j + 1, a => by
    have hlen : (j + 1) * tripleBits h = h + (h + (h + j * tripleBits h)) := by
      unfold tripleBits
      ring
    rw [hlen]
    refine (uniformList_map_split₃ h h h (j * tripleBits h) (fun c₁ c₂ c₃ rest ↦
      if bitsVal c₁ < m ∧ bitsVal c₂ < m ∧ bitsVal c₃ < a then
        !(evenRun h m j (bitsVal c₃) rest) else true)).trans ?_
    have hin : ∀ c₁ c₂ c₃ : List Bool,
        (BitString.uniformList (j * tripleBits h)).map (fun rest ↦
          if bitsVal c₁ < m ∧ bitsVal c₂ < m ∧ bitsVal c₃ < a then
            !(evenRun h m j (bitsVal c₃) rest) else true) =
        ((VonNeumann.triples (2 ^ h) j).map (VonNeumann.run m (bitsVal c₃))).map
          (fun b ↦ if bitsVal c₁ < m ∧ bitsVal c₂ < m ∧ bitsVal c₃ < a then !b else true) := by
      intro c₁ c₂ c₃
      rw [← evenRun_law h m j, PMF.map_comp]
      rfl
    simp only [hin]
    refine (uniformList_bind_bitsVal₃ h (fun u v r ↦
      ((VonNeumann.triples (2 ^ h) j).map (VonNeumann.run m r)).map
        (fun b ↦ if u < m ∧ v < m ∧ r < a then !b else true))).trans ?_
    rw [VonNeumann.triples_succ_bind]
    simp only [PMF.map_bind, PMF.map_comp, PMF.pure_map, Function.comp_def,
      VonNeumann.run_cons, VonNeumann.step, decide_eq_true_eq]
    rfl

/-- The fields of `count` tests are independent tests at the same argument. -/
theorem tests_law (X m : ℕ) : ∀ count : ℕ,
    (BitString.uniformList (count * testBits X)).map (tests X m count) =
      allTests (testLaw X) m count
  | 0 => by
    simp [tests, allTests, PMF.pure_map]
  | count + 1 => by
    have ht : testLaw X m = (BitString.uniformList (testBits X)).map
        (evenRun (2 * X) m (4 * X) (2 ^ (2 * X))) :=
      (evenRun_law (2 * X) m (4 * X) (2 ^ (2 * X))).symm
    rw [show (count + 1) * testBits X = testBits X + count * testBits X by ring]
    refine (uniformList_map_split (testBits X) (count * testBits X) (fun a b ↦
      evenRun (2 * X) m (4 * X) (2 ^ (2 * X)) a && tests X m count b)).trans ?_
    rw [allTests, ht, ← tests_law X m count, PMF.bind_map]
    simp only [PMF.bind_map, Function.comp_def]
    rfl

/-- One proposal read from its fields. -/
theorem attempt_law (X : ℕ) :
    (BitString.uniformList (attemptBits X)).map (attemptVal X) = attempt X (testLaw X) := by
  have hlen : attemptBits X = 1 + (magnitudeBits X + X * testBits X) := Nat.add_assoc _ _ _
  obtain ⟨g, hg⟩ : ∃ g : List Bool → List Bool → Option ℤ, g = fun s r ↦
      if tests X (bitsVal ((r.take (magnitudeBits X)).take (2 * X))) X
          (r.drop (magnitudeBits X)) then
        some (point (s.headD false) (bitsVal (r.take (magnitudeBits X)))) else none := ⟨_, rfl⟩
  have hf : attemptVal X = fun cs ↦ g (cs.take 1) (cs.drop 1) := by
    subst hg
    funext cs
    cases cs <;> simp [attemptVal, point, Nat.add_comm 1 (magnitudeBits X)]
  rw [hlen, hf, uniformList_map_split 1 _ g]
  subst hg
  have hin : ∀ s : List Bool,
      (BitString.uniformList (magnitudeBits X + X * testBits X)).map (fun r ↦
        if tests X (bitsVal ((r.take (magnitudeBits X)).take (2 * X))) X
            (r.drop (magnitudeBits X)) then
          some (point (s.headD false) (bitsVal (r.take (magnitudeBits X)))) else none) =
      (PMF.uniformOfFintype (Fin (W X))).bind fun m ↦
        (allTests (testLaw X) (high X m) X).bind fun ok ↦
          PMF.pure (if ok then some (point (s.headD false) m) else none) := by
    intro s
    refine (uniformList_map_split (magnitudeBits X) (X * testBits X) (fun mag ts ↦
      if tests X (bitsVal (mag.take (2 * X))) X ts then
        some (point (s.headD false) (bitsVal mag)) else none)).trans ?_
    have hmag : ∀ mag ∈ (BitString.uniformList (magnitudeBits X)).support,
        (BitString.uniformList (X * testBits X)).map (fun ts ↦
          if tests X (bitsVal (mag.take (2 * X))) X ts then
            some (point (s.headD false) (bitsVal mag)) else none) =
        (allTests (testLaw X) (high X (bitsVal mag)) X).bind fun ok ↦
          PMF.pure (if ok then some (point (s.headD false) (bitsVal mag)) else none) := by
      intro mag hmag
      have hl := BitString.length_of_mem_support_uniformList hmag
      have hh : bitsVal (mag.take (2 * X)) = high X (bitsVal mag) := by
        rw [bitsVal_take, hl, high, magnitudeBits, Nat.add_sub_cancel]
      rw [hh, ← tests_law X (high X (bitsVal mag)) X, PMF.bind_map]
      rfl
    refine (Cslib.Probability.PMF.bind_congr_on_support _ _ _ hmag).trans ?_
    exact uniformList_bind_bitsVal (magnitudeBits X) (fun m ↦
      (allTests (testLaw X) (high X m) X).bind fun ok ↦
        PMF.pure (if ok then some (point (s.headD false) m) else none))
  simp only [hin]
  exact uniformList_one_bind (fun sign ↦ (PMF.uniformOfFintype (Fin (W X))).bind fun m ↦
    (allTests (testLaw X) (high X m) X).bind fun ok ↦
      PMF.pure (if ok then some (point sign m) else none))

/-- The retry loop over the proposals of a tape. -/
theorem readAttempts_law (X : ℕ) : ∀ n : ℕ,
    (BitString.uniformList (n * attemptBits X)).map (readAttempts X n) =
      draw X (testLaw X) n
  | 0 => by
    simp [readAttempts, draw, PMF.pure_map]
  | n + 1 => by
    rw [show (n + 1) * attemptBits X = attemptBits X + n * attemptBits X by ring]
    refine (uniformList_map_split (attemptBits X) (n * attemptBits X) (fun a b ↦
      match attemptVal X a with
      | some z => z
      | none => readAttempts X n b)).trans ?_
    rw [draw, ← attempt_law, ← readAttempts_law X n, PMF.bind_map]
    congr 1
    funext a
    simp only [Function.comp_def]
    cases attemptVal X a with
    | none => rfl
    | some z => exact PMF.map_const _ _

/-- **The fixed tape samples the finite Gaussian draw exactly.** -/
theorem readTape_law (X : ℕ) :
    (Cslib.BitString.uniformList (tapeBits X)).map (readTape X) =
      draw X (testLaw X) (retries X) :=
  readAttempts_law X (8 * X * X)

end
end SigabaNeo.Lattices.Trapdoor.MP12.Dyadic

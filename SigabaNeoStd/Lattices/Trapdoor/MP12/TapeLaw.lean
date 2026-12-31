import SigabaNeoStd.Lattices.Trapdoor.MP12.Tape
import SigabaNeoStd.Lattices.Trapdoor.MP12.VonNeumann
import SigabaNeoStd.Lattices.Trapdoor.MP12.Dyadic.Defs

/-!
# The law of the fixed tape of the finite scalar Gaussian

Reading a uniform tape of `tapeBits X` bits with `readTape X` gives exactly the
distribution `draw X (testLaw X) (retries X)`. The test `testLaw X v` is von Neumann's
comparison chain of `4*X` triples below `2^(2*X)` at the argument `v`.

The first part is generic. A uniform word read as a big-endian number is uniform
below a power of two, and a uniform tape splits into independent uniform fields.
The second part follows the fields of the tape: one exponential test, the X tests
of a proposal, one proposal and the bounded retry loop.
-/

namespace SigabaNeo.Lattices.Trapdoor.MP12.Dyadic

open Cslib Cslib.Probability SigabaNeo.Tape
noncomputable section

/-! ### Big-endian values of uniform words -/

/-- Words of equal length with equal big-endian values are equal. -/
theorem bitsVal_injective :
    ∀ a b : List Bool, a.length = b.length → bitsVal a = bitsVal b → a = b
  | [], [], _, _ => rfl
  | [], _ :: _, h, _ => by simp at h
  | _ :: _, [], h, _ => by simp at h
  | x :: xs, y :: ys, h, hv => by
    have hl : xs.length = ys.length := by simpa using h
    have h1 := bitsVal_lt xs
    have h2 := bitsVal_lt ys
    simp only [bitsVal, hl] at hv
    rw [hl] at h1
    generalize 2 ^ ys.length = p at h1 h2 hv
    have hxy : x = y ∧ bitsVal xs = bitsVal ys := by
      cases x <;> cases y <;> simp at hv ⊢ <;> omega
    rw [hxy.1, bitsVal_injective xs ys hl hxy.2]

/-- The value of a concatenation. -/
theorem bitsVal_append (a b : List Bool) :
    bitsVal (a ++ b) = bitsVal a * 2 ^ b.length + bitsVal b := by
  induction a with
  | nil => simp [bitsVal]
  | cons x a ih =>
    simp only [List.cons_append, bitsVal, List.length_append, ih, pow_add]
    ring

/-- A prefix holds the high bits. -/
theorem bitsVal_take (k : ℕ) (l : List Bool) :
    bitsVal (l.take k) = bitsVal l / 2 ^ (l.length - k) := by
  have h := bitsVal_append (l.take k) (l.drop k)
  have hlt := bitsVal_lt (l.drop k)
  rw [List.take_append_drop, List.length_drop] at h
  rw [List.length_drop] at hlt
  rw [h, Nat.add_comm, Nat.add_mul_div_right _ _ (Nat.pow_pos (by norm_num)),
    Nat.div_eq_of_lt hlt, Nat.zero_add]

/-- `k` bits, most significant first, as a number below `2^k`. -/
def wordEquiv (k : ℕ) : (Fin k → Bool) ≃ Fin (2 ^ k) :=
  Equiv.ofBijective
    (fun b ↦ ⟨bitsVal (List.ofFn b), by simpa using bitsVal_lt (List.ofFn b)⟩)
    ((Fintype.bijective_iff_injective_and_card _).2
      ⟨fun a b h ↦ List.ofFn_injective
        (bitsVal_injective _ _ (by simp) (by simpa using congrArg Fin.val h)), by simp⟩)

/-- The big-endian value of `k` uniform bits is uniform below `2^k`. -/
theorem uniformList_map_bitsVal (k : ℕ) :
    (BitString.uniformList k).map bitsVal =
      (PMF.uniformOfFintype (Fin (2 ^ k))).map Fin.val := by
  rw [← PMF.uniformOfFintype_map_equiv (wordEquiv k), BitString.uniformList, PMF.map_comp,
    PMF.map_comp]
  rfl

/-- A continuation that reads a uniform word only through its value. -/
theorem uniformList_bind_bitsVal {α : Type*} (k : ℕ) (F : ℕ → PMF α) :
    (BitString.uniformList k).bind (fun c ↦ F (bitsVal c)) =
      (PMF.uniformOfFintype (Fin (2 ^ k))).bind fun u ↦ F u.val := by
  have h := congrArg (fun p ↦ p.bind F) (uniformList_map_bitsVal k)
  simpa only [PMF.bind_map, Function.comp_def] using h

/-- Three uniform words of the same length read through their values. -/
theorem uniformList_bind_bitsVal₃ {α : Type*} (k : ℕ) (F : ℕ → ℕ → ℕ → PMF α) :
    ((BitString.uniformList k).bind fun c₁ ↦ (BitString.uniformList k).bind fun c₂ ↦
        (BitString.uniformList k).bind fun c₃ ↦ F (bitsVal c₁) (bitsVal c₂) (bitsVal c₃)) =
      (PMF.uniformOfFintype (Fin (2 ^ k))).bind fun u ↦
        (PMF.uniformOfFintype (Fin (2 ^ k))).bind fun v ↦
          (PMF.uniformOfFintype (Fin (2 ^ k))).bind fun r ↦ F u.val v.val r.val := by
  rw [uniformList_bind_bitsVal k (fun u ↦ (BitString.uniformList k).bind fun c₂ ↦
    (BitString.uniformList k).bind fun c₃ ↦ F u (bitsVal c₂) (bitsVal c₃))]
  congr 1
  funext u
  rw [uniformList_bind_bitsVal k (fun v ↦
    (BitString.uniformList k).bind fun c₃ ↦ F u.val v (bitsVal c₃))]
  congr 1
  funext v
  exact uniformList_bind_bitsVal k _

/-- One uniform bit read through its head. -/
theorem uniformList_one_bind {α : Type*} (F : Bool → PMF α) :
    (BitString.uniformList 1).bind (fun c ↦ F (c.headD false)) =
      (PMF.uniformOfFintype Bool).bind F := by
  rw [BitString.uniformList_succ, PMF.bind_bind]
  simp [PMF.pure_map]

/-! ### Fields of a uniform tape -/

/-- A function of a prefix and the rest reads two independent uniform words. -/
theorem uniformList_map_split {α : Type*} (a b : ℕ) (g : List Bool → List Bool → α) :
    (BitString.uniformList (a + b)).map (fun cs ↦ g (cs.take a) (cs.drop a)) =
      (BitString.uniformList a).bind fun x ↦ (BitString.uniformList b).map (g x) :=
  BitString.uniformList_bind_split a b (fun x y ↦ PMF.pure (g x y))

/-- A function of three leading fields and the rest. -/
theorem uniformList_map_split₃ {α : Type*} (a b c d : ℕ)
    (g : List Bool → List Bool → List Bool → List Bool → α) :
    (BitString.uniformList (a + (b + (c + d)))).map
        (fun cs ↦ g (cs.take a) ((cs.drop a).take b) ((cs.drop (a + b)).take c)
          (cs.drop (a + b + c))) =
      (BitString.uniformList a).bind fun x ↦ (BitString.uniformList b).bind fun y ↦
        (BitString.uniformList c).bind fun z ↦ (BitString.uniformList d).map (g x y z) := by
  have h₁ := uniformList_map_split a (b + (c + d))
    (fun x r ↦ g x (r.take b) ((r.drop b).take c) ((r.drop b).drop c))
  have e : (fun cs : List Bool ↦ g (cs.take a) ((cs.drop a).take b) ((cs.drop (a + b)).take c)
      (cs.drop (a + b + c))) = fun cs ↦ g (cs.take a) ((cs.drop a).take b)
        (((cs.drop a).drop b).take c) (((cs.drop a).drop b).drop c) := by
    funext cs
    simp only [List.drop_drop]
  rw [e, h₁]
  congr 1
  funext x
  rw [uniformList_map_split b (c + d) (fun y r ↦ g x y (r.take c) (r.drop c))]
  congr 1
  funext y
  exact uniformList_map_split c d (g x y)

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

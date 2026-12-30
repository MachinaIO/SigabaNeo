import FE

/-! Regression tests for the FE signature, adaptive queries and uniform compactness. -/

namespace AdvancedCryptography.Tests.FunctionalEncryption

open SigabaNeo SigabaNeo.DSL SigabaNeo.Primitives

#sigaba_show FE

private abbrev space := fun _ : ℕ ↦ Bool
private abbrev targetBound : FE.QueryBound := .growth Growth.linearExponent
private noncomputable def half : Set.Ico (0 : ℝ) 1 := ⟨1 / 2, by constructor <;> norm_num⟩

-- The low bit selects the identity or constant false. The description width grows quartically.
private def width (k : ℕ) : ℕ := ((k + 2) ^ 2) ^ 2 - 1

private def functions (k : ℕ) : FunctionClass Bool Bool where
  Desc := BitVec (width k)
  eval f x := f.getLsbD 0 && x

private noncomputable def testPrimitive (publicKey : Bool) (pre post : FE.QueryBound) :=
  FE publicKey pre post space space functions growth(2 ^ κ) growth(2 ^ κ) half 1 []

example : (testPrimitive true targetBound targetBound).oracles = [] := rfl
example (publicKey : Bool) (pre post : FE.QueryBound) (k : ℕ) :
    (testPrimitive publicKey pre post).encodeParams k = FE.paramsWord pre post k := rfl
example (k : ℕ) :
    (testPrimitive true targetBound targetBound).encodeParams k =
      encodeTuple [List.replicate k true, [], []] := rfl
example (k : ℕ) :
    (testPrimitive false (.aprioriConst 1) .zero).encodeParams k =
      encodeTuple [List.replicate k true, [true], []] := rfl
example (k : ℕ) :
    (testPrimitive true (.apriori id) (.aprioriConst 2)).encodeParams k =
      encodeTuple [List.replicate k true, List.replicate k true, [true, true]] := rfl
example : FE.sig .setup = ⟨"setup", [], ["ek", "msk"], true⟩ := rfl
example : FE.sig .enc = ⟨"enc", ["ek", "x"], ["ct"], true⟩ := rfl
example : FE.sig .keyGen = ⟨"keyGen", ["msk", "f"], ["fsk"], true⟩ := rfl
example : FE.sig .dec = ⟨"dec", ["fsk", "f", "ct"], ["y"], false⟩ := rfl

-- Pin both checks to the oracle bodies. Reading the issued list when declaring the
-- challenge would silently accept pre-challenge keys that distinguish the messages.
private noncomputable def gameWithSetup (publicKey : Bool) (pre post : FE.QueryBound)
    (impl : ℕ → Impl FE.sig) (k : ℕ) (b : Bool) (setup : AlgCall (Bits × Bits)) : Prog Unit :=
  let pw := FE.paramsWord pre post k
  let F := functions k
  let readState (p : Prog Unit) := Prog.readVar (β := List F.Desc) 0 fun _ ↦
    Prog.readVar (β := Option (Bool × Bool)) 1 fun _ ↦ p
  Drawable.prog setup fun (ek, msk) ↦
    let key := Body.args fun f : F.Desc ↦
      let answer := Answerable.answer (Call.ofImpl (β := Bits) (impl k) .keyGen pw [msk, bits f])
      Body.readVar (β := List F.Desc) 0 fun _ ↦
      Body.readVar (β := Option (Bool × Bool)) 1 fun chal ↦
      Body.readVar (β := ℕ) 2 fun _ ↦ Body.readVar (β := ℕ) 3 fun _ ↦
        if chal.isNone then
          Body.readVar (β := ℕ) 2 fun n ↦ Body.require (pre.Allows k n) <|
          Body.readVar (β := ℕ) 2 fun n ↦ Body.assign 2 (n + 1) <|
          Body.readVar (β := List F.Desc) 0 fun issued ↦ Body.assign 0 (f :: issued) answer
        else
          Body.readVar (β := Option (Bool × Bool)) 1 fun pair ↦
          Body.readVar (β := ℕ) 3 fun n ↦
          Body.require (post.Allows k n ∧ ∀ p ∈ pair, F.eval f p.1 = F.eval f p.2) <|
          Body.readVar (β := ℕ) 3 fun n ↦ Body.assign 3 (n + 1) answer
    let challenge := Body.args (β := Bool × Bool) fun (x₀, x₁) ↦
      Body.log 1 fun log ↦
        if log.isEmpty then
          Body.readVar (β := List F.Desc) 0 fun issued ↦
            Body.require (∀ f ∈ issued, F.eval f x₀ = F.eval f x₁) <|
            Body.readVar (β := Option (Bool × Bool)) 1 fun _ ↦
              Body.assign 1 (some (x₀, x₁)) <|
              Answerable.answer (Call.ofImpl (β := Bits) (impl k) .enc pw
                [ek, bits (if b then x₁ else x₀)])
        else Body.invalid
    Prog.give (if publicKey then ek else ([] : Bits)) <|
      Prog.var ([] : List F.Desc) <| Prog.var (none : Option (Bool × Bool)) <|
      Prog.var (0 : ℕ) <| Prog.var (0 : ℕ) <| readState <|
      Prog.readVar (β := ℕ) 2 fun _ ↦ Prog.readVar (β := ℕ) 3 fun _ ↦
        Prog.oracle false key <| readState <| Prog.oracle false challenge (.done ())

private noncomputable def expectedGame (publicKey : Bool) (pre post : FE.QueryBound)
    (impl : ℕ → Impl FE.sig) (k : ℕ) (b : Bool) : Prog Unit :=
  gameWithSetup publicKey pre post impl k b
    (AlgCall.ofImpl (impl k) .setup (FE.paramsWord pre post k) [])

example (publicKey : Bool) (pre post : FE.QueryBound) (impl : ℕ → Impl FE.sig)
    (I : ℕ → OracleImpl 0) :
    (testPrimitive publicKey pre post).prop .indistinguishability .none impl I ↔
      DecisionHard 3 (fun k ↦ Ext.advCost Oracle.none k) (expectedGame publicKey pre post impl)
        (FE.paramsWord pre post) (fun k ↦ Ext.of Oracle.none (I k)) growth(2 ^ κ) := Iff.rfl

section Interaction

open Cslib

-- Fix the setup output and let the strategy return its entire initial input.
private noncomputable def observed (publicKey : Bool) (pre post : FE.QueryBound)
    (impl : ℕ → Impl FE.sig) (k : ℕ) (b : Bool) (ek msk : Bits) : PMF Bits :=
  let game := gameWithSetup publicKey pre post impl k b ⟨PMF.pure [ek, msk]⟩
  (game.runStrategy (ops := 3) (FE.paramsWord pre post k) (fun input ↦ pure input)).map Result.out

private theorem initial_input (publicKey : Bool) (pre post : FE.QueryBound)
    (impl : ℕ → Impl FE.sig) (k : ℕ) (b : Bool) (ek msk : Bits) :
    observed publicKey pre post impl k b ek msk =
      PMF.pure (encodeTuple [FE.paramsWord pre post k, if publicKey then ek else []]) := by
  have decode : (Outs.decodeOuts [ek, msk] : Option (Bits × Bits)) = some (ek, msk) := by
    simp [Outs.decodeOuts]
  simp [observed, gameWithSetup, Prog.runStrategy, decode, Prog.var, Prog.readVar,
    Prog.advance, Ctx.varOf, PMF.pure_map, finish, Prog.instanceWord]

example (pre post : FE.QueryBound) (impl : ℕ → Impl FE.sig) (k : ℕ) (b : Bool) (msk : Bits) :
    let pw := FE.paramsWord pre post k
    observed true pre post impl k b [true, false] msk = PMF.pure (encodeTuple [pw, [true, false]]) ∧
    observed false pre post impl k b [true, false] msk = PMF.pure (encodeTuple [pw, []]) :=
  ⟨initial_input true pre post impl k b _ msk, initial_input false pre post impl k b _ msk⟩

-- The empty program returns the empty word. The tuple decoder supplies empty keys
-- and ciphertexts, which are valid Bits. Only the game's query checks matter here.
private def dummy (k : ℕ) : Impl FE.sig where
  program _ := ⟨{ name := "dummy", buffers := [], algorithms := [] }, "dummy", k⟩
  deterministic _ _ _ h := (List.not_mem_nil h).elim

private theorem dummy_run (k : ℕ) (a : FE.Alg) (pw : Bits) (xs : List Bits) :
    (dummy k).run a pw xs = PMF.pure (List.replicate (FE.sig a).outputs.length []) := by
  have hw (w : Bits) : ((dummy k).program a).run w = PMF.pure [] := by
    unfold Program.run Program.runWith
    rw [show ((dummy k).program a).runOracle w = pure [] from rfl,
      ProbOracleComp.runWith_pure, PMF.pure_map]
  rw [Impl.run, hw, PMF.pure_map]
  have hn : (FE.sig a).outputs.length ≠ 0 := by cases a <;> decide
  unfold decodeTuple
  split
  · rename_i h
    obtain ⟨ys, hl, he⟩ := h
    have : ys = [] := encodeTuple_injective he
    exact (hn (hl.symm.trans (by rw [this]; rfl))).elim
  · rfl

private abbrev Request := Fin 3 × Bits

private def requests : List Request → Strategy 3
  | [], _ => pure []
  | q :: qs, input => do
    let _ ← ProbOracleComp.query (spec := fun _ : Request ↦ Bits) q
    requests qs input

private def keyRequest (k : ℕ) (f : (functions k).Desc) : Request := (1, bits f)
private def challenge : Request := (2, bits (false, true))

private def identity (k : ℕ) : (functions k).Desc := BitVec.ofNat (width k) 1
private def constant (k : ℕ) : (functions k).Desc := BitVec.ofNat (width k) 0

private theorem identity_eval (k : ℕ) (x : Bool) : (functions k).eval (identity k) x = x := by
  have h : 0 < width k := by
    unfold width
    rw [Nat.lt_sub_iff_add_lt]
    exact one_lt_pow₀ (one_lt_pow₀ (by omega) (by decide)) (by decide)
  simp [functions, identity, h]

private theorem constant_eval (k : ℕ) (x : Bool) :
    (functions k).eval (constant k) x = false := by
  simp [functions, constant]

-- Check the violation flag together with the fault flag and both log lengths.
-- An ignored or malformed request cannot make a positive test pass.
private noncomputable def outcome (publicKey : Bool) (pre post : FE.QueryBound)
    (k : ℕ) (b : Bool) (qs : List Request) :=
  ((expectedGame publicKey pre post dummy k b).runStrategy
    (FE.paramsWord pre post k) (requests qs)).map
    fun r ↦ (r.violated, r.ctx.faulted, (r.ctx.logOf 0).length, (r.ctx.logOf 1).length)

private theorem decode_keys :
    (Outs.decodeOuts [[], []] : Option (Bits × Bits)) = some ([], []) := by
  simp [Outs.decodeOuts]

-- At index 1 the game permits exactly two requests under this growth bound.
private theorem growth_one : Growth.linearExponent.bound 0 1 = 2 := by
  norm_num [Growth.bound, Growth.scale, Growth.linearExponent]

-- Run every test in both key modes and for both choices of the challenge bit.
example (publicKey b : Bool) :
    let quartic := outcome publicKey targetBound targetBound 1 b
    let before := outcome publicKey (.aprioriConst 1) .zero 0 b
    let after := outcome publicKey .zero (.growth Growth.linearExponent) 1 b
    let mixed := outcome publicKey (.aprioriConst 1) (.aprioriConst 1) 0 b
    let swapped := outcome publicKey (.growth Growth.linearExponent) (.aprioriConst 1) 1 b
    let id₁ := keyRequest 1 (identity 1)
    let c₀ := keyRequest 0 (constant 0)
    let c₁ := keyRequest 1 (constant 1)
    quartic [id₁, challenge] = PMF.pure (true, false, 1, 1) ∧
    quartic [challenge, id₁] = PMF.pure (true, false, 1, 1) ∧
    quartic [c₁, c₁, challenge, c₁, c₁] = PMF.pure (false, false, 4, 1) ∧
    before [c₀, challenge] = PMF.pure (false, false, 1, 1) ∧
    before [c₀, c₀, challenge] = PMF.pure (true, false, 2, 1) ∧
    before [challenge, c₀] = PMF.pure (true, false, 1, 1) ∧
    after [c₁] = PMF.pure (true, false, 1, 0) ∧
    after [challenge, c₁, c₁] = PMF.pure (false, false, 2, 1) ∧
    after [challenge, c₁, c₁, c₁] = PMF.pure (true, false, 3, 1) ∧
    after [challenge, id₁] = PMF.pure (true, false, 1, 1) ∧
    mixed [c₀, challenge, c₀] = PMF.pure (false, false, 2, 1) ∧
    swapped [c₁, c₁, challenge, c₁] = PMF.pure (false, false, 3, 1) ∧
    swapped [c₁, c₁, c₁] = PMF.pure (true, false, 3, 0) ∧
    swapped [challenge, c₁, c₁] = PMF.pure (true, false, 2, 1) := by
  dsimp only
  repeat' apply And.intro
  all_goals
    simp [outcome, expectedGame, gameWithSetup, Prog.runStrategy, AlgCall.ofImpl, dummy_run, FE.sig,
      decode_keys, Prog.var, Prog.readVar, Prog.advance, Ctx.varOf, PMF.pure_map,
      requests, keyRequest, challenge, handler, answerOracle, Body.args,
      Body.readVar, Body.assign, Body.eval, Answerable.answer, Drawable.body, Ctx.setVarOf,
      Ctx.check, Ctx.logOf, Ctx.record, List.modify, List.modifyHead, finish, Result.violated,
      identity_eval, constant_eval, Body.reply, Function.comp_def, FE.QueryBound.aprioriConst,
      targetBound, FE.QueryBound.Allows, growth_one]
  all_goals norm_num

end Interaction

private theorem width_eq (k : ℕ) : bitWidth (functions k).Desc = width k := by
  change bitWidth (BitVec (width k)) = _
  unfold bitWidth
  have h (f : BitVec (width k)) : (bits f).length = width k := List.length_ofFn
  simp only [h, ciSup_const]

-- The generated bound is cubic for this class when both query limits are growth bounds.
private theorem cubic (c k : ℕ) (x : Bool) :
    (c : ℝ) *
        ((k : ℝ) + targetBound.aprioriCount k + targetBound.aprioriCount k +
          (bits x).length + 1) ^ 1 * ((bitWidth (functions k).Desc : ℝ) + 1) ^ half.val =
      ((c * (k + 2) ^ 3 : ℕ) : ℝ) := by
  have h : 1 ≤ ((k + 2) ^ 2) ^ 2 := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by omega))
  simp only [FE.QueryBound.aprioriCount, Nat.cast_zero, add_zero]
  rw [width_eq, show (bits x).length = 1 from rfl, width, Nat.cast_sub h, Nat.cast_one,
    sub_add_cancel, show half.val = 1 / 2 from rfl, ← Real.sqrt_eq_rpow,
    Nat.cast_pow, Real.sqrt_sq (by positivity)]
  push_cast
  ring

private theorem too_large (c : ℕ) : c * (c + 2) ^ 3 < width c := by
  unfold width
  have h : 0 < (c + 2) ^ 3 := by positivity
  rw [Nat.lt_sub_iff_add_lt]
  nlinarith

private theorem no_charge (k : ℕ) : Oracle.none.queryCost k = fun _ ↦ 0 :=
  funext fun q ↦ q.1.elim0

variable (publicKey : Bool) (impl : ℕ → Impl FE.sig) (I : ℕ → OracleImpl 0)

-- A zero-bit description still allows the overhead from both a priori limits.
example (q r : ℕ → ℕ) (fast : ∀ k, ((impl k).program .enc).cost ≤ k + q k + r k + 2)
    (short : ∀ k (x : Bool) ek ct,
      let pw := FE.paramsWord (.apriori q) (.apriori r) k
      [ct] ∈ ((impl k).run .enc pw [ek, bits x]).support → ct.length ≤ k + q k + r k + 2) :
    (FE publicKey (.apriori q) (.apriori r) space space (fun _ ↦ ⟨Unit, fun _ x ↦ x⟩)
      growth(2 ^ κ) growth(2 ^ κ) half 1 []).prop .sublinearCompactness .none impl I := by
  have hw : bitWidth Unit = 0 := by
    change (⨆ _ : Unit, (0 : ℕ)) = 0
    exact ciSup_const
  intro _
  refine ⟨1, fun k x ↦ ?_⟩
  dsimp only
  rw [no_charge, Program.costWith_zero, hw, show (bits x).length = 1 from rfl]
  simp [FE.QueryBound.aprioriCount, Oracle.none, Call.ofImpl, Call.run, AlgCall.ofImpl,
    add_assoc, show (1 : ℝ) + 1 = 2 by norm_num]
  constructor
  · have h := fast k
    simp only [add_assoc] at h
    exact_mod_cast h
  · intro ek msk _ ct he
    have h := short k x ek ct he
    simp only [add_assoc] at h
    exact_mod_cast h

-- The same constant works for the actual encryption program and all supported outputs.
example (fast : ∀ k, ((impl k).program .enc).cost ≤ (k + 2) ^ 3)
    (short : ∀ k (x : Bool) ek msk ct,
      let pw := FE.paramsWord targetBound targetBound k
      [ek, msk] ∈ ((impl k).run .setup pw []).support →
      [ct] ∈ ((impl k).run .enc pw [ek, bits x]).support → ct.length ≤ (k + 2) ^ 3) :
    (testPrimitive publicKey targetBound targetBound).prop .sublinearCompactness .none impl I := by
  intro _
  refine ⟨1, fun k x ↦ ?_⟩
  dsimp only
  rw [cubic, one_mul, no_charge, Program.costWith_zero]
  refine ⟨Nat.cast_le.mpr (fast k), ?_⟩
  simp [Oracle.none, Call.ofImpl, Call.run, AlgCall.ofImpl]
  intro ek msk hs ct he
  exact_mod_cast short k x ek msk ct hs he

-- Either resource alone can rule out compactness.
example (slow : ∀ k, width k ≤ ((impl k).program .enc).cost) :
    ¬ (testPrimitive publicKey targetBound targetBound).prop
      .sublinearCompactness .none impl I := by
  intro h
  obtain ⟨c, hc⟩ := h 0
  have bound := (hc c false).1
  rw [cubic, no_charge, Program.costWith_zero] at bound
  exact (too_large c).not_ge ((slow c).trans (Nat.cast_le.mp bound))

example (long : ∀ k, ∃ ek msk ct,
    let pw := FE.paramsWord targetBound targetBound k
    [ek, msk] ∈ ((impl k).run .setup pw []).support ∧
    [ct] ∈ ((impl k).run .enc pw [ek, bits false]).support ∧ width k ≤ ct.length) :
    ¬ (testPrimitive publicKey targetBound targetBound).prop
      .sublinearCompactness .none impl I := by
  intro h
  obtain ⟨c, hc⟩ := h 0
  obtain ⟨ek, msk, ct, hs, he, hlen⟩ := long c
  have bound := (hc c false).2
  rw [cubic] at bound
  simp [Oracle.none, Call.ofImpl, Call.run, AlgCall.ofImpl] at bound
  apply (too_large c).not_ge
  apply hlen.trans
  exact_mod_cast bound ek msk hs ct he

end AdvancedCryptography.Tests.FunctionalEncryption

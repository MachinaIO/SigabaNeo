import AssumptionLedger.Heuristics
import SigabaNeoStd.Machines.ComponentMachine.Basic
import SigabaNeoStd.Machines.ComponentMachine.Time
import SigabaNeoStd.Circuit.Run

/-!
# Unconditional zero-heuristic search-LWE attack (`heuristics = []`)

A complete, kernel-checked, unconditional (`heuristics = []`) proof of `Broken` on Module-LWE,
Ring-LWE and plain LWE search problems (`moduleLWESearch`, `ringLWESearch`, `lweSearch`), ensuring
that `provedStrength` is concretely inhabited alongside `effectiveStrength`.

At each security parameter `κ`, the non-uniform circuit program `constWordProg (encodeSecret 0)`
calls a single verified 1-tape `ComponentMachine` (`constBitsComponent`) that emits the bit string
`encodeSecret 0` in polynomial steps and polynomial description length, and wins whenever the secret
drawn from `secretLaw` is `0`:
* for `CBD(η)` secrets, `Pr[s = 0] ≥ 4^{- η · dim} = 2^{- 2 · η · dim}`;
* for `.uniform` secrets mod `q`, `Pr[s = 0] = q^{- dim} = 2^{- dim · log₂ q}`.
-/

namespace AssumptionLedger.Attacks.Unconditional

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.Lattices SigabaNeo.Lattices.Regimes
open Cslib Cslib.Probability Turing Filter Topology

/-! ### Verified 1-tape constant-word Component and `ComponentMachine` -/

/-- Deterministic 1-tape program writing the fixed bit string `w` onto tape `0`. -/
def writeBitsProg : List Bool → Prog 1
  | [] => .prim (.clear 0)
  | b :: bs => .seq (writeBitsProg bs) (.prim (.cons 0 b))

theorem writeBitsProg_wf : ∀ w : List Bool, (writeBitsProg w).WF
  | [] => trivial
  | _ :: bs => ⟨writeBitsProg_wf bs, trivial⟩

theorem writeBitsProg_coinFree : ∀ w : List Bool, (writeBitsProg w).CoinFree
  | [] => rfl
  | _ :: bs => by
    simpa [writeBitsProg, CoinFree, coinFreeB] using writeBitsProg_coinFree bs

theorem writeBitsProg_obp : ∀ w : List Bool, ObP (∅ : Finset (Fin 1)) (writeBitsProg w)
  | [] => .prim _ (primAgree_sound (by decide))
  | b :: bs => .seq (writeBitsProg_obp bs) (.prim _ (primAgree_sound (by cases b <;> decide)))

@[simp] theorem run_writeBitsProg_zero :
    ∀ (w : List Bool) (s : Tape.Store 1), Prog.run (writeBitsProg w) s 0 = w
  | [], _ => rfl
  | b :: bs, s => by
    simp only [writeBitsProg, Prog.run, Prim.apply, Function.update_self, run_writeBitsProg_zero bs s]

theorem writeBitsProg_size : ∀ w : List Bool, (writeBitsProg w).size = 60 * w.length + 36
  | [] => rfl
  | _ :: bs => by
    simp only [writeBitsProg, Prog.size, Prim.pad, List.length_cons, writeBitsProg_size bs]
    ring

private theorem maxLen_one (s : Tape.Store 1) : maxLen s = (s 0).length := by
  apply le_antisymm
  · refine (maxLen_le_iff _ _).mpr fun i => ?_
    fin_cases i; exact le_rfl
  · exact length_le_maxLen s 0

theorem exactTime_writeBitsProg_le :
    ∀ (w : List Bool) (s : Tape.Store 1), (s 0).length = 0 →
      exactTime (writeBitsProg w) s ≤ 6 * (w.length + 1) ^ 2
  | [], s, hs => by
    simp only [writeBitsProg, exactTime, maxLen_one, hs, Prim.pad, List.length_nil]
    norm_num
  | b :: bs, s, hs => by
    simp only [writeBitsProg, exactTime, maxLen_one, run_writeBitsProg_zero, List.length_cons,
      Prim.pad]
    have ih := exactTime_writeBitsProg_le bs s hs
    nlinarith

/-- Deterministic 0-parameter, 0-input Component outputting `w` as one `w.length`-bit element. -/
def constBitsComponent (w : List Bool) : Component where
  name := "ConstBits"
  params := []
  inputs := []
  outputs := [⟨"y", 1, .const w.length⟩]
  rand := 0
  require _ _ := true
  meaning _ _ _ := [[Program.ofBitsBE w]]

theorem bitsVal_lt_two_pow : ∀ w : List Bool, bitsVal w < 2 ^ w.length
  | [] => by simp [bitsVal]
  | b :: bs => by
    simp only [bitsVal, List.length_cons, pow_succ]
    have ih := bitsVal_lt_two_pow bs
    cases b <;> simp [Bool.toNat] <;> omega

theorem ofBitsBE_lt_two_pow (w : List Bool) : Program.ofBitsBE w < 2 ^ w.length := by
  rw [ofBitsBE_eq_bitsVal]
  exact bitsVal_lt_two_pow w

theorem constBits_implements (w : List Bool) :
    (toComponent (progM (writeBitsProg w))).Implements (constBitsComponent w)
      (fun ps => exactTime (writeBitsProg w) (canon (constBitsComponent w) 1 ps)) := by
  refine implements_prog_direct (constBitsComponent w) (writeBitsProg w)
    (writeBitsProg_wf w) (writeBitsProg_coinFree w)
    (P := ∅) (fun _ hi => nomatch hi) (writeBitsProg_obp w) (fun _ => rfl) ?_
  intro ps xs hx
  cases List.eq_nil_of_length_eq_zero hx.1
  funext i
  fin_cases i
  change Prog.run (writeBitsProg w) ((constBitsComponent w).inputStore 1 [] xs) 0 =
    (constBitsComponent w).outputStore 1 [] ((constBitsComponent w).meaning [] xs []) 0
  rw [run_writeBitsProg_zero]
  simp only [Component.outputStore, constBitsComponent, Component.words, Size.eval, List.zip_cons_cons,
    List.zip_nil_right, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.nil_append, List.append_nil, Fin.val_zero, List.getD_cons_zero, ofBitsBE_eq_bitsVal,
    bitsBE_bitsVal rfl]

theorem constBits_outputsShaped (w : List Bool) : (constBitsComponent w).OutputsShaped := by
  intro ps xs _ cs _
  refine ⟨rfl, ?_⟩
  simp only [constBitsComponent, List.zip_cons_cons, List.zip_nil_right, List.mem_singleton, forall_eq,
    List.length_singleton, Size.eval, true_and, ofBitsBE_lt_two_pow]

/-- Kernel-checked `ComponentMachine` implementation of `constBitsComponent w`. -/
def constBitsImpl (w : List Bool) : Impl (constBitsComponent w) where
  label := "tm"
  cost := .const (exactTime (writeBitsProg w) (canon (constBitsComponent w) 1 []))
  steps ps := exactTime (writeBitsProg w) (canon (constBitsComponent w) 1 ps)
  size := 6 * (writeBitsProg w).size * 3 ^ 1 * ComponentMachine.entryBits 1 (writeBitsProg w).size
  machine := ⟨_, constBits_implements w, le_rfl, by rw [descLen_toComponent, card_state]⟩
  shaped := constBits_outputsShaped w
  tight := ⟨1, Nat.one_pos, fun ps hps => by
    cases List.eq_nil_of_length_eq_zero hps
    simp [Size.eval]⟩

def constBitsOp (w : List Bool) : Op := ⟨constBitsComponent w, constBitsImpl w⟩

/-- One-node circuit emitting the fixed bit string `w`. -/
def constWordCircuit (w : List Bool) : Implementation where
  name := "constWord"
  buffers := [⟨"out", 1, .const w.length⟩]
  algorithms := [{
    name := "emit"
    inputs := []
    outputs := ["out"]
    body := .call (constBitsOp w) [] [] [⟨"out", {}⟩]
  }]

/-- Program emitting `w` regardless of its input word. -/
def constWordProg (w : List Bool) : Program := ⟨constWordCircuit w, "emit", 0⟩

/-- Running `constWordProg w` on any input `x` deterministically produces `w`. -/
theorem constWordProg_run (w : List Bool) (x : List Bool) :
    (constWordProg w).run x = PMF.pure w := by
  let alg : Algorithm :=
    { name := "emit", inputs := [], outputs := ["out"],
      body := .call (constBitsOp w) [] [] [⟨"out", {}⟩] }
  have halg : (constWordCircuit w).algorithm? "emit" = some alg := rfl
  have hshapes_in : Program.shapes (constWordCircuit w) 0 alg.inputs = [] := rfl
  have hshapes_out : (Program.shapes (constWordCircuit w) 0 alg.outputs).map Prod.snd = [w.length] := rfl
  have hfit_in : (constWordCircuit w).inputsFit 0 alg.inputs [] = true := rfl
  have hbody : (constWordCircuit w).body alg = .call (constBitsOp w) [] [] [⟨"out", {}⟩] := rfl
  have hinit : (constWordCircuit w).initStore 0 alg.inputs [] = [("out", #[0])] := rfl
  have hcoins : Program.coins 0 = (pure [] : ProbComp (List Bool)) := rfl
  have hlt : Program.ofBitsBE w < 2 ^ w.length := ofBitsBE_lt_two_pow w
  have hwrite : writeRef (m := OptionT (ProbOracleComp (Program.Spec 0))) (constWordCircuit w) 0
      [("out", #[0])] ((constWordCircuit w).sizeEnv 0) ⟨"out", {}⟩ [Program.ofBitsBE w] =
      pure [("out", #[Program.ofBitsBE w])] := by
    have hbuf : (constWordCircuit w).buffer? "out" = some ⟨"out", 1, .const w.length⟩ := rfl
    simp [writeRef, Store.get, Store.put, guardM, LawfulFailure.pure_eq, hbuf, Index.eval,
      Size.eval, hlt]
  have hnode : Node.run (m := OptionT (ProbOracleComp (Program.Spec 0))) (constWordCircuit w) 0
      Program.handler (.call (constBitsOp w) [] [] [⟨"out", {}⟩])
      ((constWordCircuit w).sizeEnv 0) [("out", #[0])] =
      (OptionT.lift (ProbOracleComp.sample (pure [] : ProbComp (List Bool))) >>= fun _ =>
        pure [("out", #[Program.ofBitsBE w])]) := by
    rw [Node.run]
    simp [constBitsOp, constBitsComponent, guardM, Component.randAt, Size.eval, Program.handler, hcoins,
      LawfulFailure.pure_eq, hwrite]
  have himpl : ((constWordCircuit w).run 0 (Program.handler (ops := 0)) "emit" []).run =
      (ProbOracleComp.sample (pure [] : ProbComp (List Bool)) >>= fun _ =>
        pure (some [#[Program.ofBitsBE w]])) := by
    rw [Implementation.run_of_algorithm? _ _ _ halg []]
    simp [alg, guardM, hfit_in, hbody, hinit, hnode, Store.get, LawfulFailure.pure_eq,
      OptionT.run_pure]
  unfold Program.run Program.runWith Program.runOracle constWordProg
  simp only [halg, hshapes_in, Program.wordIn, List.map_nil, himpl, hshapes_out,
    bind_assoc, LawfulMonad.pure_bind, ProbOracleComp.runWith_bind, ProbOracleComp.runWith_sample,
    ProbOracleComp.runWith_pure, ProbComp.eval_pure, PMF.pure_bind, PMF.pure_map]
  congr 1
  simp [Program.wordOf, ofBitsBE_eq_bitsVal, bitsBE_bitsVal rfl]

/-- Explicit polynomial upper bound on `(constWordProg w).cost` in terms of `w.length`. -/
theorem constWordProg_cost_le (w : List Bool) :
    (constWordProg w).cost ≤ 100000 * (w.length + 2) ^ 2 := by
  have hc0 : (canon (constBitsComponent w) 1 [] 0).length = 0 := rfl
  have hsteps := exactTime_writeBitsProg_le w (canon (constBitsComponent w) 1 []) hc0
  have hsize_nat : ∀ n : ℕ, Nat.size n ≤ n := fun n => Nat.size_le.mpr Nat.lt_two_pow_self
  have hsz_w := hsize_nat w.length
  have hsz_p := hsize_nat (60 * w.length + 36)
  have hglue : (leafGlue (Program.raw (constWordCircuit w))
      (.call (constBitsOp w) [] [] [⟨"out", {}⟩])).eval 0
      ((constWordCircuit w).sizeEnv 0) ≤ w.length := by
    have hc00 : (Size.const 0 == Size.const 0) = true := rfl
    have hc10 : (Size.const 1 == Size.const 0) = false := rfl
    have hc11 : (Size.const 1 == Size.const 1) = true := rfl
    simp only [Program.raw, leafGlue, Implementation.callGlue, constBitsOp, constBitsComponent,
      List.nil_append, List.map_cons, List.map_nil, Size.subst, Implementation.resolve,
      constWordCircuit, List.reverse_nil, List.foldl_nil, Size.sum, List.foldl_cons, Size.plus,
      Size.times, hc00, hc10, hc11, Bool.false_or, ↓reduceIte]
    split_ifs <;> simp [Size.eval]
  unfold Program.cost constWordProg
  dsimp only
  have halg : (constWordCircuit w).algorithm? "emit" = some
      { name := "emit", inputs := [], outputs := ["out"],
        body := .call (constBitsOp w) [] [] [⟨"out", {}⟩] } := rfl
  have hbody : (constWordCircuit w).body
      { name := "emit", inputs := [], outputs := ["out"],
        body := .call (constBitsOp w) [] [] [⟨"out", {}⟩] } =
      .call (constBitsOp w) [] [] [⟨"out", {}⟩] := rfl
  rw [halg]
  dsimp only
  rw [hbody]
  dsimp only [Program.exactWork, List.map]
  have hdesc : Program.descLen (constWordCircuit w) ≤ 70000 * (w.length + 2) ^ 2 := by
    unfold Program.descLen constWordCircuit Program.nodeLen Program.refLen Program.indexLen
      Program.sizeLen constBitsOp constBitsImpl ComponentMachine.entryBits
    simp only [List.nil_append, List.map, List.sum_cons, List.sum_nil,
      show "out".length = 3 from rfl, show "emit".length = 4 from rfl,
      show Nat.size 0 = 0 from rfl, show Nat.size 1 = 1 from rfl, writeBitsProg_size]
    nlinarith
  have hin : Program.inputBits (constWordCircuit w) 0 [] = 0 := rfl
  have hcall_steps : (constBitsOp w).impl.steps [] ≤ 6 * (w.length + 1) ^ 2 := hsteps
  nlinarith

/-! ### Encoding length and zero-secret probability for `ModuleLWE` -/

theorem encodeSecret_zero_eq (d n q : ℕ) [NeZero q] :
    ModuleLWE.encodeSecret (0 : Fin d → Fin n → ZMod q) =
      MultiTapeTM.encList MultiTapeTM.encNat (List.replicate (d * n) 0) := by
  have hf : Cslib.Crypto.flattenPolyVec (0 : Fin d → Fin n → ZMod q) = 0 :=
    (Cslib.Crypto.flattenPolyVec_eq_zero_iff _).mpr rfl
  unfold ModuleLWE.encodeSecret
  rw [hf]
  congr 1
  apply List.ext_getElem (by simp)
  intro i _ _
  simp [ZMod.val_zero]

theorem length_encList_replicate {α : Type} (enc : α ↪ List Bool) (a : α) : ∀ k : ℕ,
    (MultiTapeTM.encList enc (List.replicate k a)).length =
      k * (MultiTapeTM.frame (enc a)).length
  | 0 => by simp
  | k + 1 => by
    simp only [List.replicate_succ, MultiTapeTM.encList_cons, List.length_append,
      length_encList_replicate enc a k]
    ring

private theorem cost_arith (x k c : ℕ) (h : x ≤ 100000 * (k * c + 2) ^ 2) :
    x ≤ 100000 * (c + 2) ^ 2 * (k + 1) ^ 2 := by
  have h2 : k * c + 2 ≤ (c + 2) * (k + 1) := by nlinarith
  calc x ≤ 100000 * (k * c + 2) ^ 2 := h
    _ ≤ 100000 * ((c + 2) * (k + 1)) ^ 2 :=
        Nat.mul_le_mul_left 100000 (Nat.pow_le_pow_left h2 2)
    _ = 100000 * (c + 2) ^ 2 * (k + 1) ^ 2 := by ring

/-- Polynomial upper bound on `(constWordProg (encodeSecret 0)).cost` in `d * n`. -/
theorem zeroSecretProg_cost_le (d n q : ℕ) [NeZero q] :
    (constWordProg (ModuleLWE.encodeSecret (0 : Fin d → Fin n → ZMod q))).cost ≤
      100000 * ((MultiTapeTM.frame (MultiTapeTM.encNat 0)).length + 2) ^ 2 * (d * n + 1) ^ 2 := by
  apply cost_arith
  have h1 := constWordProg_cost_le (ModuleLWE.encodeSecret (0 : Fin d → Fin n → ZMod q))
  have hlen : (ModuleLWE.encodeSecret (0 : Fin d → Fin n → ZMod q)).length =
      (d * n) * (MultiTapeTM.frame (MultiTapeTM.encNat 0)).length := by
    rw [encodeSecret_zero_eq]
    exact length_encList_replicate MultiTapeTM.encNat 0 (d * n)
  rwa [hlen] at h1

/-! ### Lower bounds on `(secretLaw p) 0` and `solveProb` -/

theorem sampleList_zero_ge {α : Type} [Zero α] (μ : PMF α) :
    ∀ k : ℕ, (μ 0) ^ k ≤ sampleList μ k (List.replicate k 0)
  | 0 => by simp [sampleList]
  | k + 1 => by
    simp only [sampleList, List.replicate_succ, PMF.bind_apply, pow_succ']
    have step1 : μ 0 * (μ 0) ^ k ≤ μ 0 * sampleList μ k (List.replicate k 0) :=
      mul_le_mul_right (sampleList_zero_ge μ k) (μ 0)
    have step2 : sampleList μ k (List.replicate k 0) ≤
        ((sampleList μ k).map ((0 : α) :: ·)) (0 :: List.replicate k 0) := by
      rw [PMF.map_apply]
      refine le_trans ?_ (le_tsum _ (List.replicate k 0))
      simp
    have step3 : μ 0 * ((sampleList μ k).map ((0 : α) :: ·)) (0 :: List.replicate k 0) ≤
        ∑' a, μ a * ((sampleList μ k).map (a :: ·)) (0 :: List.replicate k 0) :=
      le_tsum
        (fun a => μ a * ((sampleList μ k).map (a :: ·)) (0 :: List.replicate k 0))
        (0 : α)
    exact step1.trans ((mul_le_mul_right step2 (μ 0)).trans step3)

open Classical in
theorem secretLaw_zero_ge (p : ModuleLWE.Params) :
    (ModuleLWE.coeffLaw p.q p.secret 0) ^ (p.rank * p.N) ≤ ModuleLWE.secretLaw p 0 := by
  let f : List (ZMod p.q) → (Fin p.rank → Fin p.N → ZMod p.q) :=
    fun l i j => l.getD (i.val * p.N + j.val) default
  have hdef : ModuleLWE.secretLaw p =
      (sampleList (ModuleLWE.coeffLaw p.q p.secret) (p.rank * p.N)).map f := rfl
  rw [hdef, PMF.map_apply]
  refine le_trans (sampleList_zero_ge (ModuleLWE.coeffLaw p.q p.secret) (p.rank * p.N)) ?_
  refine le_trans ?_ (le_tsum _ (List.replicate (p.rank * p.N) 0))
  have heq : (0 : Fin p.rank → Fin p.N → ZMod p.q) = f (List.replicate (p.rank * p.N) 0) := by
    funext i j
    dsimp [f]
    have hlt : i.val * p.N + j.val < p.rank * p.N := by
      calc i.val * p.N + j.val < i.val * p.N + p.N := Nat.add_lt_add_left j.isLt _
        _ = (i.val + 1) * p.N := by ring
        _ ≤ p.rank * p.N := Nat.mul_le_mul_right _ (Nat.succ_le_of_lt i.isLt)
    simp [List.getD_eq_getElem?_getD, hlt]
  simp [heq]

theorem coeffLaw_cbd_zero_ge (q : ℕ) [NeZero q] (η : ℕ) :
    ((1 / 4 : ENNReal) ^ η) ≤ ModuleLWE.coeffLaw q (.cbd η) 0 := by
  unfold ModuleLWE.coeffLaw
  rw [PMF.map_apply]
  let z0 : (Fin η → Bool) × (Fin η → Bool) := (fun _ => false, fun _ => false)
  refine le_trans ?_ (le_tsum _ z0)
  have hz : (0 : ZMod q) =
      (((Finset.univ.filter fun i => z0.1 i).card : ℤ) -
        ((Finset.univ.filter fun i => z0.2 i).card : ℤ) : ZMod q) := by
    simp [z0]
  simp only [hz, ↓reduceIte, PMF.uniformOfFintype_apply]
  have hcard : Fintype.card ((Fin η → Bool) × (Fin η → Bool)) = 4 ^ η := by
    rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      ← pow_add, show η + η = 2 * η by ring, pow_mul]
    norm_num
  rw [hcard]
  simp [one_div, ENNReal.inv_pow]

theorem coeffLaw_uniform_zero_eq (q : ℕ) [NeZero q] :
    ModuleLWE.coeffLaw q .uniform 0 = (q : ENNReal)⁻¹ := by
  simp [ModuleLWE.coeffLaw, PMF.uniformOfFintype_apply, ZMod.card]

/-- Solving probability of `constWordProg (encodeSecret 0)` on `ModuleLWE.searchLaw p` is at least
`((secretLaw p) 0).toReal`. -/
theorem solveProb_zeroSecret_ge (p : ModuleLWE.Params) :
    (ModuleLWE.secretLaw p 0).toReal ≤
      (constWordProg (ModuleLWE.encodeSecret (0 : Fin p.rank → Fin p.N → ZMod p.q))).solveProb
        (ModuleLWE.searchLaw p) := by
  set w₀ := ModuleLWE.encodeSecret (0 : Fin p.rank → Fin p.N → ZMod p.q)
  set A₀ := constWordProg w₀
  have houter : ∀ S : Set (List Bool), w₀ ∈ S → ∀ x, (A₀.run x).toOuterMeasure S = 1 := by
    intro S hS x
    rw [constWordProg_run, PMF.toOuterMeasure_pure_apply]
    simp only [hS, ↓reduceIte]
  unfold Program.solveProb
  have hsum_le : ModuleLWE.secretLaw p 0 ≤
      ∑' z, ModuleLWE.searchLaw p z * (A₀.run z.1).toOuterMeasure z.2 := by
    rw [ModuleLWE.searchLaw_eq]
    let innerLaw (s : Fin p.rank → Fin p.N → ZMod p.q) : PMF (List Bool × Set (List Bool)) :=
      (PMF.uniformOfFintype (Matrix (Fin p.m) (Fin p.rank) (Fin p.N → ZMod p.q))).bind fun A =>
        (ModuleLWE.errorLaw p).bind fun e =>
          PMF.pure (Cslib.Crypto.ModuleLWE.encodeSample (A, Cslib.Crypto.ModuleLWE.sample A s e),
            {ModuleLWE.encodeSecret s})
    have hbind_eq : (do
        let secret ← ModuleLWE.secretLaw p
        let A ← PMF.uniformOfFintype (Matrix (Fin p.m) (Fin p.rank) (Fin p.N → ZMod p.q))
        let error ← ModuleLWE.errorLaw p
        return (Cslib.Crypto.ModuleLWE.encodeSample (A, Cslib.Crypto.ModuleLWE.sample A secret error),
          {ModuleLWE.encodeSecret secret})) = (ModuleLWE.secretLaw p).bind innerLaw := rfl
    rw [hbind_eq]
    have hba : ∀ z, ((ModuleLWE.secretLaw p).bind innerLaw) z * (A₀.run z.1).toOuterMeasure z.2 =
        ∑' s, ModuleLWE.secretLaw p s * (innerLaw s z * (A₀.run z.1).toOuterMeasure z.2) := by
      intro z
      rw [PMF.bind_apply, ← ENNReal.tsum_mul_right]
      exact tsum_congr fun _ => mul_assoc _ _ _
    simp_rw [hba]
    rw [tsum_comm]
    refine le_trans ?_ (le_tsum _ (0 : Fin p.rank → Fin p.N → ZMod p.q))
    have h1 : ∀ z ∈ (innerLaw 0).support, (A₀.run z.1).toOuterMeasure z.2 = 1 := by
      intro z hz
      dsimp only [innerLaw] at hz
      rw [PMF.mem_support_bind_iff] at hz
      obtain ⟨M, _, hz⟩ := hz
      rw [PMF.mem_support_bind_iff] at hz
      obtain ⟨e, _, hz⟩ := hz
      rw [PMF.mem_support_pure_iff] at hz
      subst hz
      exact houter {w₀} (Set.mem_singleton w₀) _
    have htsum : ∑' z, ModuleLWE.secretLaw p 0 *
        (innerLaw 0 z * (A₀.run z.1).toOuterMeasure z.2) = ModuleLWE.secretLaw p 0 := by
      rw [ENNReal.tsum_mul_left]
      have hcongr : ∑' z, innerLaw 0 z * (A₀.run z.1).toOuterMeasure z.2 = ∑' z, innerLaw 0 z := by
        refine tsum_congr fun z => ?_
        by_cases hz : z ∈ (innerLaw 0).support
        · rw [h1 z hz, mul_one]
        · rw [PMF.mem_support_iff, not_not] at hz
          simp [hz]
      rw [hcongr, (innerLaw 0).tsum_coe, mul_one]
    exact htsum.ge
  have hfin : ∑' z, ModuleLWE.searchLaw p z * (A₀.run z.1).toOuterMeasure z.2 ≠ ⊤ := by
    refine ne_top_of_le_ne_top ENNReal.one_ne_top ?_
    calc ∑' z, ModuleLWE.searchLaw p z * (A₀.run z.1).toOuterMeasure z.2
        ≤ ∑' z, ModuleLWE.searchLaw p z :=
          tsum_le_tsum fun z => mul_le_of_le_one_right' <|
            (A₀.run z.1).toOuterMeasure_mono (Set.subset_univ _) |>.trans_eq
              ((A₀.run z.1).toOuterMeasure_apply_eq_one_iff Set.univ |>.mpr (Set.subset_univ _))
      _ = 1 := (ModuleLWE.searchLaw p).tsum_coe
  exact (ENNReal.toReal_le_toReal (PMF.apply_ne_top _ _) hfin).mpr hsum_le

/-! ### Unconditional growth formula and `Broken` theorem -/

/-- Unconditional secret-guessing cost formula on `LatticeProfile` when the combined exponent `d`
is positive:
* `CBD(η)` secrets: `2 · dim.hi · eta.hi · κ^{dim.d + eta.d} · (log₂ κ)^{dim.e + eta.e}`;
* `.uniform` secrets: `dim.hi · logq.hi · κ^{dim.d + logq.d} · (log₂ κ)^{dim.e + logq.e}`. -/
def secretGuessCost (mode : SecretMode) (p : LatticeProfile) : Option Growth :=
  match mode with
  | .cbd =>
    let d := p.dim.d + p.eta.d
    let e := p.dim.e + p.eta.e
    if h : 0 < d then
      some {
        c := 2 * p.dim.hi * p.eta.hi
        d := d
        e := e
        c_pos := by have := p.dim.hi_pos; have := p.eta.hi_pos; positivity
        growing := Or.inl h
      }
    else none
  | .uniform =>
    let d := p.dim.d + p.logq.d
    let e := p.dim.e + p.logq.e
    if h : 0 < d then
      some {
        c := p.dim.hi * p.logq.hi
        d := d
        e := e
        c_pos := by have := p.dim.hi_pos; have := p.logq.hi_pos; positivity
        growing := Or.inl h
      }
    else none

private theorem poly_le_rpow_scale_of_d_pos (C : ℝ) (a : ℝ) (t : Growth)
    (hd : 0 < t.d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ κ : ℕ in atTop, C * ((κ : ℝ) ^ a) ≤ (2 : ℝ) ^ (ε * t.scale κ) := by
  have hlarge : ∀ᶠ κ : ℕ in atTop, 1 < (κ : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1
  have hd' : 0 < (t.d : ℝ) := by exact_mod_cast hd
  let M : ℝ := max 1 (|a| + 2)
  have hM : 0 < M := by dsimp [M]; positivity
  have hC : ∀ᶠ κ : ℕ in atTop, C ≤ (κ : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_ge_atTop C
  have hratio : Tendsto (fun κ : ℕ => Real.logb 2 κ / t.scale κ) atTop (𝓝 0) := by
    let r1 : ℝ := 1 - t.e
    have hl := ((isLittleO_log_rpow_rpow_atTop r1 hd').tendsto_div_nhds_zero.comp
      (tendsto_natCast_atTop_atTop (R := ℝ))).div_const (Real.log 2 ^ r1)
    rw [zero_div] at hl
    apply hl.congr'
    filter_upwards [hlarge] with κ hκ
    have hlog := Real.log_pos hκ
    have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
    dsimp [Function.comp_def, Growth.scale, Real.logb, r1]
    rw [Real.rpow_sub hlog, Real.rpow_sub hlog2, Real.rpow_one, Real.rpow_one,
      Real.div_rpow hlog.le hlog2.le]
    field_simp
  filter_upwards [hlarge, hC, hratio.eventually_lt_const (div_pos hε hM),
    t.scale_pos] with κ hκ hCκ hrat hsp
  have hpos : 0 < (κ : ℝ) := by linarith
  have hle1 : C * (κ : ℝ) ^ a ≤ (κ : ℝ) ^ M := by
    by_cases hC0 : C ≤ 0
    · exact le_trans (mul_nonpos_of_nonpos_of_nonneg hC0 (Real.rpow_nonneg hpos.le _))
        (Real.rpow_nonneg hpos.le _)
    · calc C * (κ : ℝ) ^ a
          ≤ (κ : ℝ) ^ (1 : ℝ) * (κ : ℝ) ^ a := by
            rw [Real.rpow_one]
            exact mul_le_mul_of_nonneg_right hCκ (Real.rpow_nonneg hpos.le _)
        _ = (κ : ℝ) ^ ((1 : ℝ) + a) := (Real.rpow_add hpos 1 a).symm
        _ ≤ (κ : ℝ) ^ M := by
            apply Real.rpow_le_rpow_of_exponent_le hκ.le
            dsimp [M]
            linarith [le_abs_self a, le_max_right (1 : ℝ) (|a| + 2)]
  calc C * (κ : ℝ) ^ a
      ≤ (κ : ℝ) ^ M := hle1
    _ = ((2 : ℝ) ^ Real.logb 2 κ) ^ M := by rw [Real.rpow_logb (by norm_num) (by norm_num) hpos]
    _ = (2 : ℝ) ^ (Real.logb 2 κ * M) := (Real.rpow_mul (by norm_num) _ _).symm
    _ ≤ (2 : ℝ) ^ (ε * t.scale κ) := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have := (div_lt_div_iff₀ hsp hM).mp hrat
        nlinarith

private theorem dim_cost_eventually_le (θ : ModuleLWERegime) (t : Growth)
    (hd : 0 < t.d) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ κ : ℕ in atTop,
      ((constWordProg (ModuleLWE.encodeSecret
        (0 : Fin (θ.params κ).rank → Fin (θ.params κ).N → ZMod (θ.params κ).q))).cost : ℝ) ≤
      (2 : ℝ) ^ (ε * t.scale κ) := by
  have hlarge : ∀ᶠ κ : ℕ in atTop, (2 : ℝ) < (κ : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 2
  let C₀ : ℝ := ((100000 * ((MultiTapeTM.frame (MultiTapeTM.encNat 0)).length + 2) ^ 2 : ℕ) : ℝ)
  let aDim : ℝ := (θ.profile.dim.d : ℝ) + |(θ.profile.dim.e : ℝ)| + 1
  have hpoly := poly_le_rpow_scale_of_d_pos (C₀ * (2 * (θ.profile.dim.hi : ℝ) + 1) ^ 2)
    (2 * aDim) t hd hε
  filter_upwards [hlarge, θ.fits.1, hpoly] with κ hκ hdim hpb
  have hκ1 : (1 : ℝ) < (κ : ℝ) := by linarith
  have hpos : 0 < (κ : ℝ) := by linarith
  have hlog : 1 < Real.logb 2 κ := by
    rw [Real.lt_logb_iff_rpow_lt (by norm_num) hpos, Real.rpow_one]
    exact hκ
  have hcost_nat := zeroSecretProg_cost_le (θ.params κ).rank (θ.params κ).N (θ.params κ).q
  have hcost_real : ((constWordProg (ModuleLWE.encodeSecret
      (0 : Fin (θ.params κ).rank → Fin (θ.params κ).N → ZMod (θ.params κ).q))).cost : ℝ) ≤
      C₀ * (((θ.rank κ * 2 ^ θ.logN κ : ℕ) : ℝ) + 1) ^ 2 := by
    have hcast : ((constWordProg (ModuleLWE.encodeSecret
        (0 : Fin (θ.params κ).rank → Fin (θ.params κ).N → ZMod (θ.params κ).q))).cost : ℝ) ≤
        (((100000 * ((MultiTapeTM.frame (MultiTapeTM.encNat 0)).length + 2) ^ 2 : ℕ) *
          ((θ.params κ).rank * (θ.params κ).N + 1) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast hcost_nat
    refine hcast.trans (le_of_eq ?_)
    dsimp [C₀, ModuleLWERegime.params]
    push_cast
    ring
  have hlog_le_k : Real.logb 2 κ ≤ (κ : ℝ) := by
    have hlt := Nat.lt_two_pow_self (n := κ)
    have hlt' : (κ : ℝ) < (2 : ℝ) ^ (κ : ℝ) := by
      simpa using (show (κ : ℝ) < ((2 ^ κ : ℕ) : ℝ) by exact_mod_cast hlt)
    exact (Real.logb_lt_iff_lt_rpow (by norm_num) hpos).mpr hlt' |>.le
  have hlog_pow : (Real.logb 2 κ) ^ (θ.profile.dim.e : ℝ) ≤ (κ : ℝ) ^ (|(θ.profile.dim.e : ℝ)|) := by
    calc (Real.logb 2 κ) ^ (θ.profile.dim.e : ℝ)
        ≤ (Real.logb 2 κ) ^ (|(θ.profile.dim.e : ℝ)|) :=
          Real.rpow_le_rpow_of_exponent_le hlog.le (le_abs_self _)
      _ ≤ (κ : ℝ) ^ (|(θ.profile.dim.e : ℝ)|) :=
          Real.rpow_le_rpow (by linarith) hlog_le_k (abs_nonneg _)
  have hdim_upper : ((θ.rank κ * 2 ^ θ.logN κ : ℕ) : ℝ) ≤
      (θ.profile.dim.hi : ℝ) * (κ : ℝ) ^ aDim := by
    calc ((θ.rank κ * 2 ^ θ.logN κ : ℕ) : ℝ)
        ≤ θ.profile.dim.hiMono.eval κ := hdim.2
      _ = (θ.profile.dim.hi : ℝ) * (κ : ℝ) ^ (θ.profile.dim.d : ℝ) *
            (Real.logb 2 κ) ^ (θ.profile.dim.e : ℝ) := rfl
      _ ≤ (θ.profile.dim.hi : ℝ) * (κ : ℝ) ^ (θ.profile.dim.d : ℝ) *
            (κ : ℝ) ^ (|(θ.profile.dim.e : ℝ)|) := by
          have hhi : 0 ≤ (θ.profile.dim.hi : ℝ) * (κ : ℝ) ^ (θ.profile.dim.d : ℝ) := by
            have := θ.profile.dim.hi_pos
            positivity
          exact mul_le_mul_of_nonneg_left hlog_pow hhi
      _ = (θ.profile.dim.hi : ℝ) * (κ : ℝ) ^ ((θ.profile.dim.d : ℝ) + |(θ.profile.dim.e : ℝ)|) := by
          rw [mul_assoc, ← Real.rpow_add hpos]
      _ ≤ (θ.profile.dim.hi : ℝ) * (κ : ℝ) ^ aDim := by
          have hhi : 0 ≤ (θ.profile.dim.hi : ℝ) := by
            have := θ.profile.dim.hi_pos; positivity
          refine mul_le_mul_of_nonneg_left ?_ hhi
          apply Real.rpow_le_rpow_of_exponent_le hκ1.le
          dsimp [aDim]; linarith
  have h1_le : (1 : ℝ) ≤ (κ : ℝ) ^ aDim := by
    have hd_nonneg : (0 : ℝ) ≤ (θ.profile.dim.d : ℝ) := by
      rcases θ.profile.dim_growing with hd0 | ⟨hd0, _⟩
      · exact_mod_cast hd0.le
      · exact_mod_cast hd0.ge
    have ha_pos : 0 ≤ aDim := by dsimp [aDim]; positivity
    simpa using Real.rpow_le_rpow_of_exponent_le hκ1.le ha_pos
  have hsum_le : ((θ.rank κ * 2 ^ θ.logN κ : ℕ) : ℝ) + 1 ≤
      (2 * (θ.profile.dim.hi : ℝ) + 1) * (κ : ℝ) ^ aDim := by
    have hhi : 0 ≤ (θ.profile.dim.hi : ℝ) := by have := θ.profile.dim.hi_pos; positivity
    have hrp : 0 ≤ (κ : ℝ) ^ aDim := Real.rpow_nonneg hpos.le _
    nlinarith
  have hsq : (((θ.rank κ * 2 ^ θ.logN κ : ℕ) : ℝ) + 1) ^ 2 ≤
      (2 * (θ.profile.dim.hi : ℝ) + 1) ^ 2 * ((κ : ℝ) ^ (2 * aDim)) := by
    calc (((θ.rank κ * 2 ^ θ.logN κ : ℕ) : ℝ) + 1) ^ 2
        ≤ ((2 * (θ.profile.dim.hi : ℝ) + 1) * (κ : ℝ) ^ aDim) ^ 2 :=
          pow_le_pow_left₀ (by positivity) hsum_le 2
      _ = (2 * (θ.profile.dim.hi : ℝ) + 1) ^ 2 * ((κ : ℝ) ^ aDim) ^ (2 : ℕ) := by ring
      _ = (2 * (θ.profile.dim.hi : ℝ) + 1) ^ 2 * ((κ : ℝ) ^ (2 * aDim)) := by
          rw [← Real.rpow_natCast ((κ : ℝ) ^ aDim) 2, ← Real.rpow_mul hpos.le,
            show aDim * (2 : ℕ) = 2 * aDim by push_cast; ring]
  refine hcost_real.trans ?_
  calc C₀ * (((θ.rank κ * 2 ^ θ.logN κ : ℕ) : ℝ) + 1) ^ 2
      ≤ C₀ * ((2 * (θ.profile.dim.hi : ℝ) + 1) ^ 2 * (κ : ℝ) ^ (2 * aDim)) :=
        mul_le_mul_of_nonneg_left hsq (by dsimp [C₀]; positivity)
    _ = C₀ * (2 * (θ.profile.dim.hi : ℝ) + 1) ^ 2 * (κ : ℝ) ^ (2 * aDim) := by ring
    _ ≤ (2 : ℝ) ^ (ε * t.scale κ) := hpb

/-- **Unconditional (`heuristics = []`) proof of `Broken` for `moduleLWESearch`.** -/
theorem moduleLWESearch_broken (θ : ModuleLWERegime) (t : Growth)
    (hcost : secretGuessCost θ.secretMode θ.profile = some t) :
    Broken (moduleLWESearch.problem θ) t := by
  intro ε hε
  let A : ℕ → Program := fun κ =>
    constWordProg (ModuleLWE.encodeSecret
      (0 : Fin (θ.params κ).rank → Fin (θ.params κ).N → ZMod (θ.params κ).q))
  refine ⟨A, ?_⟩
  apply Filter.Eventually.frequently
  have hlarge : ∀ᶠ κ : ℕ in atTop, 1 < (κ : ℝ) :=
    (tendsto_natCast_atTop_atTop (R := ℝ)).eventually_gt_atTop 1
  cases hmode : θ.secretMode with
  | cbd =>
    rw [hmode] at hcost
    unfold secretGuessCost at hcost
    dsimp only at hcost
    split_ifs at hcost with hd
    injection hcost with ht
    have htd : 0 < t.d := by rw [← ht]; exact hd
    have htc : t.c = 2 * θ.profile.dim.hi * θ.profile.eta.hi := by rw [← ht]
    have htde : ∀ κ, t.scale κ =
        (κ : ℝ) ^ ((θ.profile.dim.d + θ.profile.eta.d : ℚ) : ℝ) *
          (Real.logb 2 κ) ^ ((θ.profile.dim.e + θ.profile.eta.e : ℚ) : ℝ) := by
      intro κ; rw [← ht]; rfl
    have hcost_ev := dim_cost_eventually_le θ t htd hε
    filter_upwards [hlarge, θ.fits.1, θ.fits.2.2.1, hcost_ev] with κ hκ hdim heta hAcost
    have hpos : 0 < (κ : ℝ) := by linarith
    have hlog_pos : 0 < Real.logb 2 κ := Real.logb_pos (by norm_num) hκ
    have hprob_enn : ((1 / 4 : ENNReal) ^ (θ.η κ)) ^ ((θ.params κ).rank * (θ.params κ).N) ≤
        ModuleLWE.secretLaw (θ.params κ) 0 := by
      have hsec : (θ.params κ).secret = .cbd (θ.η κ) := by
        simp [ModuleLWERegime.params, hmode, SecretMode.toDist]
      calc ((1 / 4 : ENNReal) ^ (θ.η κ)) ^ ((θ.params κ).rank * (θ.params κ).N)
          ≤ (ModuleLWE.coeffLaw (θ.params κ).q (θ.params κ).secret 0) ^
              ((θ.params κ).rank * (θ.params κ).N) := by
            rw [hsec]
            exact pow_le_pow_left' (coeffLaw_cbd_zero_ge (θ.params κ).q (θ.η κ)) _
        _ ≤ ModuleLWE.secretLaw (θ.params κ) 0 := secretLaw_zero_ge (θ.params κ)
    have hgain_ge : (2 : ℝ) ^ (-(2 * (θ.η κ : ℝ) * ((θ.rank κ * 2 ^ θ.logN κ : ℕ) : ℝ))) ≤
        (moduleLWESearch.problem θ κ).gain (A κ) := by
      have h1 : (moduleLWESearch.problem θ κ).gain (A κ) =
          (A κ).solveProb (ModuleLWE.searchLaw (θ.params κ)) := rfl
      rw [h1]
      refine le_trans ?_ (solveProb_zeroSecret_ge (θ.params κ))
      have hfin := PMF.apply_ne_top (ModuleLWE.secretLaw (θ.params κ)) 0
      have htoReal := (ENNReal.toReal_le_toReal (by simp) hfin).mpr hprob_enn
      refine le_trans ?_ htoReal
      rw [← pow_mul, ENNReal.toReal_pow]
      have h14 : ((1 / 4 : ENNReal).toReal) = (2 : ℝ) ^ (-(2 : ℝ)) := by
        norm_num [ENNReal.toReal_inv]
      rw [h14, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      apply le_of_eq
      congr 1
      dsimp [ModuleLWERegime.params]
      push_cast
      ring
    have hgain_pos : 0 < (moduleLWESearch.problem θ κ).gain (A κ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hgain_ge
    refine ⟨hgain_pos, ?_⟩
    have hexp_le : 2 * (θ.η κ : ℝ) * ((θ.rank κ * 2 ^ θ.logN κ : ℕ) : ℝ) ≤
        (t.c : ℝ) * t.scale κ := by
      have hmul : (θ.η κ : ℝ) * ((θ.rank κ * 2 ^ θ.logN κ : ℕ) : ℝ) ≤
          θ.profile.eta.hiMono.eval κ * θ.profile.dim.hiMono.eval κ :=
        mul_le_mul heta.2 hdim.2 (by positivity)
          (le_trans (by positivity : (0 : ℝ) ≤ (θ.η κ : ℝ)) heta.2)
      calc 2 * (θ.η κ : ℝ) * ((θ.rank κ * 2 ^ θ.logN κ : ℕ) : ℝ)
          ≤ 2 * (θ.profile.eta.hiMono.eval κ * θ.profile.dim.hiMono.eval κ) := by linarith
        _ = (t.c : ℝ) * t.scale κ := by
            rw [htc, htde κ]
            simp only [Mono.eval, Band.hiMono, Rat.cast_mul, Rat.cast_add, Rat.cast_ofNat,
              Real.rpow_add hpos, Real.rpow_add hlog_pos]
            ring
    have hgain_ge' : (2 : ℝ) ^ (-((t.c : ℝ) * t.scale κ)) ≤
        (moduleLWESearch.problem θ κ).gain (A κ) := by
      refine le_trans ?_ hgain_ge
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hexp_le)
    calc ((A κ).cost : ℝ)
        ≤ (2 : ℝ) ^ (ε * t.scale κ) := hAcost
      _ = t.bound ε κ * (2 : ℝ) ^ (-((t.c : ℝ) * t.scale κ)) := by
          unfold Growth.bound
          rw [← Real.rpow_add (by norm_num)]
          congr 1
          ring
      _ ≤ t.bound ε κ * (moduleLWESearch.problem θ κ).gain (A κ) :=
          mul_le_mul_of_nonneg_left hgain_ge' (Real.rpow_nonneg (by norm_num) _)
  | uniform =>
    rw [hmode] at hcost
    unfold secretGuessCost at hcost
    dsimp only at hcost
    split_ifs at hcost with hd
    injection hcost with ht
    have htd : 0 < t.d := by rw [← ht]; exact hd
    have htc : t.c = θ.profile.dim.hi * θ.profile.logq.hi := by rw [← ht]
    have htde : ∀ κ, t.scale κ =
        (κ : ℝ) ^ ((θ.profile.dim.d + θ.profile.logq.d : ℚ) : ℝ) *
          (Real.logb 2 κ) ^ ((θ.profile.dim.e + θ.profile.logq.e : ℚ) : ℝ) := by
      intro κ; rw [← ht]; rfl
    have hcost_ev := dim_cost_eventually_le θ t htd hε
    filter_upwards [hlarge, θ.fits.1, θ.fits.2.1, hcost_ev] with κ hκ hdim hlogq hAcost
    have hpos : 0 < (κ : ℝ) := by linarith
    have hlog_pos : 0 < Real.logb 2 κ := Real.logb_pos (by norm_num) hκ
    have hq_pos : 0 < (θ.q κ : ℝ) := by have := θ.q_ge κ; positivity
    have hprob_enn : ((θ.q κ : ENNReal)⁻¹) ^ ((θ.params κ).rank * (θ.params κ).N) ≤
        ModuleLWE.secretLaw (θ.params κ) 0 := by
      have hsec : (θ.params κ).secret = .uniform := by
        simp [ModuleLWERegime.params, hmode, SecretMode.toDist]
      calc ((θ.q κ : ENNReal)⁻¹) ^ ((θ.params κ).rank * (θ.params κ).N)
          = (ModuleLWE.coeffLaw (θ.params κ).q (θ.params κ).secret 0) ^
              ((θ.params κ).rank * (θ.params κ).N) := by
            rw [hsec, coeffLaw_uniform_zero_eq]; rfl
        _ ≤ ModuleLWE.secretLaw (θ.params κ) 0 := secretLaw_zero_ge (θ.params κ)
    have hgain_ge : (2 : ℝ) ^ (-(Real.logb 2 (θ.q κ) * ((θ.rank κ * 2 ^ θ.logN κ : ℕ) : ℝ))) ≤
        (moduleLWESearch.problem θ κ).gain (A κ) := by
      have h1 : (moduleLWESearch.problem θ κ).gain (A κ) =
          (A κ).solveProb (ModuleLWE.searchLaw (θ.params κ)) := rfl
      rw [h1]
      refine le_trans ?_ (solveProb_zeroSecret_ge (θ.params κ))
      have hfin := PMF.apply_ne_top (ModuleLWE.secretLaw (θ.params κ)) 0
      have hne1 : ((θ.q κ : ENNReal)⁻¹) ^ ((θ.params κ).rank * (θ.params κ).N) ≠ ⊤ := by
        have hq0 : (θ.q κ : ENNReal) ≠ 0 := by
          have := θ.q_ge κ
          exact_mod_cast (by omega : θ.q κ ≠ 0)
        exact ENNReal.pow_ne_top (ENNReal.inv_ne_top.mpr hq0)
      have htoReal := (ENNReal.toReal_le_toReal hne1 hfin).mpr hprob_enn
      refine le_trans ?_ htoReal
      rw [ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_natCast]
      have hq_inv : ((θ.q κ : ℝ)⁻¹) = (2 : ℝ) ^ (-Real.logb 2 (θ.q κ)) := by
        rw [Real.rpow_neg (by norm_num), Real.rpow_logb (by norm_num) (by norm_num) hq_pos]
      rw [hq_inv, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
      apply le_of_eq
      congr 1
      dsimp [ModuleLWERegime.params]
      push_cast
      ring
    have hgain_pos : 0 < (moduleLWESearch.problem θ κ).gain (A κ) :=
      lt_of_lt_of_le (Real.rpow_pos_of_pos (by norm_num) _) hgain_ge
    refine ⟨hgain_pos, ?_⟩
    have hexp_le : Real.logb 2 (θ.q κ) * ((θ.rank κ * 2 ^ θ.logN κ : ℕ) : ℝ) ≤
        (t.c : ℝ) * t.scale κ := by
      have hq_log_nonneg : 0 ≤ Real.logb 2 (θ.q κ) :=
        Real.logb_nonneg (by norm_num) (by have := θ.q_ge κ; exact_mod_cast (by omega : 1 ≤ θ.q κ))
      have hmul : Real.logb 2 (θ.q κ) * ((θ.rank κ * 2 ^ θ.logN κ : ℕ) : ℝ) ≤
          θ.profile.logq.hiMono.eval κ * θ.profile.dim.hiMono.eval κ :=
        mul_le_mul hlogq.2 hdim.2 (by positivity) (le_trans hq_log_nonneg hlogq.2)
      calc Real.logb 2 (θ.q κ) * ((θ.rank κ * 2 ^ θ.logN κ : ℕ) : ℝ)
          ≤ θ.profile.logq.hiMono.eval κ * θ.profile.dim.hiMono.eval κ := hmul
        _ = (t.c : ℝ) * t.scale κ := by
            rw [htc, htde κ]
            simp only [Mono.eval, Band.hiMono, Rat.cast_mul, Rat.cast_add,
              Real.rpow_add hpos, Real.rpow_add hlog_pos]
            ring
    have hgain_ge' : (2 : ℝ) ^ (-((t.c : ℝ) * t.scale κ)) ≤
        (moduleLWESearch.problem θ κ).gain (A κ) := by
      refine le_trans ?_ hgain_ge
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (neg_le_neg hexp_le)
    calc ((A κ).cost : ℝ)
        ≤ (2 : ℝ) ^ (ε * t.scale κ) := hAcost
      _ = t.bound ε κ * (2 : ℝ) ^ (-((t.c : ℝ) * t.scale κ)) := by
          unfold Growth.bound
          rw [← Real.rpow_add (by norm_num)]
          congr 1
          ring
      _ ≤ t.bound ε κ * (moduleLWESearch.problem θ κ).gain (A κ) :=
          mul_le_mul_of_nonneg_left hgain_ge' (Real.rpow_nonneg (by norm_num) _)

theorem lweSearch_broken (θ : LWERegime) (t : Growth)
    (hcost : secretGuessCost θ.secretMode θ.profile = some t) :
    Broken (lweSearch.problem θ) t :=
  moduleLWESearch_broken θ.toModuleRegime t hcost

theorem ringLWESearch_broken (θ : RingLWERegime) (t : Growth)
    (hcost : secretGuessCost θ.secretMode θ.profile = some t) :
    Broken (ringLWESearch.problem θ) t :=
  moduleLWESearch_broken θ.toModuleRegime t hcost

end AssumptionLedger.Attacks.Unconditional

import PE.ExpLUT.ReductionCircuit
import PE.ExpLUT.GameHybrid

/-!
# The attribute-hiding reduction and its simulated experiment

`RealizesK` requires the circuit `reduction S κ A` to produce exactly the law `simInstK`
for every instance and every adversary. `heffC_of` combines the setup, oracle, key, assembly
and cost proofs. The resulting factor is eventually bounded by `2^(28 κ)`.

## Connecting the circuit to the security game

* `oracleR` returns the empty word for an authorized key query and raises `bad`. This specifies
  the response even on views outside the real game's support. `Hide.runWith_oracleR` identifies
  the run with the masked experiment. The real game agrees with its masked version for
  admissible adversaries.
* The circuit uses bounded fair coins to sample ring elements with `unifRing`. Its secret consists
  of the attribute and selection coins `(x, cs)`. `MP12.simInstC_eqW` rewrites the resulting
  experiment as the game at `redU`. `Hide.redClose` bounds the distance to the uniform view
  `red`, and `MP12.split_key` accounts for this sampling error in the security bound.
* For an unauthorized key query the circuit samples a Gaussian preimage with the simulated
  trapdoor. `KeyLaw` equates the resulting distribution with a key law `keyR` of the instance and
  the secret `(x, cs)`; `specC`, `simInstC` and `RealizesC` are the case of a law of the public
  key of the view (`viewKey`).
-/

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf Dim Arch Cslib Filter
open AdvancedCryptography.PE AdvancedCryptography.PE.BranchingProgram

/-! ### The experiment with authorized key queries answered by the empty word -/

section Oracle

variable {U : Universe} {Sig : Type}

open Classical in
/-- **The experiment's oracle**, as `Generic.oracleWith sp sp.setup`, except that an authorized key
query is answered with the empty word (it still raises `bad`). -/
def oracleR (sp : Generic.Spec U Sig) :
    Fin 3 × List Bool → StateT (Generic.GState U Sig) PMF (List Bool) := fun q s =>
  if q.1 = selectOp then
    match s.attr, decode U.encAttr q.2 with
    | none, some x => (sp.setup x).map fun σ => (sp.pub σ, { s with attr := some x, sec := some σ })
    | _, _ => PMF.pure ([], s)
  else if q.1 = keyGenOp then
    match s.attr, s.sec with
    | some x, some σ =>
      if sp.auth q.2 x then PMF.pure ([], { s with bad := true })
      else (sp.key σ q.2).map fun sk => (sk, s)
    | _, _ => PMF.pure ([], s)
  else
    match s.attr, s.sec, s.msg, decode U.encMsg q.2 with
    | some _, some σ, none, some μ => (sp.chal σ μ).map fun ct => (ct, { s with msg := some μ })
    | _, _, _, _ => PMF.pure ([], s)

end Oracle

/-! ### The simulated experiment -/

section Target

variable (S κ : ℕ) (hS : 0 < S)

/-- The predicate class at the width `S`. -/
abbrev PC := Growing.BranchingPrograms S hS κ

/-- The selection coins at `(S, κ)`. -/
abbrev selCoins : ℕ := selN (dims S κ) κ (floodBits S κ)

/-- The view of the secret `(x, cs)` on the instance `inst`. -/
def view (inst : Bridge.CInst (dims S κ)) (σ : Growing.Attribute κ × List Bool) :
    MPKt (dims S κ) κ × CTt (dims S κ) κ :=
  redView (dims S κ) κ S (floodBits S κ) inst (Predicate.attr σ.1) σ.2

/-- The type of a key law of the reduction at `(S, κ)`: the key of a predicate is drawn from a law
of the instance and the whole secret `(x, cs)` (the selected attribute and the selection coins;
the trapdoor of the reduction is a function of them). -/
abbrev KeyR : Type :=
  Bridge.CInst (dims S κ) → Growing.Attribute κ × List Bool → (PC S κ hS).Desc → PMF (List Bool)

/-- **The simulated challenger** on the instance `inst`: the secret is the attribute and the
selection coins; the public key and the challenge are those of the view, and the key of a
predicate `C` is drawn from `keyR inst (x, cs) C`. -/
def specK (keyR : KeyR S κ hS) (inst : Bridge.CInst (dims S κ)) :
    Generic.Spec (Growing.univ κ) (Growing.Attribute κ × List Bool) where
  setup x := (BitString.uniformList (selCoins S κ)).map fun cs => (x, cs)
  pub σ := mpkWord (dims S κ) (view S κ inst σ).1
  key σ := keyOf (Growing.univ κ) (PC S κ hS) (keyR inst) σ
  chal σ μ := PMF.pure (ctWord (dims S κ)
    (shiftCT (half (dims S κ)) (msgR (dims S κ) μ) (view S κ inst σ).2))
  auth := authOf (Growing.univ κ) (PC S κ hS)

/-- **The run the reduction realizes**: the adversary's output word (`outWord`) in the experiment
with the oracle `oracleR` and the simulated challenger `specK`. -/
def simInstK (keyR : KeyR S κ hS) (A : Program 3) (inst : Bridge.CInst (dims S κ)) :
    PMF (List Bool) :=
  ((ProbOracleComp.runWith (oracleR (specK S κ hS keyR inst)) (A.runOracle (pwOf κ)) {}).map
    Generic.obs).map (outWord (Growing.univ κ))

/-- `B` realizes the simulated experiment with the key law `keyR` against `A` on the instance
words. -/
def RealizesK (keyR : KeyR S κ hS) (A : Program 3) (B : Program) : Prop :=
  ∀ inst : Bridge.CInst (dims S κ), B.run (Bridge.enc (dims S κ) inst) = simInstK S κ hS keyR A inst

/-- The key law of the reduction given by a key law `keyW` of the public key of the view. -/
abbrev viewKey (keyW : MPKt (dims S κ) κ → (PC S κ hS).Desc → PMF (List Bool)) : KeyR S κ hS :=
  fun inst σ => keyW (view S κ inst σ).1

/-- The simulated challenger whose keys are drawn from a law of the public key of the view. -/
abbrev specC (keyW : MPKt (dims S κ) κ → (PC S κ hS).Desc → PMF (List Bool))
    (inst : Bridge.CInst (dims S κ)) :
    Generic.Spec (Growing.univ κ) (Growing.Attribute κ × List Bool) :=
  specK S κ hS (viewKey S κ hS keyW) inst

/-- The run the reduction realizes, with keys drawn from a law of the public key of the view. -/
abbrev simInstC (keyW : MPKt (dims S κ) κ → (PC S κ hS).Desc → PMF (List Bool)) (A : Program 3)
    (inst : Bridge.CInst (dims S κ)) : PMF (List Bool) :=
  simInstK S κ hS (viewKey S κ hS keyW) A inst

/-- `B` realizes the simulated experiment with keys drawn from a law of the public key of the
view. -/
abbrev RealizesC (keyW : MPKt (dims S κ) κ → (PC S κ hS).Desc → PMF (List Bool)) (A : Program 3)
    (B : Program) : Prop :=
  RealizesK S κ hS (viewKey S κ hS keyW) A B

end Target

/-! ### Handlers and the encoding of the state -/

/-- The monad of the reduction's run: failure and coins. -/
abbrev NB := OptionT PMF

/-- The state of the simulated experiment. -/
abbrev St (κ : ℕ) := Generic.GState (Growing.univ κ) (Growing.Attribute κ × List Bool)

/-- The monad of the adversary's run against the simulated experiment. -/
abbrev NA (κ : ℕ) := OptionT (StateT (St κ) PMF)

/-- The reduction's handler: fair coins, and no oracle. -/
def HB : Handler NB where
  coins n := OptionT.lift (ProbComp.eval (Program.coins n))
  oracle _ _ _ := failure

/-- The adversary's handler against the stateful oracle `O`: fair coins, and the query of channel
`i < 3` answered by `O`, as `Program.handler` under `ProbOracleComp.runWith O`. -/
def HA {κ : ℕ} (O : Fin 3 × List Bool → StateT (St κ) PMF (List Bool)) : Handler (NA κ) where
  coins n := OptionT.mk fun st => (ProbComp.eval (Program.coins n)).map fun c => (some c, st)
  oracle o ins outs :=
    match o.toNat? with
    | some i =>
      if h : i < 3 then do
        let a ← (OptionT.lift (O (⟨i, h⟩, Program.wordOf ins)) : NA κ (List Bool))
        pure (Program.wordIn outs a)
      else failure
    | none => failure

section Encoding

variable (C : Consts)

/-- The coefficients of the ring elements of a list. -/
def coefsL (l : List (Rg C.D)) : List ℕ := l.flatMap (coefsOf C.D)

/-- The gadget row `G⁽ρ⁾` (`2K` ring elements, column `(r, i)` at `r K + i`). -/
def gRow (ρ : ℕ) : List ℕ :=
  coefsL C ((List.range (2 * C.D.K)).map fun q =>
    if q / C.D.K = ρ then gad C.D.N C.D.K (q % C.D.K) else 0)

/-- The programming rows of the selection coins `cs`: the bit `zr i w` as the ring element `0`
or `1`, row `i` in the order `prL`, as `SampleBit` writes them into `r.Zm`. -/
def zmOf (cs : List Bool) : List ℕ :=
  coefsL C (((cs.drop (offZ C.D C.κ (floodBits C.S C.κ))).take ((prL C.D C.κ).length * C.D.mb)).map
    fun z => (SigabaNeo.Lattices.bitVal z : Rg C.D))

/-- The contents of the reduction's own buffer `name` in the state `st`, on the instance `inst`,
with the length `il` written for the adversary's input regions after the first (`none`: zero).
The constants are those `init` writes; `r.mpk`, `r.ct`, `r.Zm`, `r.xb` hold the view, the
programming rows and the attribute of the selected secret. -/
def ownVal (inst : Bridge.CInst C.D) (il : ℕ) (st : St C.κ) (name : String) : Option (List ℕ) :=
  let ic := instCoefs C.D inst
  let vw := fun (σ : Growing.Attribute C.κ × List Bool) =>
    redView C.D C.κ C.S (floodBits C.S C.κ) inst (Predicate.attr σ.1) σ.2
  if name = "r.x" then
    some ((Program.wordIn [(C.Nx, 1), (1, C.W)] (Bridge.enc C.D inst)).getD 0 [])
  else if name = "r.xl" then
    some ((Program.wordIn [(C.Nx, 1), (1, C.W)] (Bridge.enc C.D inst)).getD 1 [])
  else if name = "r.iaB" then some (ic.getD 0 [])
  else if name = "r.ivB" then some (ic.getD 1 [])
  else if name = "r.iad" then some (ic.getD 2 [])
  else if name = "r.ivd" then some (ic.getD 3 [])
  else if name = "r.iaH" then some (ic.getD 4 [])
  else if name = "r.ivH" then some (ic.getD 5 [])
  else if name = "r.one" then some (coefsOf C.D 1)
  else if name = "r.e10" then some (coefsL C [1, 0])
  else if name = "r.e01" then some (coefsL C [0, 1])
  else if name = "r.g0" then some (gRow C 0)
  else if name = "r.g1" then some (gRow C 1)
  else if name = "r.Mn" then some [C.Lmpk % 2 ^ C.W]
  else if name = "r.Cn" then some [C.Lct % 2 ^ C.W]
  else if name = "r.Kn" then some [C.Lsk % 2 ^ C.W]
  else if name = "r.oneW" then some [1 % 2 ^ C.W]
  else if name = "r.sel" then some [st.attr.isSome.toNat]
  else if name = "r.used" then some [st.msg.isSome.toNat]
  else if name = "r.xb" then st.sec.map fun σ => (List.ofFn σ.1).map Fin.val
  else if name = "r.mpk" then st.sec.map fun σ => coefsL C (mpkList (vw σ).1)
  else if name = "r.ct" then st.sec.map fun σ => coefsL C (ctList (vw σ).2)
  else if name = "r.Zm" then st.sec.map fun σ => zmOf C σ.2
  else if name = "r.one1" then some [1]
  else if name = "r.in" then some (bitsToNats C.inp)
  else if name = "r.inl" then some [C.inpLen]
  else if name = "r.il" then some [il]
  else none

/-- **The reduction's own part of the store**, in the order of its buffers; every scratch buffer
is zero. -/
def E (inst : Bridge.CInst C.D) (il : ℕ) (st : St C.κ) : Store :=
  (ownBuffers C).map fun b =>
    (b.name, match ownVal C inst il st b.name with
      | some v => v.toArray
      | none => Array.replicate (b.length.eval 0 fun _ => 0) 0)

/-- The reduction's store: its own part, then the adversary's store renamed. -/
def encS (inst : Bridge.CInst C.D) (il : ℕ) (st : St C.κ) (s : Store) : Store :=
  E C inst il st ++ s.prefixed ap

/-- The states the encoding is faithful for: the secret is set exactly with the attribute, its
attribute is the selected one, and its coins have the selection length. -/
def Good (st : St C.κ) : Prop :=
  st.attr.isSome = st.sec.isSome ∧ ∀ σ, st.sec = some σ →
    st.attr = some σ.1 ∧ σ.2.length = selN C.D C.κ (floodBits C.S C.κ)

/-- The widths of lengths and counters hold every constant of the reduction. -/
def WideEnough : Prop :=
  C.L + C.Lans + C.Nx + C.inpLen + 8 * C.κ < 2 ^ C.W

/-- The store `σ` with the query word `w` in `r.q` (its bits, padded to `L`) and `r.ql`. -/
def withQuery (w : List Bool) (σ : Store) : Store :=
  (σ.put "r.q" (fit C.L (bitsToNats w)).toArray).put "r.ql" #[w.length % 2 ^ C.W]

/-- The store `σ` with the answer word `a` in `r.ans` (its bits, padded to `Lans`) and `r.al`. -/
def withAns (a : List Bool) (σ : Store) : Store :=
  (σ.put "r.ans" (fit C.Lans (bitsToNats a)).toArray).put "r.al" #[a.length % 2 ^ C.W]

end Encoding

/-! ### The parts of the proof -/

/-- The input arrays of the adversary's algorithm `a` at `κ`. -/
def advInputs (A : Implementation) (kA κ : ℕ) (a : Algorithm) : List (Array ℕ) :=
  (Program.wordIn (Program.shapes A kA a.inputs) (pwOf κ)).map List.toArray

/-- The input arrays of the reduction on the instance `inst`. -/
def redInputs (C : Consts) (inst : Bridge.CInst C.D) : List (Array ℕ) :=
  (Program.wordIn [(C.Nx, 1), (1, C.W)] (Bridge.enc C.D inst)).map List.toArray

/-- The length the setup writes into the regions of the adversary's input after the first. -/
def ilOf (C : Consts) (ins : List String) (shapes : List (ℕ × ℕ)) : ℕ :=
  match ins.zip shapes with
  | [] => 0
  | (_, (n0, w0)) :: _ => min C.inpLen (n0 * w0)

/-- **Part 0, the key law** (proved in `PE.ExpLUT.ReductionKey*`): for a selected secret
`σ = (x, cs)` and the word of a predicate `C` that does not authorize `x`, the own algorithm
`key` followed by `clear1`, run on the encoding of the state with the query word in `r.q` and
`r.ql`, leaves the encoding with the answer word in `r.ans` and `r.al`, the answer drawn from
`keyR inst σ C`, a law of the instance and the whole secret (the trapdoor of the reduction is a
function of them). A law `keyW mpk C` of the public key `mpk` of the view is the case
`keyR κ = viewKey S κ hS (keyW κ)`. -/
def KeyLaw (S : ℕ) (hS : 0 < S) (keyR : ∀ κ, KeyR S κ hS) : Prop :=
  ∀ (C : Consts) (hC : C.S = S) (A : Implementation) (kA : ℕ) (a : Algorithm)
    (inst : Bridge.CInst C.D) (il : ℕ) (env : String → ℕ) (st : St C.κ) (s : Store)
    (σ : Growing.Attribute C.κ × List Bool) (Cd : (PC S C.κ hS).Desc),
    1 ≤ C.κ → WideEnough C → Good C st → st.sec = some σ →
    (PC S C.κ hS).eval Cd σ.1 = false → (SigabaNeo.DSL.bits Cd).length ≤ C.L →
    (Node.run (rcircuit C A kA a) kA HB (.seq [ownNode C "key", clear1 C]) env
        (withQuery C (SigabaNeo.DSL.bits Cd) (encS C inst il st s))).run =
      (keyR C.κ (hC ▸ inst) σ Cd).map fun ans =>
        some (withAns C ans (encS C inst il st s))

/-- **Part 1, one oracle node** (proved in `PE.ExpLUT.ReductionOracle*`): at the top level
of the reduction's circuit, the replacement of an oracle node of the adversary, run on the encoding
of a good state, has the law of the adversary's oracle node against the simulated experiment, read
through the encoding; the queries fit `L` bits (the adversary pays the glue of its first region,
which bounds `L`), and `1 ≤ L` (`consts` sets `L := A.cost + 1`; `chal` reads the first query bit). The channels: the own algorithms `sel`, `key` (with `KeyLaw` for the keys of
unauthorized predicates; every other key query is answered with the empty word) and `chal` of
`PE.ExpLUT.ReductionOwn`; regions use the shared port operations
(`QueryRead`, `PortWrite`, `LenRegion`). -/
def OracleGoal (S : ℕ) (hS : 0 < S) (keyR : ∀ κ, KeyR S κ hS) : Prop :=
  ∀ (C : Consts) (hC : C.S = S) (A : Implementation) (kA : ℕ) (a : Algorithm)
    (inst : Bridge.CInst C.D) (il : ℕ) (o : String) (ins outs : List (Ref × Size))
    (env : String → ℕ) (st : St C.κ) (s : Store),
    1 ≤ C.L → 1 ≤ C.κ → WideEnough C → Good C st → KeyLaw S hS keyR →
    (∀ rc ∈ ins.take 2, rc.2.eval kA env * widthAt A kA env rc.1 ≤ C.L) →
    (Node.run (rcircuit C A kA a) kA HB
        (handle C (opre A) o (ins.map fun (r, c) => (r.prefixed ap, c, wexp A r.buf))
          (outs.map fun (r, c) => (r.prefixed ap, c, wexp A r.buf))) env (encS C inst il st s)).run =
      ((Node.run A kA (HA (oracleR (specK S C.κ hS (keyR C.κ) (hC ▸ inst)))) (.oracle o ins outs)
          env s).run.run st).map fun q => q.1.map (encS C inst il q.2)

/-- **Part 2, the setup** (proved in `PE.ExpLUT.ReductionSetup`): from the reduction's initial
store, the setup leaves the encoding of the initial state followed by the adversary's initial
store. -/
def SetupGoal : Prop :=
  ∀ (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) (inst : Bridge.CInst C.D),
    WideEnough C →
    A.inputsFit kA a.inputs (advInputs A kA C.κ a) = true →
    Node.run (rcircuit C A kA a) kA HB (setup C A a.inputs)
        ((rcircuit C A kA a).sizeEnv kA)
        ((rcircuit C A kA a).initStore kA ["r.x", "r.xl"] (redInputs C inst)) =
      pure (encS C inst (ilOf C a.inputs (Program.shapes A kA a.inputs)) {}
        (A.initStore kA a.inputs (advInputs A kA C.κ a)))

/-- **Part 3, the assembly** (proved in `PE.ExpLUT.ReductionAssemble`): the simulation of every node of the adversary's expanded body from Parts 1 and 2,
the selection check (`selCheck` fails exactly when no attribute was selected, where `outWord` is
empty), and the interpretation of the trusted handlers give the realization. -/
def AssembleGoal (S : ℕ) (hS : 0 < S) (keyR : ∀ κ, KeyR S κ hS) : Prop :=
  OracleGoal S hS keyR → SetupGoal → KeyLaw S hS keyR →
    ∀ κ, 1 ≤ κ → ∀ A : Program 3, RealizesK S κ hS (keyR κ) A (reduction S κ A)

/-- **Part 4, the cost** (proved in `PE.ExpLUT.ReductionCost*`): the reduction costs at most a
polynomial in `κ` and the adversary's cost, of degree at most `20` in the latter. Every call of
the own code (`ownNode`) has parameters that are constants of the reduction (the dimensions
`dims S κ`, polynomial in `κ`, and `L`, `W`, linear in the adversary's cost); the query reading
and answer writing use the shared port bounds
(`SigabaNeoStd.Circuit.Ports.Cost`). -/
def CostGoal (S : ℕ) : Prop :=
  ∃ c d e : ℕ, e ≤ 20 ∧ ∀ (κ : ℕ) (A : Program 3),
    (reduction S κ A).cost ≤ c * (κ + 1) ^ d * (A.cost + 1) ^ e

/-! ### Efficiency from the parts -/

theorem poly_le_exp (c d e : ℕ) : ∀ᶠ κ in atTop, c * (κ + 1) ^ d * 2 ^ e ≤ 2 ^ (8 * κ) := by
  set M : ℕ := c * 2 ^ e * 2 ^ d
  have h := tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 256)
  have hpos : (0 : ℝ) < 1 / ((M : ℝ) + 1) := by positivity
  filter_upwards [h.eventually (gt_mem_nhds hpos), eventually_ge_atTop 1] with κ hκ h1
  have h256 : (0 : ℝ) < 256 ^ κ := by positivity
  have hlt : (κ : ℝ) ^ d * ((M : ℝ) + 1) < 256 ^ κ := by
    rw [div_lt_div_iff₀ h256 (by positivity), one_mul] at hκ
    linarith
  have hlt' : κ ^ d * (M + 1) < 2 ^ (8 * κ) := by
    have : (2 : ℕ) ^ (8 * κ) = 256 ^ κ := by rw [pow_mul]; norm_num
    rw [this]
    exact_mod_cast hlt
  have hk : (κ + 1) ^ d ≤ 2 ^ d * κ ^ d := by
    rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) d
  calc c * (κ + 1) ^ d * 2 ^ e ≤ c * (2 ^ d * κ ^ d) * 2 ^ e := by gcongr
    _ = M * κ ^ d := by simp only [M]; ring
    _ ≤ κ ^ d * (M + 1) := by nlinarith [Nat.zero_le (κ ^ d)]
    _ ≤ 2 ^ (8 * κ) := hlt'.le

/-- **Efficiency from a polynomial cost bound**, for any family of circuits `red κ A` and any
relation `Rz κ A B` they satisfy: a cost at most a polynomial in `κ` and the adversary's cost, of
degree at most `20` in the latter, gives a cost factor `F κ ≤ 2^{28 κ}` eventually for the
adversaries within the budget `2^κ`, for every charge of their queries. -/
theorem efficient_of_cost {Rz : ℕ → Program 3 → Program → Prop} {red : ℕ → Program 3 → Program}
    (hR : ∀ κ, 1 ≤ κ → ∀ A : Program 3, Rz κ A (red κ A))
    (hC : ∃ c d e : ℕ, e ≤ 20 ∧ ∀ (κ : ℕ) (A : Program 3),
      (red κ A).cost ≤ c * (κ + 1) ^ d * (A.cost + 1) ^ e) :
    ∃ F : ℕ → ℕ, (∀ᶠ κ in atTop, F κ ≤ 2 ^ (28 * κ)) ∧
      ∀ (ch : ℕ → Fin 3 × List Bool → ℕ) (κ : ℕ), 1 ≤ κ → ∀ A : Program 3,
        A.costWith (ch κ) ≤ 2 ^ κ →
        ∃ B : Program, Rz κ A B ∧ B.cost ≤ F κ * A.costWith (ch κ) := by
  obtain ⟨c, d, e, he, hcost⟩ := hC
  refine ⟨fun κ => c * (κ + 1) ^ d * 2 ^ e * 2 ^ (κ * e), ?_, ?_⟩
  · filter_upwards [poly_le_exp c d e] with κ h
    calc c * (κ + 1) ^ d * 2 ^ e * 2 ^ (κ * e) ≤ 2 ^ (8 * κ) * 2 ^ (20 * κ) := by
          refine Nat.mul_le_mul h (Nat.pow_le_pow_right (by norm_num) ?_)
          nlinarith
      _ = 2 ^ (28 * κ) := by rw [← pow_add]; ring_nf
  · intro ch κ hκ A hA
    refine ⟨red κ A, hR κ hκ A, ?_⟩
    have h1 := hcost κ A
    have hle : A.cost ≤ A.costWith (ch κ) := Program.cost_le_costWith _ _
    have hpos : 1 ≤ A.cost := Program.one_le_cost A
    set X := A.costWith (ch κ)
    have h2 : (A.cost + 1) ^ e ≤ 2 ^ e * X ^ e := by
      rw [← mul_pow]; exact Nat.pow_le_pow_left (by omega) e
    have h3 : X ^ e ≤ X * 2 ^ (κ * e) := by
      calc X ^ e ≤ X ^ (e + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        _ = X * X ^ e := by ring
        _ ≤ X * (2 ^ κ) ^ e := by gcongr
        _ = X * 2 ^ (κ * e) := by rw [← pow_mul]
    calc (red κ A).cost ≤ c * (κ + 1) ^ d * (A.cost + 1) ^ e := h1
      _ ≤ c * (κ + 1) ^ d * (2 ^ e * (X * 2 ^ (κ * e))) := by
          gcongr; exact h2.trans (by gcongr)
      _ = c * (κ + 1) ^ d * 2 ^ e * 2 ^ (κ * e) * X := by ring

/-- **Efficiency of the reduction**: from the realization and the cost bound, for every charge of
the adversary's queries not below its cost, at every index `κ ≥ 1` every adversary within the budget `2^κ` has a circuit
realizing the simulated experiment and costing at most `F κ ≤ 2^{28 κ}` times as much. -/
theorem efficient_of {S : ℕ} {hS : 0 < S}
    {keyR : ∀ κ, KeyR S κ hS}
    (hR : ∀ κ, 1 ≤ κ → ∀ A : Program 3, RealizesK S κ hS (keyR κ) A (reduction S κ A))
    (hC : CostGoal S) :
    ∃ F : ℕ → ℕ, (∀ᶠ κ in atTop, F κ ≤ 2 ^ (28 * κ)) ∧
      ∀ (ch : ℕ → Fin 3 × List Bool → ℕ) (κ : ℕ), 1 ≤ κ → ∀ A : Program 3,
        A.costWith (ch κ) ≤ 2 ^ κ →
        ∃ B : Program, RealizesK S κ hS (keyR κ) A B ∧ B.cost ≤ F κ * A.costWith (ch κ) :=
  efficient_of_cost (Rz := fun κ A B => RealizesK S κ hS (keyR κ) A B) hR hC

/-- **The efficiency hypothesis, from the four parts**: with the key law, the oracle simulation,
the setup, the assembly and the cost bound, the reduction realizes the simulated experiment for
every adversary within the budget, with an eventual cost factor `F κ ≤ 2^{28 κ}`. -/
theorem heffC_of {S : ℕ} {hS : 0 < S}
    {keyR : ∀ κ, KeyR S κ hS}
    (hK : KeyLaw S hS keyR) (hO : OracleGoal S hS keyR) (hSet : SetupGoal)
    (hA : AssembleGoal S hS keyR) (hC : CostGoal S) :
    ∃ F : ℕ → ℕ, (∀ᶠ κ in atTop, F κ ≤ 2 ^ (28 * κ)) ∧
      ∀ (ch : ℕ → Fin 3 × List Bool → ℕ) (κ : ℕ), 1 ≤ κ → ∀ A : Program 3,
        A.costWith (ch κ) ≤ 2 ^ κ →
        ∃ B : Program, RealizesK S κ hS (keyR κ) A B ∧ B.cost ≤ F κ * A.costWith (ch κ) :=
  efficient_of (hA hO hSet hK) hC

end AdvancedCryptography.ExpLUT.Red

end

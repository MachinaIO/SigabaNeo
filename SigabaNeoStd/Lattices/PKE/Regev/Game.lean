import SigabaNeoStd.Lattices.PKE.Regev.GameOracle

/-!
# The left-or-right game of the Regev submission

`lrGame impl κ b` is the left-or-right game of `PublicKeyEncryption` as the problem's requirement
`INDCPA` states it (`indcpa_iff`), for an implementation whose algorithms are the programs of a
circuit. For the Regev circuit (`IsRegev`), with the laws `KeyGenSpec` and `EncSpec` of its programs
and any implementation of the random oracle satisfying its properties, the adversary's output has
exactly the law of the simulation on a genuine LWE pair (`guessProb_eq`):

* `advance_lr`: key generation draws a seed, one answer of the random oracle, a secret and errors;
* `handler_*`: the challenger on each channel, on the states `Inv` reached (the lazy table of the
  random oracle is the point mass read from the shared history, `Rep`);
* `run_adv`: the run of the adversary is the simulation on the expanded public key (`represent`
  keeps the first answer at each point and whether the challenge was answered);
* `admissible`: the game has no `require`, so every adversary is admissible.
-/

namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit.Ops

open SigabaNeo.Primitives

open SigabaNeo.DSL Cslib Matrix
open Regev.Math (Zq Vec Mat Public Cipher Coins unif errors samples encrypt dim width rows noise
  matrixBits)

noncomputable section

/-- Implementations of the problem: one per index, with a channel per algorithm of the random
oracle. -/
abbrev RImpl := ℕ → Impl Regev.Math.problem.sig Regev.Math.oracle.ops

/-- The algorithms of `impl` are the programs of the Regev circuit. -/
def IsRegev (impl : RImpl) : Prop :=
  ∀ κ a, (impl κ).program a = ⟨regev, (Regev.Math.problem.sig a).name, κ⟩

/-- The oracle `PublicKey` of the game. -/
def pkBody (pk : Bits) : Bits → Body := Body.args fun (_ : Bits) => Answerable.answer pk

/-- The oracle `Challenge` of the game. -/
def chBody (impl : RImpl) (κ : ℕ) (b : Bool) (pk : Bits) : Bits → Body :=
  Body.args fun (xy : Bool × Bool) => Body.log 1 fun own =>
    if own.isEmpty = true then
      Answerable.answer (Call.ofImpl (impl κ) PublicKeyEncryption.Alg.Enc (bits (unary κ))
        [bits pk, bits (if b = true then xy.2 else xy.1)] : Call Bits)
    else Body.invalid

/-- The left-or-right game of the requirement `INDCPA`. -/
def lrGame (impl : RImpl) (κ : ℕ) (b : Bool) : Prog Unit :=
  Drawable.prog (Call.ofImpl (impl κ) PublicKeyEncryption.Alg.KeyGen (bits (unary κ)) [] :
      Call (Bits × Bits)) fun kp =>
    Prog.oracle false (pkBody kp.1) (Prog.oracle false (chBody impl κ b kp.1) (Prog.done ()))

/-- The requirement `INDCPA` of the problem is the hardness of `lrGame`. -/
theorem indcpa_iff (impl : RImpl) (I : ℕ → OracleImpl Regev.Math.oracle.ops) :
    Regev.Math.problem.prop PublicKeyEncryption.Req.INDCPA Regev.Math.oracle impl I ↔
      DecisionHard 5 (fun κ => Ext.advCost Regev.Math.oracle κ) (lrGame impl) input
        (roExt I) growth(2 ^ κ) := Iff.rfl

theorem call_ofImpl_eq {β : Type} (impl : RImpl) (κ : ℕ) (a : PublicKeyEncryption.Alg)
    (pw : Bits) (xs : List Bits) :
    (Call.ofImpl (impl κ) a pw xs : Call β) = .ext fun E log =>
      (E.runProgram false ((impl κ).program a) (encodeTuple (pw :: xs)) log).map fun r =>
        (decodeTuple (Regev.Math.problem.sig a).outputs.length r.1, r.2) := rfl

/-! ### Key generation -/

/-- The context after key generation: the two game oracles and the one query of key generation. -/
def ctx₀ (impl : RImpl) (I : ℕ → OracleImpl Regev.Math.oracle.ops) (κ : ℕ) (b : Bool) (pk : Bits)
    (ρ a : Bits) : Ctx :=
  { oracles := [⟨false, pkBody pk, true, []⟩, ⟨false, chBody impl κ b pk, true, []⟩],
    ext := roExt I κ, extLog := [(0, ρ, a)] }

theorem decode_pair (pk sk : Bits) :
    ((fromBits (bits (decodeTuple (Regev.Math.problem.sig PublicKeyEncryption.Alg.KeyGen).outputs.length
      (encodeTuple [pk, sk]))) : Option (List Bits)).bind
      Outs.decodeOuts : Option (Bits × Bits)) = some (pk, sk) := by
  show ((fromBits (bits (decodeTuple [pk, sk].length (encodeTuple [pk, sk]))) :
    Option (List Bits)).bind Outs.decodeOuts : Option (Bits × Bits)) = _
  rw [decodeTuple_encodeTuple, HasBits.fromBits_bits]
  simp [Outs.decodeOuts]

theorem runMachine_keygen {impl : RImpl} (himpl : IsRegev impl) (hk : KeyGenSpec)
    {I : ℕ → OracleImpl Regev.Math.oracle.ops} {K : ℕ → OracleImpl 0}
    (hI : I = fun κ => (model κ).toImpl.append (K κ)) (κ : ℕ) :
    (roExt I κ).runProgram false ((impl κ).program PublicKeyEncryption.Alg.KeyGen)
      (encodeTuple [bits (unary κ)]) [] =
      (seedLaw κ).bind fun ρ => (unif (BitVec (matrixBits κ))).bind fun y =>
        (unif (Vec (dim κ) (width κ))).bind fun s =>
          (errors (rows κ) (width κ) (noise κ)).map fun e =>
            (encodeTuple [pkWord ρ (matOf (rows κ) (dim κ) (width κ) (bits y) *ᵥ s + e),
              skWord s], [(0, ρ, bits y)]) := by
  refine (congrArg (fun P : Program 2 => P.runWith (fun q => (roExt I κ).query false q.1.val q.2)
    (encodeTuple [bits (unary κ)]) []) (himpl κ PublicKeyEncryption.Alg.KeyGen)).trans ?_
  refine (hk κ (fun q => (roExt I κ).query false q.1.val q.2) []).trans ?_
  congr 1
  funext ρ
  show ((roExt I κ).query false 0 ρ []).bind _ = _
  rw [query_hash hI _ rfl rfl rfl _ (rep_nil κ), step_hash,
    show PartialMap.get (∅ : ROTable κ) ρ = none from rfl]
  simp only [PMF.map_comp, PMF.bind_map]
  rfl

theorem advance_lr {impl : RImpl} (himpl : IsRegev impl) (hk : KeyGenSpec)
    {I : ℕ → OracleImpl Regev.Math.oracle.ops} {K : ℕ → OracleImpl 0}
    (hI : I = fun κ => (model κ).toImpl.append (K κ)) (κ : ℕ) (b : Bool) :
    Prog.advance (lrGame impl κ b) { ext := roExt I κ } =
      (seedLaw κ).bind fun ρ => (unif (BitVec (matrixBits κ))).bind fun y =>
        (unif (Vec (dim κ) (width κ))).bind fun s =>
          (errors (rows κ) (width κ) (noise κ)).map fun e =>
            ([], .done (), ctx₀ impl I κ b
              (pkWord ρ (matOf (rows κ) (dim κ) (width κ) (bits y) *ᵥ s + e)) ρ (bits y)) := by
  unfold lrGame
  rw [call_ofImpl_eq]
  simp only [Drawable.prog, Prog.advance, Ctx.step, Call.step]
  rw [runMachine_keygen himpl hk hI]
  simp only [PMF.map_bind, PMF.bind_bind, PMF.bind_map, PMF.map_comp, Function.comp_def,
    decode_pair, Prog.advance]
  rfl

theorem bind_pure_eq_map {α β : Type} (μ : PMF α) (f : α → β) :
    (μ.bind fun a => PMF.pure (f a)) = μ.map f := rfl

/-! ### Encryption inside the challenge -/

theorem decode_one (w : Bits) :
    ((fromBits (bits (decodeTuple (Regev.Math.problem.sig PublicKeyEncryption.Alg.Enc).outputs.length
      (encodeTuple [w]))) : Option (List Bits)).bind Outs.decodeOuts : Option Bits) = some w := by
  show ((fromBits (bits (decodeTuple [w].length (encodeTuple [w]))) :
    Option (List Bits)).bind Outs.decodeOuts : Option Bits) = _
  rw [decodeTuple_encodeTuple, HasBits.fromBits_bits]
  simp [Outs.decodeOuts]

theorem runMachine_enc {impl : RImpl} (himpl : IsRegev impl) (he : EncSpec)
    {I : ℕ → OracleImpl Regev.Math.oracle.ops} {K : ℕ → OracleImpl 0}
    (hI : I = fun κ => (model κ).toImpl.append (K κ)) {κ : ℕ} {L : List ExtEntry}
    {T : ROTable κ} (hT : Rep κ L T) {ρ : Bits} (hρ : ρ.length = κ) {y : BitVec (matrixBits κ)}
    (hy : T.get ρ = some y) (v : Vec (rows κ) (width κ)) (μ : Bool) :
    (roExt I κ).runProgram false ((impl κ).program PublicKeyEncryption.Alg.Enc)
      (encodeTuple [bits (unary κ), bits (pkWord ρ v), bits μ]) L =
      (unif (Coins (rows κ))).map fun c =>
        (encodeTuple [ctWord (encrypt (matOf (rows κ) (dim κ) (width κ) (bits y), v) μ c)],
          L ++ [(0, ρ, bits y)]) := by
  refine (congrArg (fun P : Program 2 => P.runWith (fun q => (roExt I κ).query false q.1.val q.2)
    (encodeTuple [bits (unary κ), bits (pkWord ρ v), bits μ]) L)
    (himpl κ PublicKeyEncryption.Alg.Enc)).trans ?_
  refine (he κ (fun q => (roExt I κ).query false q.1.val q.2) L ρ v μ hρ).trans ?_
  show ((roExt I κ).query false 0 ρ L).bind _ = _
  rw [query_hash hI _ rfl rfl rfl _ hT, step_hash, hy]
  simp only [PMF.bind_map, PMF.pure_bind]
  rfl

/-! ### The book of the random oracle -/

/-- The first answer at each point queried, oldest first: the table of the simulation. -/
def book (L : List ExtEntry) : List (Bits × Bits) :=
  L.foldl (fun t e => match t.lookup e.2.1 with
    | some _ => t
    | none => t ++ [(e.2.1, e.2.2)]) []

theorem book_append (L : List ExtEntry) (e : ExtEntry) :
    book (L ++ [e]) = match (book L).lookup e.2.1 with
      | some _ => book L
      | none => book L ++ [(e.2.1, e.2.2)] := by
  simp [book, List.foldl_append]

theorem lookup_append (t u : List (Bits × Bits)) (x : Bits) :
    (t ++ u).lookup x = (t.lookup x).or (u.lookup x) := by
  induction t with
  | nil => rfl
  | cons e t ih =>
    by_cases h : x = e.1
    · simp [List.lookup, h]
    · have hne : (x == e.1) = false := by simpa using h
      simp [List.lookup, hne, ih]

theorem book_hit {L : List ExtEntry} {x w : Bits} (h : (book L).lookup x = some w) (a : Bits) :
    book (L ++ [(0, x, a)]) = book L := by
  rw [book_append]
  simp only [h]

theorem book_miss {L : List ExtEntry} {x : Bits} (h : (book L).lookup x = none) (a : Bits) :
    book (L ++ [(0, x, a)]) = book L ++ [(x, a)] := by
  rw [book_append]
  simp only [h]

/-! ### The states reached by the adversary -/

variable (impl : RImpl) (I : ℕ → OracleImpl Regev.Math.oracle.ops) (κ : ℕ) (b : Bool) (ρ : Bits)
  (p : Public (rows κ) (dim κ) (width κ))

/-- The states of the challenger after key generation, for the public key `p` with seed `ρ`. -/
structure Inv (gs : GameState Unit) : Prop where
  cont : gs.cont = .done ()
  faulted : gs.ctx.faulted = false
  violated : gs.ctx.violated = false
  ext : gs.ctx.ext = roExt I κ
  oracles : ∃ K C, gs.ctx.oracles =
    [⟨false, pkBody (pkWord ρ p.2), true, K⟩, ⟨false, chBody impl κ b (pkWord ρ p.2), true, C⟩]
  table : ∃ T : ROTable κ, Rep κ gs.ctx.extLog T ∧
    ∀ x, (T.get x).map bits = (book gs.ctx.extLog).lookup x
  seed : (book gs.ctx.extLog).lookup ρ = some (matWord p.1)

/-- What the simulation keeps of a state of the challenger. -/
def represent (gs : GameState Unit) : SimState :=
  { table := book gs.ctx.extLog, used := !(gs.ctx.logOf 1).isEmpty }

variable {impl I κ b ρ p}

theorem Inv.advOps {gs : GameState Unit} (h : Inv impl I κ b ρ p gs) : gs.ctx.ext.advOps = 2 := by
  rw [h.ext]; rfl

/-- Messages: the game has no `receive` left. -/
theorem handler_msg {gs : GameState Unit} (h : Inv impl I κ b ρ p gs) (x : Bits) :
    handler ((0 : Fin 5), x) gs = PMF.pure ([], gs) := by
  simp only [handler, Fin.val_zero, ite_true, h.cont]

/-- `Hash`, through the random oracle. -/
theorem handler_hash {K : ℕ → OracleImpl 0} (hI : I = fun κ => (model κ).toImpl.append (K κ))
    {gs : GameState Unit} (h : Inv impl I κ b ρ p gs) {T : ROTable κ} (hT : Rep κ gs.ctx.extLog T)
    (x : Bits) :
    handler ((1 : Fin 5), x) gs = ((model κ).step 0 x T).map fun r =>
      (r.1, { gs with ctx := { gs.ctx with extLog := gs.ctx.extLog ++ [(0, x, r.1)] } }) := by
  have hq := query_hash hI { gs.ctx.ext with isPublic := gs.ctx.ext.advDirect }
    (by rw [h.ext]; rfl) (by rw [h.ext]; rfl) (by rw [h.ext]) false hT x
  simp only [handler]
  rw [ite_eq_right (by decide),
    ite_eq_left (show (1 : Fin 5).val ≤ gs.ctx.ext.advOps by rw [h.advOps]; decide)]
  simp only [answerExt]
  rw [show ((1 : Fin 5).val - 1) = 0 from rfl, hq, PMF.map_comp]
  rfl

/-- The private `Program` is closed to the adversary. -/
theorem handler_program {gs : GameState Unit} (h : Inv impl I κ b ρ p gs) (x : Bits) :
    handler ((2 : Fin 5), x) gs = PMF.pure ([], gs) := by
  simp only [handler]
  rw [ite_eq_right (by decide),
    ite_eq_left (show (2 : Fin 5).val ≤ gs.ctx.ext.advOps by rw [h.advOps]; decide)]
  simp only [answerExt]
  have hc : ¬ ((2 : Fin 5).val - 1 < gs.ctx.ext.ops ∧
      (false = true ∨ gs.ctx.ext.advDirect ((2 : Fin 5).val - 1) = true)) := by
    have hd : (roExt I κ).advDirect 1 = false := rfl
    rw [h.ext]
    rintro ⟨-, h' | h'⟩
    · cases h'
    · rw [show (2 : Fin 5).val - 1 = 1 from rfl, hd] at h'
      cases h'
  simp only [Ext.query, hc, ite_false, PMF.pure_map]

/-- `PublicKey`. -/
theorem handler_pk {gs : GameState Unit} (h : Inv impl I κ b ρ p gs) (x : Bits) :
    handler ((3 : Fin 5), x) gs =
      PMF.pure (pkWord ρ p.2, { gs with ctx := gs.ctx.record 0 (x, pkWord ρ p.2) }) := by
  obtain ⟨K, C, hO⟩ := h.oracles
  simp only [handler]
  rw [ite_eq_right (by decide),
    ite_eq_right (show ¬ (3 : Fin 5).val ≤ gs.ctx.ext.advOps by rw [h.advOps]; decide), h.advOps]
  simp only [answerOracle, hO, show (3 : Fin 5).val - 1 - 2 = 0 from rfl]
  simp [pkBody, Body.args, Prog.fromBits_word, Answerable.answer, Body.reply, Body.eval]

/-- The seed's answer in the table. -/
theorem Inv.seed_entry {gs : GameState Unit} (h : Inv impl I κ b ρ p gs) :
    ∃ T : ROTable κ, ∃ y, Rep κ gs.ctx.extLog T ∧ (∀ x, (T.get x).map bits = (book gs.ctx.extLog).lookup x) ∧
      T.get ρ = some y ∧ bits y = matWord p.1 := by
  obtain ⟨T, hT, hl⟩ := h.table
  have hs := (hl ρ).trans h.seed
  cases hy : T.get ρ with
  | none => rw [hy] at hs; cases hs
  | some y =>
    rw [hy] at hs
    exact ⟨T, y, hT, hl, hy, Option.some.inj hs⟩

/-- `Challenge`, on a query that is not answered. -/
theorem handler_ch_none {gs : GameState Unit} (h : Inv impl I κ b ρ p gs) (x : Bits)
    (hx : (fromBits x : Option (Bool × Bool)) = none ∨ (gs.ctx.logOf 1).isEmpty = false) :
    handler ((4 : Fin 5), x) gs = PMF.pure ([], gs) := by
  obtain ⟨K, C, hO⟩ := h.oracles
  simp only [handler]
  rw [ite_eq_right (by decide),
    ite_eq_right (show ¬ (4 : Fin 5).val ≤ gs.ctx.ext.advOps by rw [h.advOps]; decide), h.advOps]
  simp only [answerOracle, hO, show (4 : Fin 5).val - 1 - 2 = 1 from rfl]
  have hC : gs.ctx.logOf 1 = C := by simp [Ctx.logOf, hO]
  rcases hx with hx | hx
  · simp [chBody, Body.args, hx, Body.eval]
  · rw [hC] at hx
    cases hf : (fromBits x : Option (Bool × Bool)) with
    | none => simp [chBody, Body.args, hf, Body.eval]
    | some v =>
      have hne : C ≠ [] := by rintro rfl; cases hx
      simp [chBody, Body.args, hf, Body.eval, hC, hne]

/-- The state after an answered challenge `x` with ciphertext `w`: encryption queried the random
oracle on the seed `ρ`, answered `a`. -/
def chState (gs : GameState Unit) (ρ a x w : Bits) : GameState Unit :=
  { gs with ctx := Ctx.record { gs.ctx with extLog := gs.ctx.extLog ++ [(0, ρ, a)] } 1 (x, w) }

/-- `Challenge`, answered: one encryption under the public key. -/
theorem handler_ch_some (himpl : IsRegev impl) (he : EncSpec) {K : ℕ → OracleImpl 0}
    (hI : I = fun κ => (model κ).toImpl.append (K κ)) (hρ : ρ.length = κ)
    {gs : GameState Unit} (h : Inv impl I κ b ρ p gs) (x : Bits) {v : Bool × Bool}
    (hx : (fromBits x : Option (Bool × Bool)) = some v) (hu : (gs.ctx.logOf 1).isEmpty = true) :
    handler ((4 : Fin 5), x) gs = (unif (Coins (rows κ))).map fun c =>
      (ctWord (encrypt p (if b then v.2 else v.1) c),
        chState gs ρ (matWord p.1) x (ctWord (encrypt p (if b then v.2 else v.1) c))) := by
  obtain ⟨K', C, hO⟩ := h.oracles
  obtain ⟨T, y, hT, -, hy, hyw⟩ := h.seed_entry
  simp only [handler]
  rw [ite_eq_right (by decide),
    ite_eq_right (show ¬ (4 : Fin 5).val ≤ gs.ctx.ext.advOps by rw [h.advOps]; decide), h.advOps]
  have hC : gs.ctx.logOf 1 = C := by simp [Ctx.logOf, hO]
  rw [hC] at hu
  simp only [answerOracle, hO, show (4 : Fin 5).val - 1 - 2 = 1 from rfl, List.getElem?_cons_succ,
    List.getElem?_cons_zero, Bool.not_true, Bool.false_eq_true, ite_false, chBody, Body.args, hx,
    Body.eval, Ctx.logOf, Option.map_some, Option.getD_some, hu, ite_true, call_ofImpl_eq,
    Answerable.answer, Drawable.body, Ctx.step, Call.step, h.ext]
  rw [runMachine_enc himpl he hI hT hρ hy p.2, hyw, matOf_matWord]
  simp only [PMF.map_comp, PMF.bind_map, Function.comp_def, decode_one, Body.reply, Body.eval,
    chState, hO, h.ext, HasBits.bits_bits, bind_pure_eq_map]
  rfl

/-! ### The invariant is kept -/

/-- A recorded query of `Hash` keeps the invariant. -/
theorem Inv.append {gs : GameState Unit} (h : Inv impl I κ b ρ p gs) {T : ROTable κ}
    (hT : Rep κ gs.ctx.extLog T) (hl : ∀ x, (T.get x).map bits = (book gs.ctx.extLog).lookup x)
    (z : Bits) {a : Bits} {T' : ROTable κ} (ha : (a, T') ∈ ((model κ).step 0 z T).support) :
    Inv impl I κ b ρ p { gs with ctx := { gs.ctx with extLog := gs.ctx.extLog ++ [(0, z, a)] } } := by
  have hR := rep_append hT z ha
  rw [step_hash] at ha
  cases hz : T.get z with
  | some y =>
    rw [hz] at ha
    simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at ha
    obtain ⟨rfl, hTT⟩ := ha
    rw [hTT] at hR
    have hb := book_hit ((hl z).symm.trans (by rw [hz]; rfl)) (bits y)
    exact ⟨h.cont, h.faulted, h.violated, h.ext, h.oracles, ⟨T, hR, by simpa [hb] using hl⟩,
      by simpa [hb] using h.seed⟩
  | none =>
    rw [hz] at ha
    obtain ⟨y, -, e⟩ := (PMF.mem_support_map_iff _ _ _).mp ha
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    have hn : (book gs.ctx.extLog).lookup z = none := by rw [← hl z, hz]; rfl
    have hb := book_miss hn (bits y)
    refine ⟨h.cont, h.faulted, h.violated, h.ext, h.oracles, ⟨T.set z y, hR, ?_⟩, ?_⟩
    · intro x
      simp only [hb, lookup_append]
      by_cases hx : x = z
      · subst hx
        simp [PartialMap.get, PartialMap.set, hn, List.lookup]
      · have hne : (x == z) = false := by simpa using hx
        rw [PartialMap.get_set_ne _ _ hx, hl x]
        simp [List.lookup, hne]
    · simp only [hb, lookup_append, h.seed, Option.some_or]

theorem logOf_record_ne (c : Ctx) {i j : ℕ} (hij : i ≠ j) (qa : Bits × Bits) :
    (c.record i qa).logOf j = c.logOf j := by
  simp [Ctx.record, Ctx.logOf, hij]

theorem Inv.record0 {gs : GameState Unit} (h : Inv impl I κ b ρ p gs) (qa : Bits × Bits) :
    Inv impl I κ b ρ p { gs with ctx := gs.ctx.record 0 qa } := by
  obtain ⟨K, C, hO⟩ := h.oracles
  exact ⟨h.cont, h.faulted, h.violated, h.ext, ⟨K ++ [qa], C, by simp [Ctx.record, hO]⟩, h.table,
    h.seed⟩

theorem Inv.record1 {gs : GameState Unit} (h : Inv impl I κ b ρ p gs) (qa : Bits × Bits) :
    Inv impl I κ b ρ p { gs with ctx := gs.ctx.record 1 qa } := by
  obtain ⟨K, C, hO⟩ := h.oracles
  exact ⟨h.cont, h.faulted, h.violated, h.ext, ⟨K, C ++ [qa], by simp [Ctx.record, hO]⟩, h.table,
    h.seed⟩

theorem Inv.chState {gs : GameState Unit} (h : Inv impl I κ b ρ p gs) (x w : Bits) :
    Inv impl I κ b ρ p (chState gs ρ (matWord p.1) x w) := by
  obtain ⟨T, y, hT, hl, hy, hyw⟩ := h.seed_entry
  have hm : (matWord p.1, T) ∈ ((model κ).step 0 ρ T).support := by
    rw [step_hash, hy, ← hyw]; simp
  exact (h.append hT hl ρ hm).record1 (x, w)

theorem fin5_cases (i : Fin 5) : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 := by
  fin_cases i <;> simp

theorem preserve (himpl : IsRegev impl) (he : EncSpec) {K : ℕ → OracleImpl 0}
    (hI : I = fun κ => (model κ).toImpl.append (K κ)) (hρ : ρ.length = κ)
    (q : Fin 5 × Bits) (gs : GameState Unit) (h : Inv impl I κ b ρ p gs) (a : Bits)
    (gs' : GameState Unit) (hs : (a, gs') ∈ (handler q gs).support) : Inv impl I κ b ρ p gs' := by
  obtain ⟨i, x⟩ := q
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
  · rw [handler_msg h] at hs
    cases (PMF.mem_support_pure_iff _ _).mp hs
    exact h
  · obtain ⟨T, hT, hl⟩ := h.table
    rw [handler_hash hI h hT] at hs
    obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
    cases e
    exact h.append hT hl x hr
  · rw [handler_program h] at hs
    cases (PMF.mem_support_pure_iff _ _).mp hs
    exact h
  · rw [handler_pk h] at hs
    cases (PMF.mem_support_pure_iff _ _).mp hs
    exact h.record0 _
  · cases hx : (fromBits x : Option (Bool × Bool)) with
    | none =>
      rw [handler_ch_none h x (.inl hx)] at hs
      cases (PMF.mem_support_pure_iff _ _).mp hs
      exact h
    | some v =>
      cases hu : (gs.ctx.logOf 1).isEmpty with
      | false =>
        rw [handler_ch_none h x (.inr hu)] at hs
        cases (PMF.mem_support_pure_iff _ _).mp hs
        exact h
      | true =>
        rw [handler_ch_some himpl he hI hρ h x hx hu] at hs
        obtain ⟨c, -, e⟩ := (PMF.mem_support_map_iff _ _ _).mp hs
        cases e
        exact h.chState x _

theorem step (himpl : IsRegev impl) (he : EncSpec) {K : ℕ → OracleImpl 0}
    (hI : I = fun κ => (model κ).toImpl.append (K κ)) (hρ : ρ.length = κ)
    (q : Fin 5 × Bits) (gs : GameState Unit) (h : Inv impl I κ b ρ p gs) :
    (handler q gs).map (fun r => (r.1, represent r.2)) =
      simHandler κ b p ρ q (represent gs) := by
  obtain ⟨i, x⟩ := q
  rcases fin5_cases i with rfl | rfl | rfl | rfl | rfl
  · rw [handler_msg h, PMF.pure_map]
    rfl
  · obtain ⟨T, hT, hl⟩ := h.table
    rw [handler_hash hI h hT, PMF.map_comp, step_hash]
    show _ = match (book gs.ctx.extLog).lookup x with
      | some y => PMF.pure (y, represent gs)
      | none => (roAnswer κ).map fun y =>
          (y, { represent gs with table := (represent gs).table ++ [(x, y)] })
    rw [← hl x]
    cases hz : T.get x with
    | some y =>
      have hb := book_hit ((hl x).symm.trans (by rw [hz]; rfl)) (bits y)
      simp only [PMF.pure_map, Option.map_some, Function.comp_def]
      simp only [represent, hb]
      rfl
    | none =>
      have hn : (book gs.ctx.extLog).lookup x = none := by rw [← hl x, hz]; rfl
      simp only [PMF.map_comp, Option.map_none, roAnswer, Function.comp_def]
      simp only [represent, book_miss hn]
      rfl
  · rw [handler_program h, PMF.pure_map]
    rfl
  · rw [handler_pk h, PMF.pure_map]
    simp only [represent, logOf_record_ne _ (show (0 : ℕ) ≠ 1 by decide)]
    rfl
  · show _ = match decodeLR x, (represent gs).used with
      | some (u, v), false => (unif (Coins (rows κ))).map fun c =>
          (ctWord (encrypt p (if b then v else u) c), { represent gs with used := true })
      | _, _ => PMF.pure ([], represent gs)
    rw [decodeLR_eq]
    cases hx : (fromBits x : Option (Bool × Bool)) with
    | none =>
      rw [handler_ch_none h x (.inl hx), PMF.pure_map]
    | some v =>
      cases hu : (gs.ctx.logOf 1).isEmpty with
      | false =>
        rw [handler_ch_none h x (.inr hu), PMF.pure_map]
        simp [represent, hu]
      | true =>
        rw [handler_ch_some himpl he hI hρ h x hx hu, PMF.map_comp]
        have hb := book_hit h.seed (matWord p.1)
        simp only [represent, hu, Bool.not_true, Function.comp_def, chState]
        obtain ⟨K', C, hO⟩ := h.oracles
        congr 1
        funext c
        simp [Ctx.record, Ctx.logOf, hb, hO]

/-! ### The run of the adversary -/

/-- The state after key generation satisfies the invariant. -/
theorem inv_start (y : BitVec (matrixBits κ)) (v : Vec (rows κ) (width κ)) :
    Inv impl I κ b ρ (matOf (rows κ) (dim κ) (width κ) (bits y), v)
      ⟨.done (), ctx₀ impl I κ b (pkWord ρ v) ρ (bits y)⟩ := by
  have hm : (bits y, (∅ : ROTable κ).set ρ y) ∈ ((model κ).step 0 ρ ∅).support := by
    rw [step_hash, show PartialMap.get (∅ : ROTable κ) ρ = none from rfl]
    exact (PMF.mem_support_map_iff _ _ _).mpr ⟨y, by simp [unif], rfl⟩
  have hb : book [(0, ρ, bits y)] = [(ρ, bits y)] := rfl
  refine ⟨rfl, rfl, rfl, rfl, ⟨[], [], rfl⟩, ⟨(∅ : ROTable κ).set ρ y, ?_, ?_⟩, ?_⟩
  · exact rep_append (L := []) (rep_nil κ) ρ hm
  · intro x
    change _ = (book [(0, ρ, bits y)]).lookup x
    rw [hb]
    by_cases hx : x = ρ
    · subst hx; simp [PartialMap.get, PartialMap.set, List.lookup]
    · have hne : (x == ρ) = false := by simpa using hx
      rw [PartialMap.get_set_ne _ _ hx]
      simp [List.lookup, hne]
  · change (book [(0, ρ, bits y)]).lookup ρ = _
    rw [hb, matWord_matOf]
    simp [List.lookup]

/-- The adversary's guess against the game is its output against the simulation. -/
theorem run_adv (himpl : IsRegev impl) (he : EncSpec) {K : ℕ → OracleImpl 0}
    (hI : I = fun κ => (model κ).toImpl.append (K κ)) (hρ : ρ.length = κ) (A : Program 5)
    (gs : GameState Unit) (h : Inv impl I κ b ρ p gs) :
    ((ProbOracleComp.runWith handler (A.runOracle (input κ)) gs).bind finish).map
      (Result.guess b) =
      (A.runWith (simHandler κ b p ρ) (input κ) (represent gs)).map fun o => accepts o.1 := by
  have hinv := ProbOracleComp.runWith_invariant handler (Inv impl I κ b ρ p)
    (preserve himpl he hI hρ) (A.runOracle (input κ)) gs h
  have hmap := ProbOracleComp.runWith_map_state_of_invariant handler (simHandler κ b p ρ)
    represent (Inv impl I κ b ρ p) (preserve himpl he hI hρ) (step himpl he hI hρ)
    (A.runOracle (input κ)) gs h
  unfold Program.runWith
  rw [← hmap, PMF.map_comp, PMF.map_bind]
  rw [show ((fun o : Bits × SimState => accepts o.1) ∘ fun r : Bits × GameState Unit =>
    (r.1, represent r.2)) = fun r => accepts r.1 from rfl, PMF.map]
  apply PMF.bind_congr_support
  intro o ho
  have ho' := hinv o.1 o.2 ho
  unfold finish
  rw [ho'.cont]
  simp only [PMF.pure_map, Result.guess, ho'.faulted, Bool.false_eq_true, ite_false,
    Function.comp_apply]
  rfl

/-! ### The game is the simulation on a genuine pair -/

theorem prob_eq_map {α : Type} (μ : PMF α) (f : α → Bool) :
    prob μ f = ((μ.map f) true).toReal := by
  unfold prob
  rw [← PMF.toOuterMeasure_apply_singleton, PMF.toOuterMeasure_map_apply]
  rfl

theorem seedLaw_length {κ : ℕ} {ρ : Bits} (h : ρ ∈ (seedLaw κ).support) : ρ.length = κ := by
  obtain ⟨r, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp h
  simp

/-- The guess of the adversary against the simulation with seed `ρ`, matrix `M`, secret `s` and
errors `e`. -/
def simGuess (κ : ℕ) (A : Program 5) (b : Bool) (ρ : Bits) (M : Mat (rows κ) (dim κ) (width κ))
    (s : Vec (dim κ) (width κ)) (e : Vec (rows κ) (width κ)) : PMF Bool :=
  (A.runWith (simHandler κ b (M, M *ᵥ s + e) ρ) (input κ) { table := [(ρ, matWord M)] }).map
    fun o => accepts o.1

theorem game_law (himpl : IsRegev impl) (hk : KeyGenSpec) (he : EncSpec)
    (hI : Regev.Math.oracle.Holds I) (κ : ℕ) (A : Program 5) (b : Bool) :
    ((lrGame impl κ b).run (input κ) A (roExt I κ)).map (Result.guess b) =
      (seedLaw κ).bind fun ρ => (unif (Mat (rows κ) (dim κ) (width κ))).bind fun M =>
        (unif (Vec (dim κ) (width κ))).bind fun s =>
          (errors (rows κ) (width κ) (noise κ)).bind fun e => simGuess κ A b ρ M s e := by
  obtain ⟨K, hK⟩ := holds_eq hI
  rw [Prog.run_eq_runStrategy]
  unfold Prog.runStrategy
  rw [advance_lr himpl hk hK, ← uniform_matOf κ]
  simp only [PMF.bind_bind, PMF.map_bind, PMF.bind_map, Function.comp_def]
  apply PMF.bind_congr_support
  intro ρ hρ
  congr 1; funext y; congr 1; funext s; congr 1; funext e
  have h := run_adv himpl he hK (seedLaw_length hρ) A _
    (inv_start (b := b) (I := I) y (matOf (rows κ) (dim κ) (width κ) (bits y) *ᵥ s + e))
  rw [← PMF.map_bind]
  refine h.trans ?_
  unfold simGuess represent
  rw [matWord_matOf]
  rfl

theorem sim_law (κ : ℕ) (A : Program 5) (b : Bool) :
    ((samples (rows κ) (dim κ) (width κ) (noise κ)).bind (simulate κ A b)).map accepts =
      (seedLaw κ).bind fun ρ => (unif (Mat (rows κ) (dim κ) (width κ))).bind fun M =>
        (unif (Vec (dim κ) (width κ))).bind fun s =>
          (errors (rows κ) (width κ) (noise κ)).bind fun e => simGuess κ A b ρ M s e := by
  simp only [samples, simulate, simGuess, PMF.bind_bind, PMF.map_bind, PMF.bind_map, PMF.map_comp,
    Function.comp_def]
  simp_rw [PMF.bind_comm (errors (rows κ) (width κ) (noise κ)) (seedLaw κ)]
  simp_rw [PMF.bind_comm (unif (Vec (dim κ) (width κ))) (seedLaw κ)]
  rw [PMF.bind_comm (unif (Mat (rows κ) (dim κ) (width κ))) (seedLaw κ)]

/-- **The game is the simulation on a genuine LWE pair.** -/
theorem guessProb_eq (himpl : IsRegev impl) (hk : KeyGenSpec) (he : EncSpec)
    (hI : Regev.Math.oracle.Holds I) (κ : ℕ) (A : Program 5) (b : Bool) :
    Prog.guessProb (lrGame impl κ) (input κ) A b (roExt I κ) =
      prob ((samples (rows κ) (dim κ) (width κ) (noise κ)).bind (simulate κ A b)) accepts := by
  unfold Prog.guessProb
  rw [prob_eq_map, prob_eq_map, game_law himpl hk he hI, sim_law]

/-- The game has no `require`: every adversary is admissible. -/
theorem admissible (himpl : IsRegev impl) (hk : KeyGenSpec) (he : EncSpec)
    (hI : Regev.Math.oracle.Holds I) (κ : ℕ) (A : Program 5) :
    DistAdmissible (lrGame impl κ) (input κ) A (roExt I κ) := by
  obtain ⟨K, hK⟩ := holds_eq hI
  have h (b : Bool) : (lrGame impl κ b).Admissible (input κ) A (roExt I κ) := by
    intro r hr
    rw [Prog.run_eq_runStrategy] at hr
    unfold Prog.runStrategy at hr
    rw [advance_lr himpl hk hK] at hr
    simp only [PMF.mem_support_bind_iff, PMF.support_map, Set.mem_image] at hr
    obtain ⟨_, ⟨ρ, hρ, y, -, s, -, e, -, rfl⟩, o, ho, hr⟩ := hr
    have hinv := ProbOracleComp.runWith_invariant handler _ (preserve himpl he hK
      (seedLaw_length hρ)) (A.runOracle _) _
      (inv_start (b := b) (I := I) y (matOf (rows κ) (dim κ) (width κ) (bits y) *ᵥ s + e))
      o.1 o.2 ho
    unfold finish at hr
    rw [hinv.cont] at hr
    cases (PMF.mem_support_pure_iff _ _).mp hr
    exact hinv.violated
  exact ⟨h true, h false⟩

end

end SigabaNeo.Lattices.PKE.Regev

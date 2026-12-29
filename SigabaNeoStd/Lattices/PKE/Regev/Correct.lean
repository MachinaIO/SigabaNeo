import SigabaNeoStd.Lattices.PKE.Regev.Run
import SigabaNeoStd.Lattices.PKE.Regev.Game

/-!
# Correctness of the Regev submission

`correct` proves the requirement `Correct` of the problem (`Pr[DecryptionError] ≤ 0`) for any
submission whose circuit is the Regev circuit and which uses the random oracle, in the form the proof
field of `sigaba submission` takes (`Proves u .Correct`).

Whatever the adversary does, the challenger stays in a safe state (`Safe`): waiting for the
message, or done with `false`, never faulted, with a history of the random oracle whose posterior
table is a point mass (`Rep`). On a message `μ`, key generation, encryption and decryption run on
that history (`keyGenSpec`, `encSpec`, `decSpec`); encryption reads the same answer of the random
oracle as key generation, so decryption returns `μ` (`Regev.Math.decrypt_encrypt`).
-/

namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit.Ops

open SigabaNeo.Primitives

open SigabaNeo SigabaNeo.DSL Cslib Matrix
open Regev.Math (Zq Vec Mat Public Cipher Coins unif errors encrypt decrypt dim width rows noise
  matrixBits)

noncomputable section

/-! ### The random oracle -/

theorem step_get {κ : ℕ} {x : Bits} {T : ROTable κ} {a : Bits} {T' : ROTable κ}
    (h : (a, T') ∈ ((model κ).step 0 x T).support) : ∃ y, T'.get x = some y ∧ a = bits y := by
  rw [step_hash] at h
  cases hT : T.get x with
  | some y =>
    rw [hT] at h
    simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact ⟨y, hT, rfl⟩
  | none =>
    rw [hT] at h
    obtain ⟨y, -, e⟩ := (PMF.mem_support_map_iff _ _ _).mp h
    simp only [Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    exact ⟨y, by simp, rfl⟩

theorem step_hit {κ : ℕ} {x : Bits} {T : ROTable κ} {y : BitVec (matrixBits κ)}
    (hy : T.get x = some y) : (bits y, T) ∈ ((model κ).step 0 x T).support := by
  rw [step_hash, hy]
  simp

/-! ### The algorithms on any history -/

variable {impl : RImpl} {I : ℕ → OracleImpl Regev.Math.oracle.ops} {K : ℕ → OracleImpl 0}

theorem runMachine_keygen_rep (himpl : IsRegev impl)
    (hI : I = fun κ => (model κ).toImpl.append (K κ)) {κ : ℕ} {L : List ExtEntry}
    {T : ROTable κ} (hT : Rep κ L T) :
    (roExt I κ).runProgram false ((impl κ).program PublicKeyEncryption.Alg.KeyGen)
      (encodeTuple [bits (unary κ)]) L =
      (seedLaw κ).bind fun ρ => ((model κ).step 0 ρ T).bind fun r =>
        (unif (Vec (dim κ) (width κ))).bind fun s =>
          (errors (rows κ) (width κ) (noise κ)).map fun e =>
            (encodeTuple [pkWord ρ (matOf (rows κ) (dim κ) (width κ) r.1 *ᵥ s + e),
              skWord s], L ++ [(0, ρ, r.1)]) := by
  refine (congrArg (fun P : Program 2 => P.runWith (fun q => (roExt I κ).query false q.1.val q.2)
    (encodeTuple [bits (unary κ)]) L) (himpl κ PublicKeyEncryption.Alg.KeyGen)).trans ?_
  refine (keyGenSpec κ (fun q => (roExt I κ).query false q.1.val q.2) L).trans ?_
  congr 1
  funext ρ
  show ((roExt I κ).query false 0 ρ L).bind _ = _
  rw [query_hash hI _ rfl rfl rfl _ hT]
  simp only [PMF.bind_map]
  rfl

theorem runMachine_dec (himpl : IsRegev impl) {κ : ℕ} (L : List ExtEntry)
    (s : Vec (dim κ) (width κ)) (c : Cipher (dim κ) (width κ)) :
    (roExt I κ).runProgram false ((impl κ).program PublicKeyEncryption.Alg.Dec)
      (encodeTuple [bits (unary κ), skWord s, ctWord c]) L =
      PMF.pure (encodeTuple [[decrypt s c]], L) := by
  refine (congrArg (fun P : Program 2 => P.runWith (fun q => (roExt I κ).query false q.1.val q.2)
    (encodeTuple [bits (unary κ), skWord s, ctWord c]) L)
    (himpl κ PublicKeyEncryption.Alg.Dec)).trans ?_
  exact decSpec κ (fun q => (roExt I κ).query false q.1.val q.2) L s c

theorem decode_bool (b : Bool) :
    ((fromBits (bits (decodeTuple (Regev.Math.problem.sig PublicKeyEncryption.Alg.Dec).outputs.length
      (encodeTuple [[b]]))) : Option (List Bits)).bind Outs.decodeOuts : Option Bool) = some b := by
  show ((fromBits (bits (decodeTuple [[b]].length (encodeTuple [[b]]))) :
    Option (List Bits)).bind Outs.decodeOuts : Option Bool) = _
  rw [decodeTuple_encodeTuple, HasBits.fromBits_bits]
  exact HasBits.fromBits_bits b

/-! ### The game after the message -/

/-- The correctness game after the message `μ`. -/
def corrK (impl : RImpl) (κ : ℕ) (μ : Bool) : Prog Bool :=
  Drawable.prog (Call.ofImpl (impl κ) PublicKeyEncryption.Alg.KeyGen (bits (unary κ)) [] :
      Call (Bits × Bits)) fun kp =>
    Drawable.prog (Call.ofImpl (impl κ) PublicKeyEncryption.Alg.Enc (bits (unary κ))
      [bits kp.1, bits μ] : Call Bits) fun ct =>
    Drawable.prog (Call.ofImpl (impl κ) PublicKeyEncryption.Alg.Dec (bits (unary κ))
      [bits kp.2, bits ct] : Call Bool) fun ν => Prog.ret (ν ≠ μ)

theorem corr_advance (himpl : IsRegev impl) (hI : I = fun κ => (model κ).toImpl.append (K κ))
    {κ : ℕ} (μ : Bool) {c : Ctx} (hE : c.ext = roExt I κ) {T : ROTable κ} (hT : Rep κ c.extLog T) :
    ∀ r ∈ (Prog.advance (corrK impl κ μ) c).support, r.2.1 = .done false ∧
      r.2.2 = { c with extLog := r.2.2.extLog } ∧ ∃ T' : ROTable κ, Rep κ r.2.2.extLog T' := by
  intro r hr
  simp only [corrK, call_ofImpl_eq, Drawable.prog, Prog.advance, Ctx.step, Call.step, hE,
    runMachine_keygen_rep himpl hI hT] at hr
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
  obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨ρ, hρ, ⟨a, T'⟩, hstep, s, -, e, he, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hr⟩ := hr
  obtain ⟨y, hy, rfl⟩ := step_get hstep
  have hT' := rep_append hT ρ hstep
  have hlen := seedLaw_length hρ
  simp only [decode_pair, Prog.advance, Ctx.step, Call.step] at hr
  rw [runMachine_enc himpl encSpec hI hT' hlen hy] at hr
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
  obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨co, -, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hr⟩ := hr
  simp only [decode_one, Prog.advance, Ctx.step, Call.step, runMachine_dec himpl, PMF.pure_map,
    PMF.pure_bind, decode_bool, HasBits.bits_bits] at hr
  rw [Regev.Math.decrypt_encrypt (Regev.Math.width_ge κ) (Regev.Math.noise_margin κ) _ s he μ co] at hr
  simp only [Prog.ret, ne_eq, not_true_eq_false, decide_false, Prog.advance, PMF.support_pure,
    Set.mem_singleton_iff] at hr
  subst hr
  exact ⟨rfl, by simp [hE], T', rep_append hT' ρ (step_hit hy)⟩

theorem corr_drain (himpl : IsRegev impl) (hI : I = fun κ => (model κ).toImpl.append (K κ))
    {κ : ℕ} (μ : Bool) (out : Bits) {c : Ctx} (hE : c.ext = roExt I κ) {T : ROTable κ} (hT : Rep κ c.extLog T) :
    ∀ r ∈ (Prog.drain (corrK impl κ μ) out c).support, r.1 = .done false ∧
      r.2 = { c with extLog := r.2.extLog } := by
  intro r hr
  simp only [corrK, call_ofImpl_eq, Drawable.prog, Prog.drain, Ctx.step, Call.step, hE,
    runMachine_keygen_rep himpl hI hT] at hr
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
  obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨ρ, hρ, ⟨a, T'⟩, hstep, s, -, e, he, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hr⟩ := hr
  obtain ⟨y, hy, rfl⟩ := step_get hstep
  have hT' := rep_append hT ρ hstep
  have hlen := seedLaw_length hρ
  simp only [decode_pair, Prog.drain, Ctx.step, Call.step] at hr
  rw [runMachine_enc himpl encSpec hI hT' hlen hy] at hr
  simp only [PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hr
  obtain ⟨_, ⟨_, ⟨_, ⟨_, ⟨co, -, rfl⟩, rfl⟩, rfl⟩, rfl⟩, hr⟩ := hr
  simp only [decode_one, Prog.drain, Ctx.step, Call.step, runMachine_dec himpl, PMF.pure_map,
    PMF.pure_bind, decode_bool, HasBits.bits_bits] at hr
  rw [Regev.Math.decrypt_encrypt (Regev.Math.width_ge κ) (Regev.Math.noise_margin κ) _ s he μ co] at hr
  simp only [Prog.ret, ne_eq, not_true_eq_false, decide_false, Prog.drain, PMF.support_pure,
    Set.mem_singleton_iff] at hr
  subst hr
  exact ⟨rfl, by simp [hE]⟩

/-! ### The adversary's run -/

/-- The states of the challenger the adversary can reach: waiting for the message or done with
`false`, never faulted, with a point-mass posterior table. -/
def Safe (impl : RImpl) (I : ℕ → OracleImpl Regev.Math.oracle.ops) (κ : ℕ) (gs : GameState Bool) :
    Prop :=
  gs.ctx = { ext := roExt I κ, extLog := gs.ctx.extLog } ∧
    (gs.cont = .receive (Prog.recvK (corrK impl κ)) ∨ gs.cont = .done false) ∧
    ∃ T : ROTable κ, Rep κ gs.ctx.extLog T

theorem corrK_call (impl : RImpl) (κ : ℕ) (μ : Bool) :
    ∃ f k, corrK impl κ μ = .call f k := ⟨_, _, rfl⟩

theorem safe_step (himpl : IsRegev impl) (hI : I = fun κ => (model κ).toImpl.append (K κ))
    {κ ops : ℕ} (q : Fin ops × Bits) (gs : GameState Bool) (h : Safe impl I κ gs) (a : Bits)
    (gs' : GameState Bool) (hm : (a, gs') ∈ (handler q gs).support) : Safe impl I κ gs' := by
  obtain ⟨cont, ctx⟩ := gs
  obtain ⟨hc, hcont, T, hT⟩ := h
  simp only at hc hcont hT
  generalize ctx.extLog = L at hc hT
  subst hc
  simp only [handler] at hm
  by_cases h0 : q.1.val = 0
  · rw [ite_eq_left_of_eq_true _ _ (eq_true h0)] at hm
    rcases hcont with rfl | rfl
    · simp only [Prog.recvK] at hm
      cases hμ : (fromBits q.2 : Option Bool) with
      | none =>
        simp only [hμ, PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hm
        rw [hm.2]
        exact ⟨rfl, Or.inl rfl, T, hT⟩
      | some μ =>
        obtain ⟨f, k, hfk⟩ := corrK_call impl κ μ
        simp only [hμ, hfk] at hm
        rw [← hfk] at hm
        obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
        obtain ⟨h1, h2, T', hT'⟩ := corr_advance himpl hI μ (c := { ext := roExt I κ, extLog := L })
          rfl hT r hr
        simp only [Prod.mk.injEq] at e
        rw [← e.2]
        exact ⟨by simpa using h2, Or.inr h1, T', hT'⟩
    · simp only [PMF.support_pure, Set.mem_singleton_iff, Prod.mk.injEq] at hm
      rw [hm.2]
      exact ⟨rfl, Or.inr rfl, T, hT⟩
  · rw [ite_eq_right_of_eq_false _ _ (eq_false h0)] at hm
    have hadv : (roExt I κ).advOps = 2 := rfl
    simp only [hadv] at hm
    by_cases h2 : q.1.val ≤ 2
    · rw [ite_eq_left_of_eq_true _ _ (eq_true h2)] at hm
      simp only [answerExt] at hm
      obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff _ _ _).mp hm
      simp only [Prod.mk.injEq] at e
      rw [← e.2]
      by_cases h1 : q.1.val = 1
      · rw [h1, show 1 - 1 = 0 from rfl,
          query_hash hI { roExt I κ with isPublic := (roExt I κ).advDirect } rfl rfl rfl false hT]
          at hr
        obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
        exact ⟨rfl, hcont, _, rep_append hT q.2 (a := r'.1) (T' := r'.2) hr'⟩
      · have h1' : q.1.val - 1 = 1 := by omega
        rw [h1'] at hr
        have hd : (roExt I κ).advDirect 1 = false := rfl
        simp only [Ext.query, hd] at hr
        simp at hr
        rw [hr]
        exact ⟨rfl, hcont, T, hT⟩
    · rw [ite_eq_right_of_eq_false _ _ (eq_false h2)] at hm
      simp only [answerOracle, List.getElem?_nil, PMF.support_pure, Set.mem_singleton_iff,
        Prod.mk.injEq] at hm
      rw [hm.2]
      exact ⟨rfl, hcont, T, hT⟩

/-- Decryption never errs in the correctness game, against any adversary. -/
theorem prLe_correct (himpl : IsRegev impl) (hI : I = fun κ => (model κ).toImpl.append (K κ))
    (ops κ : ℕ) : PrLe ops (Prog.recv (corrK impl κ)) (bits (unary κ)) (roExt I κ) 0 := by
  intro A _
  have hsupp : ∀ r ∈ ((Prog.recv (corrK impl κ)).run (bits (unary κ)) A (roExt I κ)).support,
      r.event = false := by
    intro r hr
    simp only [Prog.run, Prog.recv, Prog.advance, PMF.pure_bind] at hr
    obtain ⟨⟨out, gs⟩, ho, hr⟩ := (PMF.mem_support_bind_iff _ _ _).mp hr
    have hs : Safe impl I κ gs :=
      ProbOracleComp.runWith_invariant handler (Safe impl I κ)
        (fun q s hs a s' h => safe_step himpl hI q s hs a s' h) _ _
        ⟨rfl, Or.inl rfl, ∅, rep_nil κ⟩ out gs ho
    obtain ⟨hc, hcont, T, hT⟩ := hs
    have hf : gs.ctx.faulted = false := by rw [hc]
    rcases hcont with h | h
    · simp only [h, Prog.recvK] at hr
      cases hμ : (fromBits out : Option Bool) with
      | none =>
        simp only [hμ, Prog.drain, PMF.pure_map, PMF.support_pure, Set.mem_singleton_iff] at hr
        subst hr
        simp [Result.event, hf]
      | some μ =>
        simp only [hμ] at hr
        obtain ⟨e, he, rfl⟩ := (PMF.mem_support_map_iff _ _ _).mp hr
        obtain ⟨h1, h2⟩ := corr_drain himpl hI μ [] (by rw [hc]) hT e he
        have hf' : e.2.faulted = false := by rw [h2]; exact hf
        simp [Result.event, h1, hf']
    · simp only [h, PMF.support_pure, Set.mem_singleton_iff] at hr
      subst hr
      simp [Result.event, hf]
  have h0 : ((Prog.recv (corrK impl κ)).run (bits (unary κ)) A (roExt I κ)).toOuterMeasure
      {r | r.event = true} = 0 := by
    rw [PMF.toOuterMeasure_apply_eq_zero_iff]
    exact Set.disjoint_left.mpr fun r hr hev => by
      simp only [Set.mem_ofPred_eq, hsupp r hr] at hev
      cases hev
  simp only [Prog.eventProb, prob, h0, ENNReal.toReal_zero, le_refl]

end

/-! ### The requirement -/

/-- The requirement `Correct` (`Pr[DecryptionError] ≤ 0`) of a submission whose circuit is the
Regev circuit and which uses the random oracle, as the proof field of `sigaba submission` takes it:
`Correct := correct _ rfl rfl`. -/
theorem correct {R : Registry} (u : Submission Regev.Math.problem R) (hg : u.circuit = regev)
    (hu : u.uses = [⟨0, by decide⟩]) : Proves u .Correct := by
  obtain ⟨us, gr, dp, paper, controllers⟩ := u
  simp only at hg hu
  subst hg hu
  intro h _ I hI
  obtain ⟨K, hK⟩ := holds_eq hI
  intro κ
  exact prLe_correct (impl := Submission.impl ⟨[⟨0, by decide⟩], regev, dp, paper, controllers⟩ h)
    (fun _ _ => rfl) hK _ κ

end SigabaNeo.Lattices.PKE.Regev

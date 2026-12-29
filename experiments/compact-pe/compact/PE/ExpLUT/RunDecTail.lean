import PE.ExpLUT.RunWideAut
import PE.ExpLUT.RunDecTailMath

noncomputable section

/-!
# The dot product with the key and the decoding

`tailSpec : TailSpec S κ`. The loop `finalLoop` accumulates in `acc` the blocks `tail_tI` of the
exponents `i < W` (`tail_inner_step`, `tail_outer_step`); `decTail` adds the last block and
decodes `c_m − d₂ − acc`, which is `decryptRaw` (`tail_math`).
-/

set_option linter.overlappingInstances false
set_option linter.unusedSimpArgs false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Matrix Dim
open AdvancedCryptography.PE.BranchingProgram

section Env
variable (S κ : ℕ)

theorem tail_env_BC : envG S κ "BC" = nBC (dims S κ) := by
  rw [env_BC, envD_mb, envD_K]; simp only [nBC]
theorem tail_env_C2 : envG S κ "C2" = nC2 (dims S κ) := by
  rw [env_C2, envD_K]; simp only [nC2]
theorem tail_env_M4 : envG S κ "M4" = nM4 (dims S κ) := by
  rw [env_M4, envD_K]; simp only [nM4]
theorem tail_env_J2 : envG S κ "J2" = nJ2 (dims S κ) := by
  rw [env_J2, envD_b]; simp only [nJ2]
theorem tail_env_ch : envG S κ "ch" = ch (dims S κ) := by
  rw [env_ch, tail_env_BC]; simp only [ch]
theorem tail_env_oH : envG S κ "oH" = oH (dims S κ) := by
  rw [env_oH, tail_env_BC]; simp only [oH]
theorem tail_env_kE : envG S κ "kE" = kE (dims S κ) := by
  rw [env_kE, tail_env_BC, envD_W]; simp only [kE]
theorem tail_env_kL : envG S κ "kL" = kL (dims S κ) := by
  rw [env_kL, tail_env_kE, envD_W, tail_env_J2, tail_env_C2]; simp only [kL]; ring
theorem tail_env_ccm : envG S κ "ccm" = ccm (dims S κ) κ := by
  simp only [env_ccm, env_cc0, env_cci, env_ccb, env_cca, tail_env_ch, tail_env_J2, tail_env_C2,
    env_CD, envD_K, envD_b, ccm, cc0, cci, ccb, cca, nCD]; ring
theorem tail_env_od : envG S κ "od" = od (dims S κ) κ := by
  simp only [env_od, env_oAaut, env_oAin, env_oA0, env_oa, tail_env_oH, tail_env_J2, tail_env_C2,
    tail_env_M4, env_AD, envD_K, envD_b, od, oAaut, oAin, oA0, oa, nAD]; ring

end Env

theorem tail_safeAll_append {impl : Implementation} {κ : ℕ} {env : String → ℕ} :
    ∀ (a b : List Node), SafeAll impl κ (a ++ b) env → SafeAll impl κ b env
  | [], _, h => h
  | _ :: a, b, h => tail_safeAll_append a b h.2

theorem tail_safe (S κ : ℕ) :
    Safe (explutCircuit S) κ finalLoop (envG S κ) ∧ SafeAll (explutCircuit S) κ decTail (envG S κ) := by
  have h := safe_decMid S κ
  rw [decMid_eq] at h
  have h2 := tail_safeAll_append decConsts _ h.2
  exact ⟨h2.2.1, h2.2.2⟩

/-! ### The parts of `finalLoop` -/

/-- The body of the inner loop `k` of `finalLoop`. -/
def tail_inner : Node :=
        .seq [
          .call ⟨RSub, RSub.tm⟩ ["C2", "N", "K"] [{ buf := "ct", idx := { base := (.mul "ch" "N"), terms := [("k", (.mul "C2" "N"))] } }, { buf := "mpk", idx := { base := (.mul (.add "oH" "C2") "N"), terms := [("k", (.mul "M4" "N"))] } }] [{ buf := "ck", idx := { base := 0, terms := [] } }],
          .call ⟨Aut, Aut.tm⟩ ["C2", "N", "K", "W", "i", 0] [{ buf := "ck", idx := { base := 0, terms := [] } }] [{ buf := "ck", idx := { base := 0, terms := [] } }],
          .call ⟨RAdd, RAdd.tm⟩ ["C2", "N", "K"] [{ buf := "ck", idx := { base := 0, terms := [] } }, { buf := "g1", idx := { base := 0, terms := [] } }] [{ buf := "ck", idx := { base := 0, terms := [] } }],
          .call ⟨VecMat, VecMat.tm⟩ ["C2", 1, "N", "K"] [{ buf := "ck", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := (.mul "kE" "N"), terms := [("i", (.mul (.mul "J2" "C2") "N")), ("k", (.mul "C2" "N"))] } }] [{ buf := "r1", idx := { base := 0, terms := [] } }],
          .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"] [{ buf := "acc", idx := { base := 0, terms := [] } }, { buf := "r1", idx := { base := 0, terms := [] } }] [{ buf := "acc", idx := { base := 0, terms := [] } }]]

/-- One subtraction `sB_k ← ct_k − mpk_{BC + k}` of the tiled loop `tail_sub`. -/
def tail_subCall : Node :=
  .call ⟨RSub, RSub.tm⟩ [1, "N", "K"] [{ buf := "ct", idx := { base := 0, terms := [("k", "N")] } }, { buf := "mpk", idx := { base := (.mul "BC" "N"), terms := [("k", "N")] } }] [{ buf := "sB", idx := { base := 0, terms := [("k", "N")] } }]

/-- The tiled subtraction `sB ← ct − mpk_{BC ..}`, one ring element per call. -/
def tail_sub : Node := .loop "k" "BC" tail_subCall

/-- The first nodes of the body of `finalLoop`. -/
def tail_pre : List Node := [
      tail_sub,
      .loop "k" "BC" (.call ⟨Aut, Aut.tm⟩ [1, "N", "K", "W", "i", 0] [{ buf := "sB", idx := { base := 0, terms := [("k", "N")] } }] [{ buf := "sB", idx := { base := 0, terms := [("k", "N")] } }]),
      .loop "j" "BC" decDotBody]

theorem tail_finalLoop_eq :
    finalLoop = .loop "i" "W" (.seq (tail_pre ++ [.loop "k" "J2" tail_inner])) := rfl

/-- Evaluate the parameters and indices of a node of `finalLoop` or `decTail`. -/
macro "tail_ev" : tactic => `(tactic| (
  simp (config := {decide := true}) only [List.map_cons, List.map_nil, Size.eval, Index.eval,
    bindVar, ite_true, ite_false, size_eval_lit, List.sum_cons, List.sum_nil, tail_env_BC,
    tail_env_C2, tail_env_M4, tail_env_J2, tail_env_ch, tail_env_oH, tail_env_kE, tail_env_kL,
    tail_env_ccm, tail_env_od, envD_N, envD_K, envD_W, Nat.add_zero, Nat.zero_add, Nat.zero_mul,
    Nat.mul_zero] <;> ring))

theorem tail_rv_keep {N K : ℕ} {s s' : Store} {z : String} {o n : ℕ} {g : ℕ → RR N K}
    (h : RingOut N K s s' z o n g) {b : String} (hb : b ≠ z) (p : ℕ) : rv N K s' b p = rv N K s b p :=
  rv_congr (h.1 b hb) p

theorem tail_expOf (W j : ℕ) : expOf W j 0 = j := by simp [expOf]

theorem tail_decodeBit (D : Dims) (v : Rg D) :
    decodeBit D.N_pos v = decodeZMod (modQ D.K) (v.coeffs ⟨0, D.N_pos⟩) := by
  rw [← decode_rcoefs, rcoefs_getD_zero, ZMod.natCast_zmod_val]

/-- The constant coefficient of a ring element read at element `o N`. -/
theorem tail_rdRef_getD {N K κ : ℕ} {s : Store} {env : String → ℕ} {ref : Ref} {o : ℕ}
    (hN : 0 < N) (hidx : ref.idx.eval κ env = o * N) :
    (((rdRef κ s env ref N).getD 0 0 : ℕ) : ZMod (modQ K)) = (rv N K s ref.buf o).coeffs ⟨0, hN⟩ := by
  unfold rdRef rv relems relem
  rw [hidx, Negacyclic.coeffs_ofCoeffs, getD_take' _ _ _ hN]

/-- **A loop with an indexed invariant.** -/
theorem tail_good_loop {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m]
    [LawfulFailure m] (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m)
    {i : String} {n : Size} {b : Node} {env : String → ℕ} {s : Store}
    (I : ℕ → Store → Prop)
    (hstep : ∀ k < n.eval κ env, ∀ s, I k s →
      Good NF (I (k + 1)) (Node.run impl κ H b (bindVar env i k) s))
    (h0 : I 0 s) :
    Good NF (I (n.eval κ env)) (Node.run impl κ H (.loop i n b) env s) := by
  rw [Node.run_loop]
  suffices key : ∀ k ≤ n.eval κ env, Good NF (I k)
      ((List.range k).foldlM (fun s k => b.run impl κ H (bindVar env i k) s) s) from key _ le_rfl
  intro k
  induction k with
  | zero => intro _; simpa using good_pure NF h0
  | succ k ih =>
    intro hk
    rw [List.range_succ, List.foldlM_append]
    refine good_bind NF (ih (by omega)) fun s' hs' => ?_
    simpa using hstep k (by omega) s' hs'

section Decode

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m)
  (hc : ∀ n, NF.P (H.coins n))

include hc in
/-- **`Decode`**: the bit of the constant coefficient of the input. -/
theorem tail_decode {ps : List Size} {x z : Ref} {env : String → ℕ} {s : Store} {N K ox : ℕ}
    (hsafe : Safe impl κ (.call ⟨Decode, Decode.tm⟩ ps [x] [z]) env) (hs : Fits impl κ env s)
    (hN : 0 < N) (hps : ps.map (·.eval κ env) = [N, K]) (hx : x.idx.eval κ env = ox * N) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ≠ z.buf → s'.lookup c = s.lookup c) ∧
      ∃ a, s.lookup z.buf = some a ∧ s'.lookup z.buf = some (wr a (z.idx.eval κ env)
        [(decodeZMod (modQ K) ((rv N K s x.buf ox).coeffs ⟨0, hN⟩)).toNat]))
      (Node.run impl κ H (.call ⟨Decode, Decode.tm⟩ ps [x] [z]) env s) := by
  refine good_mono NF ?_ (good_call_vals impl κ H NF hc hsafe hs (by simp))
  rintro s' ⟨hfit, hkeep, cs, hval⟩
  refine ⟨hfit, fun c hc' => hkeep c (by simpa using hc'), ?_⟩
  have hrd : (Decode.inputs.zip [x]).map (fun q => rdRef κ s env q.2
      (q.1.count.eval 0 (Decode.env [N, K]))) = [rdRef κ s env x N] := by
    simp only [Decode, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
      Size.eval, Component.env, lookup_cons_ite]
    simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some]
  rw [hps] at hval
  change ∀ q ∈ [z].zip (Decode.meaning _ _ cs), _ at hval
  rw [hrd] at hval
  have hm : Decode.meaning [N, K] [rdRef κ s env x N] cs =
      [[(decodeZMod (modQ K) (((rdRef κ s env x N).getD 0 0 : ℕ) : ZMod (modQ K))).toNat]] := rfl
  rw [hm, tail_rdRef_getD hN hx] at hval
  exact hval (z, _) (by simp)

end Decode

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (S κ : ℕ) (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))

include hc in
theorem tail_inner_step (i k : ℕ) (s : Store) (cv mv kv gv : ℕ → RR (dims S κ).N (dims S κ).K)
    (hsafe : Safe (explutCircuit S) κ tail_inner (bindVar (bindVar (envG S κ) "i" i) "k" k))
    (hs : Fits (explutCircuit S) κ (bindVar (bindVar (envG S κ) "i" i) "k" k) s)
    (hct : ∀ p, rv (dims S κ).N (dims S κ).K s "ct" p = cv p)
    (hmpk : ∀ p, rv (dims S κ).N (dims S κ).K s "mpk" p = mv p)
    (hkey : ∀ p, rv (dims S κ).N (dims S κ).K s "key" p = kv p)
    (hg1 : ∀ p, rv (dims S κ).N (dims S κ).K s "g1" p = gv p) :
    Good NF (fun s' => Fits (explutCircuit S) κ (bindVar (bindVar (envG S κ) "i" i) "k" k) s' ∧
        (∀ b, b ∉ writes tail_inner → s'.lookup b = s.lookup b) ∧
        rv (dims S κ).N (dims S κ).K s' "acc" 0 =
          rv (dims S κ).N (dims S κ).K s "acc" 0 + tail_tE (dims S κ) cv mv kv gv i k)
      (Node.run (explutCircuit S) κ H tail_inner (bindVar (bindVar (envG S κ) "i" i) "k" k) s) := by
  have hK := (dims S κ).K_pos
  obtain ⟨h1, h2, h3, h4, h5, -⟩ := hsafe
  rw [tail_inner, Node.run_seq]
  simp only [Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  refine good_bind NF (rsub_ring (explutCircuit S) κ H NF hc hK h1 hs (N := (dims S κ).N) (n := nC2 (dims S κ))
    (ox := ch (dims S κ) + k * nC2 (dims S κ))
    (oy := oH (dims S κ) + nC2 (dims S κ) + k * nM4 (dims S κ)) (oz := 0)
    (by tail_ev) (by tail_ev) (by tail_ev) (by tail_ev)) fun s1 ⟨hs1, o1⟩ => ?_
  refine good_bind NF (aut_ring (explutCircuit S) κ H NF hc hK h2 hs1 (N := (dims S κ).N) (n := nC2 (dims S κ))
    (W := 2 ^ (dims S κ).b) (j := i) (neg := 0) (ox := 0) (oz := 0)
    (by tail_ev) (by tail_ev) (by tail_ev)) fun s2 ⟨hs2, o2⟩ => ?_
  refine good_bind NF (radd_ring (explutCircuit S) κ H NF hc hK h3 hs2 (N := (dims S κ).N) (n := nC2 (dims S κ))
    (ox := 0) (oy := 0) (oz := 0)
    (by tail_ev) (by tail_ev) (by tail_ev) (by tail_ev)) fun s3 ⟨hs3, o3⟩ => ?_
  refine good_bind NF (vecMat_ring (explutCircuit S) κ H NF hc hK h4 hs3 (N := (dims S κ).N) (mm := nC2 (dims S κ))
    (n := 1) (ox := 0) (oy := kE (dims S κ) + i * (nJ2 (dims S κ) * nC2 (dims S κ)) +
      k * nC2 (dims S κ)) (oz := 0)
    (by tail_ev) (by tail_ev) (by tail_ev) (by tail_ev)) fun s4 ⟨hs4, o4⟩ => ?_
  refine good_mono NF ?_ (radd_ring (explutCircuit S) κ H NF hc hK h5 hs4 (N := (dims S κ).N) (n := 1)
    (ox := 0) (oy := 0) (oz := 0)
    (by tail_ev) (by tail_ev) (by tail_ev) (by tail_ev))
  rintro s5 ⟨hs5, o5⟩
  dsimp only at o1 o2 o3 o4 o5
  refine ⟨hs5, fun b hb => ?_, ?_⟩
  · simp only [tail_inner, writes, List.map_cons, List.map_nil, writesAll, List.append_nil,
      List.mem_append, List.mem_cons, List.not_mem_nil, or_false, not_or] at hb
    rw [o5.1 b hb.2.2.2.2, o4.1 b hb.2.2.2.1, o3.1 b hb.2.2.1, o2.1 b hb.2.1, o1.1 b hb.1]
  have e5 : rv (dims S κ).N (dims S κ).K s5 "acc" 0 =
      rv (dims S κ).N (dims S κ).K s4 "acc" 0 + rv (dims S κ).N (dims S κ).K s4 "r1" 0 := by
    simpa using o5.2.1 0 (by norm_num)
  have e4 : rv (dims S κ).N (dims S κ).K s4 "r1" 0 = ∑ a ∈ Finset.range (nC2 (dims S κ)),
      rv (dims S κ).N (dims S κ).K s3 "ck" a * rv (dims S κ).N (dims S κ).K s3 "key"
        (kE (dims S κ) + i * (nJ2 (dims S κ) * nC2 (dims S κ)) + k * nC2 (dims S κ) + a) := by
    simpa [Nat.add_assoc] using o4.2.1 0 (by norm_num)
  rw [e5, e4, tail_rv_keep o4 (by decide), tail_rv_keep o3 (by decide),
    tail_rv_keep o2 (by decide), tail_rv_keep o1 (by decide)]
  rw [add_right_inj]
  unfold tail_tE
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' := Finset.mem_range.mp ha
  have v3 := o3.2.1 a ha'
  have v2 := o2.2.1 a ha'
  have v1 := o1.2.1 a ha'
  simp only [Nat.zero_add] at v1 v2 v3
  rw [v3, v2, v1, tail_rv_keep o2 (by decide), tail_rv_keep o1 (by decide),
    tail_rv_keep o3 (by decide), tail_rv_keep o2 (by decide), tail_rv_keep o1 (by decide),
    hct, hmpk, hkey, hg1]
  rw [tail_expOf]

include hc in
theorem tail_inner_loop (i : ℕ) (s : Store) (cv mv kv gv : ℕ → RR (dims S κ).N (dims S κ).K)
    (hsafe : Safe (explutCircuit S) κ (.loop "k" "J2" tail_inner) (bindVar (envG S κ) "i" i))
    (hs : Fits (explutCircuit S) κ (bindVar (envG S κ) "i" i) s)
    (hct : ∀ p, rv (dims S κ).N (dims S κ).K s "ct" p = cv p)
    (hmpk : ∀ p, rv (dims S κ).N (dims S κ).K s "mpk" p = mv p)
    (hkey : ∀ p, rv (dims S κ).N (dims S κ).K s "key" p = kv p)
    (hg1 : ∀ p, rv (dims S κ).N (dims S κ).K s "g1" p = gv p) :
    Good NF (fun s' => Fits (explutCircuit S) κ (bindVar (envG S κ) "i" i) s' ∧
        (∀ b, b ∉ writes tail_inner → s'.lookup b = s.lookup b) ∧
        rv (dims S κ).N (dims S κ).K s' "acc" 0 = rv (dims S κ).N (dims S κ).K s "acc" 0 +
          ∑ k ∈ Finset.range (nJ2 (dims S κ)), tail_tE (dims S κ) cv mv kv gv i k)
      (Node.run (explutCircuit S) κ H (.loop "k" "J2" tail_inner) (bindVar (envG S κ) "i" i) s) := by
  obtain ⟨hnb, hb⟩ := hsafe
  have hJ : (Size.var "J2").eval κ (bindVar (envG S κ) "i" i) = nJ2 (dims S κ) := by tail_ev
  have key := tail_good_loop (explutCircuit S) κ H NF (i := "k") (n := "J2") (b := tail_inner)
    (env := bindVar (envG S κ) "i" i) (s := s)
    (fun k s' => Fits (explutCircuit S) κ (bindVar (envG S κ) "i" i) s' ∧
        (∀ b, b ∉ writes tail_inner → s'.lookup b = s.lookup b) ∧
        rv (dims S κ).N (dims S κ).K s' "acc" 0 = rv (dims S κ).N (dims S κ).K s "acc" 0 +
          ∑ k' ∈ Finset.range k, tail_tE (dims S κ) cv mv kv gv i k')
    (fun k hk s' ⟨hs', hf', ha'⟩ => by
      have hw : ∀ c : String, c ∉ writes tail_inner →
          ∀ p, rv (dims S κ).N (dims S κ).K s' c p = rv (dims S κ).N (dims S κ).K s c p :=
        fun c hc' p => rv_congr (hf' c hc') p
      have hnw : ∀ c ∈ ["ct", "mpk", "key", "g1"], c ∉ writes tail_inner := by
        simp [tail_inner, writes, writesAll]
      refine good_mono NF ?_ (tail_inner_step S κ H NF hc i k s' cv mv kv gv (hb k hk)
        ((fits_bindVar _ κ k (noBufVar_k S) s').mpr hs')
        (fun p => (hw _ (hnw _ (by simp)) p).trans (hct p))
        (fun p => (hw _ (hnw _ (by simp)) p).trans (hmpk p))
        (fun p => (hw _ (hnw _ (by simp)) p).trans (hkey p))
        (fun p => (hw _ (hnw _ (by simp)) p).trans (hg1 p)))
      rintro s'' ⟨hs'', hf'', ha''⟩
      refine ⟨(fits_bindVar _ κ k (noBufVar_k S) s'').mp hs'', fun b hb' => (hf'' b hb').trans
        (hf' b hb'), ?_⟩
      rw [ha'', ha', Finset.sum_range_succ, add_assoc])
    ⟨hs, fun _ _ => rfl, by simp⟩
  rw [hJ] at key
  exact key

include hc in
/-- Accumulate a B block directly into the incoming sum. The empty prefix
preserves that sum. Only the original scratch ring and accumulator can change. -/
theorem tail_dot_loop (i : ℕ) (s : Store)
    (hsafe : Safe (explutCircuit S) κ (.loop "j" "BC" decDotBody) (bindVar (envG S κ) "i" i))
    (hs : Fits (explutCircuit S) κ (bindVar (envG S κ) "i" i) s) :
    Good NF (fun s' => Fits (explutCircuit S) κ (bindVar (envG S κ) "i" i) s' ∧
        (∀ b, b ≠ "r1" → b ≠ "acc" → s'.lookup b = s.lookup b) ∧
        rv (dims S κ).N (dims S κ).K s' "acc" 0 = rv (dims S κ).N (dims S κ).K s "acc" 0 +
          ∑ a ∈ Finset.range (nBC (dims S κ)),
            rv (dims S κ).N (dims S κ).K s "sB" a *
            rv (dims S κ).N (dims S κ).K s "key" (i * nBC (dims S κ) + a))
      (Node.run (explutCircuit S) κ H (.loop "j" "BC" decDotBody) (bindVar (envG S κ) "i" i) s) := by
  obtain ⟨hnb, hb⟩ := hsafe
  have hK := (dims S κ).K_pos
  have hB : (Size.var "BC").eval κ (bindVar (envG S κ) "i" i) = nBC (dims S κ) := by tail_ev
  have key := tail_good_loop (explutCircuit S) κ H NF (i := "j") (n := "BC") (b := decDotBody)
    (env := bindVar (envG S κ) "i" i) (s := s)
    (fun j t => Fits (explutCircuit S) κ (bindVar (envG S κ) "i" i) t ∧
        (∀ b, b ≠ "r1" → b ≠ "acc" → t.lookup b = s.lookup b) ∧
        rv (dims S κ).N (dims S κ).K t "acc" 0 = rv (dims S κ).N (dims S κ).K s "acc" 0 +
          ∑ a ∈ Finset.range j, rv (dims S κ).N (dims S κ).K s "sB" a *
            rv (dims S κ).N (dims S κ).K s "key" (i * nBC (dims S κ) + a))
    (fun j hj t ⟨ht, hf, ha⟩ => by
      obtain ⟨hm, hadd, -⟩ := hb j hj
      rw [decDotBody, Node.run_seq]
      simp only [Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
      refine good_bind NF (vecMat_ring (explutCircuit S) κ H NF hc hK hm
        ((fits_bindVar _ κ j hnb t).mpr ht) (N := (dims S κ).N)
        (mm := 1) (n := 1) (ox := j) (oy := i * nBC (dims S κ) + j) (oz := 0)
        (by tail_ev) (by tail_ev) (by tail_ev) (by tail_ev)) fun u ⟨hu, prod⟩ => ?_
      refine good_mono NF ?_ (radd_ring (explutCircuit S) κ H NF hc hK hadd hu
        (N := (dims S κ).N) (n := 1) (ox := 0) (oy := 0) (oz := 0)
        (by tail_ev) (by tail_ev) (by tail_ev) (by tail_ev))
      rintro v ⟨hv, total⟩
      dsimp only at prod total
      refine ⟨(fits_bindVar _ κ j hnb v).mp hv, fun b br ba => ?_, ?_⟩
      · rw [total.1 b ba, prod.1 b br, hf b br ba]
      have hp : rv (dims S κ).N (dims S κ).K u "r1" 0 =
          rv (dims S κ).N (dims S κ).K t "sB" j *
          rv (dims S κ).N (dims S κ).K t "key" (i * nBC (dims S κ) + j) := by
        simpa using prod.2.1 0 (by norm_num)
      have hv' : rv (dims S κ).N (dims S κ).K v "acc" 0 =
          rv (dims S κ).N (dims S κ).K u "acc" 0 + rv (dims S κ).N (dims S κ).K u "r1" 0 := by
        simpa using total.2.1 0 (by norm_num)
      rw [hv', hp, tail_rv_keep prod (by decide), ha,
        rv_congr (hf "sB" (by decide) (by decide)) j,
        rv_congr (hf "key" (by decide) (by decide)) _, Finset.sum_range_succ, add_assoc])
    ⟨hs, fun _ _ _ => rfl, by simp⟩
  rw [hB] at key
  exact key

include hc in
/-- The subtraction `sB_a = ct_a − mpk_{BC + a}`, one ring element per call. Only `sB` changes,
and only its first `BC` elements. -/
theorem tail_sub_loop (i : ℕ) (s : Store)
    (hsafe : Safe (explutCircuit S) κ tail_sub (bindVar (envG S κ) "i" i))
    (hs : Fits (explutCircuit S) κ (bindVar (envG S κ) "i" i) s) :
    Good NF (fun s' => Fits (explutCircuit S) κ (bindVar (envG S κ) "i" i) s' ∧
        RingOut (dims S κ).N (dims S κ).K s s' "sB" 0 (nBC (dims S κ))
          (fun r => rv (dims S κ).N (dims S κ).K s "ct" (0 + r) -
            rv (dims S κ).N (dims S κ).K s "mpk" (nBC (dims S κ) + r)))
      (Node.run (explutCircuit S) κ H tail_sub (bindVar (envG S κ) "i" i) s) := by
  unfold tail_sub at hsafe ⊢
  obtain ⟨hnb, hb⟩ := hsafe
  have hK := (dims S κ).K_pos
  have hB : (Size.var "BC").eval κ (bindVar (envG S κ) "i" i) = nBC (dims S κ) := by tail_ev
  have key := tail_good_loop (explutCircuit S) κ H NF (i := "k") (n := "BC") (b := tail_subCall)
    (env := bindVar (envG S κ) "i" i) (s := s)
    (fun j t => Fits (explutCircuit S) κ (bindVar (envG S κ) "i" i) t ∧
      RingOut (dims S κ).N (dims S κ).K s t "sB" 0 j
        (fun r => rv (dims S κ).N (dims S κ).K s "ct" (0 + r) -
          rv (dims S κ).N (dims S κ).K s "mpk" (nBC (dims S κ) + r)))
    (fun j hj t ⟨ht, hf, hv, hout⟩ => by
      refine good_mono NF ?_ (rsub_ring (explutCircuit S) κ H NF hc hK (hb j hj)
        ((fits_bindVar _ κ j hnb t).mpr ht) (N := (dims S κ).N) (n := 1) (ox := j)
        (oy := nBC (dims S κ) + j) (oz := j) (by tail_ev) (by tail_ev) (by tail_ev) (by tail_ev))
      rintro u ⟨hu, o⟩
      dsimp only at o
      refine ⟨(fits_bindVar _ κ j hnb u).mp hu, fun c hc' => (o.1 c hc').trans (hf c hc'),
        fun r hr => ?_, fun p hp => ?_⟩
      · rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
        · rw [o.2.2 (0 + r) (Or.inl (by omega)), hv r hr]
        · have e := o.2.1 0 (by norm_num)
          simp only [Nat.add_zero] at e
          simp only [Nat.zero_add]
          rw [e, rv_congr (hf "ct" (by decide)), rv_congr (hf "mpk" (by decide))]
      · rcases hp with hp | hp
        · omega
        · rw [o.2.2 p (Or.inr (by omega)), hout p (Or.inr (by omega))])
    ⟨hs, fun _ _ => rfl, fun r hr => absurd hr (Nat.not_lt_zero _), fun _ _ => rfl⟩
  rw [hB] at key
  exact key

include hc in
theorem tail_outer_step (i : ℕ) (s : Store) (cv mv kv gv : ℕ → RR (dims S κ).N (dims S κ).K)
    (hsafe : Safe (explutCircuit S) κ (.seq (tail_pre ++ [.loop "k" "J2" tail_inner]))
      (bindVar (envG S κ) "i" i))
    (hs : Fits (explutCircuit S) κ (bindVar (envG S κ) "i" i) s)
    (hct : ∀ p, rv (dims S κ).N (dims S κ).K s "ct" p = cv p)
    (hmpk : ∀ p, rv (dims S κ).N (dims S κ).K s "mpk" p = mv p)
    (hkey : ∀ p, rv (dims S κ).N (dims S κ).K s "key" p = kv p)
    (hg1 : ∀ p, rv (dims S κ).N (dims S κ).K s "g1" p = gv p) :
    Good NF (fun s' => Fits (explutCircuit S) κ (bindVar (envG S κ) "i" i) s' ∧
        (∀ b, b ∉ writes (.seq (tail_pre ++ [.loop "k" "J2" tail_inner])) →
          s'.lookup b = s.lookup b) ∧
        rv (dims S κ).N (dims S κ).K s' "acc" 0 =
          rv (dims S κ).N (dims S κ).K s "acc" 0 + tail_tI (dims S κ) cv mv kv gv i)
      (Node.run (explutCircuit S) κ H (.seq (tail_pre ++ [.loop "k" "J2" tail_inner]))
        (bindVar (envG S κ) "i" i) s) := by
  have hK := (dims S κ).K_pos
  obtain ⟨h1, h2, h3, h5, -⟩ := hsafe
  rw [Node.run_seq]
  simp only [tail_pre, List.cons_append, List.nil_append, Node.runAll_cons, Node.runAll_nil,
    LawfulFailure.pure_eq, bind_pure]
  refine good_bind NF (tail_sub_loop S κ H NF hc i s h1 hs) fun s1 ⟨hs1, o1⟩ => ?_
  obtain ⟨aB, haB, hzB, -⟩ := hs1 "sB" _ (bufsf_sB S)
  refine good_bind NF (WideAut.inplace _ κ H NF hc (d := "BC") (y := "sB")
    (n := nBC (dims S κ)) (N := (dims S κ).N) (W := 2 ^ (dims S κ).b) (i := i)
    h2 hs1 (by tail_ev) (by tail_ev) (by tail_ev) (by tail_ev) (by tail_ev) hK haB
    (le_of_eq (by rw [hzB]; tail_ev))) fun s2 ⟨hs2, o2⟩ => ?_
  refine good_bind NF (tail_dot_loop S κ H NF hc i s2 h3 hs2) fun s4 ⟨hs4, f4, a4⟩ => ?_
  have k4 : ∀ c : String, c ≠ "sB" → c ≠ "r1" → c ≠ "acc" →
      ∀ p, rv (dims S κ).N (dims S κ).K s4 c p = rv (dims S κ).N (dims S κ).K s c p :=
    fun c c1 c2 c3 p => by
      rw [rv_congr (f4 c c2 c3) p, tail_rv_keep o2 c1, tail_rv_keep o1 c1]
  refine good_mono NF ?_ (tail_inner_loop S κ H NF hc i s4 cv mv kv gv h5 hs4
    (fun p => (k4 _ (by decide) (by decide) (by decide) p).trans (hct p))
    (fun p => (k4 _ (by decide) (by decide) (by decide) p).trans (hmpk p))
    (fun p => (k4 _ (by decide) (by decide) (by decide) p).trans (hkey p))
    (fun p => (k4 _ (by decide) (by decide) (by decide) p).trans (hg1 p)))
  rintro s5 ⟨hs5, f5, a5⟩
  refine ⟨hs5, fun b hb => ?_, ?_⟩
  · have hb' : b ∉ writes tail_inner ∧ b ≠ "sB" ∧ b ≠ "r1" ∧ b ≠ "acc" := by
      refine ⟨fun h => hb ?_, ?_, ?_, ?_⟩
      · simp only [writes, writesAll, List.map_cons, List.map_nil, List.append_nil,
          List.mem_append] at h ⊢
        simp [h]
      all_goals rintro rfl; exact hb (by simp [decDotBody, writes, writesAll])
    rw [f5 b hb'.1, f4 b hb'.2.2.1 hb'.2.2.2, o2.1 b hb'.2.1, o1.1 b hb'.2.1]
  rw [a5, a4, tail_rv_keep o2 (by decide), tail_rv_keep o1 (by decide),
    tail_tI, add_assoc, add_right_inj, add_left_inj]
  unfold tail_tB
  refine Finset.sum_congr rfl fun a ha => ?_
  have ha' := Finset.mem_range.mp ha
  have v2 := o2.2.1 a ha'
  have v1 := o1.2.1 a ha'
  simp only [Nat.zero_add] at v1 v2
  rw [v2, v1, tail_rv_keep o2 (by decide), tail_rv_keep o1 (by decide), hct, hmpk, hkey,
    tail_expOf]

end Run

/-- **The dot product with the key and the decoding.** -/
theorem tailSpec (S κ : ℕ) : TailSpec S κ := by
  intro m _ _ _ _ H NF hc mpk k ct F s0 hs0 hw hcst hacc hA hcc
  have hK := (dims S κ).K_pos
  obtain ⟨hloop, htail⟩ := tail_safe S κ
  rw [tail_finalLoop_eq] at hloop ⊢
  obtain ⟨-, hbody⟩ := hloop
  have hW : (Size.var "W").eval κ (envG S κ) = 2 ^ (dims S κ).b := by
    simp only [Size.eval]; exact envD_W S κ
  have hnw : ∀ c ∈ ["ct", "mpk", "key", "g1", "ccur", "Acur"],
      c ∉ writes (.seq (tail_pre ++ [.loop "k" "J2" tail_inner])) := by
    simp [tail_pre, tail_sub, tail_subCall, decDotBody, tail_inner, writes, writesAll]
  -- the loop over the exponents
  have key := tail_good_loop (explutCircuit S) κ H NF (i := "i") (n := "W")
    (b := .seq (tail_pre ++ [.loop "k" "J2" tail_inner])) (env := envG S κ) (s := s0)
    (fun i s' => Fits (explutCircuit S) κ (envG S κ) s' ∧
        (∀ b, b ∉ writes (.seq (tail_pre ++ [.loop "k" "J2" tail_inner])) →
          s'.lookup b = s0.lookup b) ∧
        rv (dims S κ).N (dims S κ).K s' "acc" 0 = ∑ i' ∈ Finset.range i,
          tail_tI (dims S κ) (rv _ _ s0 "ct") (rv _ _ s0 "mpk") (rv _ _ s0 "key") (rv _ _ s0 "g1") i')
    (fun i hi s' ⟨hs', hf', ha'⟩ => by
      have hr : ∀ c ∈ ["ct", "mpk", "key", "g1", "ccur", "Acur"], ∀ p,
          rv (dims S κ).N (dims S κ).K s' c p = rv (dims S κ).N (dims S κ).K s0 c p :=
        fun c hc' p => rv_congr (hf' c (hnw c hc')) p
      refine good_mono NF ?_ (tail_outer_step S κ H NF hc i s' _ _ _ _ (hbody i hi)
        ((fits_bindVar _ κ i (noBufVar_i S) s').mpr hs')
        (hr _ (by simp)) (hr _ (by simp)) (hr _ (by simp)) (hr _ (by simp)))
      rintro s'' ⟨hs'', hf'', ha''⟩
      refine ⟨(fits_bindVar _ κ i (noBufVar_i S) s'').mp hs'', fun b hb' => (hf'' b hb').trans
        (hf' b hb'), ?_⟩
      rw [ha'', ha', Finset.sum_range_succ])
    ⟨hs0, fun _ _ => rfl, by simpa using hacc⟩
  rw [hW] at key
  rw [Node.runAll_cons]
  refine good_bind NF key fun sf ⟨hsf, hff, haf⟩ => ?_
  have hrf : ∀ c ∈ ["ct", "mpk", "key", "g1", "ccur", "Acur"], ∀ p,
      rv (dims S κ).N (dims S κ).K sf c p = rv (dims S κ).N (dims S κ).K s0 c p :=
    fun c hc' p => rv_congr (hff c (hnw c hc')) p
  -- the tail
  obtain ⟨d1, d2, d3, d4, d5, d6, -⟩ := htail
  simp only [decTail, Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  refine good_bind NF (rsub_ring (explutCircuit S) κ H NF hc hK d1 hsf (N := (dims S κ).N)
    (n := nC2 (dims S κ)) (ox := 0) (oy := nC2 (dims S κ)) (oz := 0)
    (by tail_ev) (by tail_ev) (by tail_ev) (by tail_ev)) fun s1 ⟨hs1, o1⟩ => ?_
  refine good_bind NF (vecMat_ring (explutCircuit S) κ H NF hc hK d2 hs1 (N := (dims S κ).N)
    (mm := nC2 (dims S κ)) (n := 1) (ox := 0) (oy := kL (dims S κ)) (oz := 0)
    (by tail_ev) (by tail_ev) (by tail_ev) (by tail_ev)) fun s2 ⟨hs2, o2⟩ => ?_
  refine good_bind NF (radd_ring (explutCircuit S) κ H NF hc hK d3 hs2 (N := (dims S κ).N)
    (n := 1) (ox := 0) (oy := 0) (oz := 0)
    (by tail_ev) (by tail_ev) (by tail_ev) (by tail_ev)) fun s3 ⟨hs3, o3⟩ => ?_
  refine good_bind NF (rsub_ring (explutCircuit S) κ H NF hc hK d4 hs3 (N := (dims S κ).N)
    (n := 1) (ox := ccm (dims S κ) κ) (oy := od (dims S κ) κ + 1) (oz := 0)
    (by tail_ev) (by tail_ev) (by tail_ev) (by tail_ev)) fun s4 ⟨hs4, o4⟩ => ?_
  refine good_bind NF (rsub_ring (explutCircuit S) κ H NF hc hK d5 hs4 (N := (dims S κ).N)
    (n := 1) (ox := 0) (oy := 0) (oz := 0)
    (by tail_ev) (by tail_ev) (by tail_ev) (by tail_ev)) fun s5 ⟨hs5, o5⟩ => ?_
  refine good_mono NF ?_ (tail_decode (explutCircuit S) κ H NF hc d6 hs5 (dims S κ).N_pos
    (K := (dims S κ).K) (ox := 0) (by tail_ev) (by tail_ev))
  rintro s6 ⟨hs6, f6, a, ha, ha6⟩
  dsimp only at o1 o2 o3 o4 o5 f6 ha ha6
  refine ⟨hs6, fun b hb => ?_, ?_⟩
  · have hb' : b ∉ writes (.seq (tail_pre ++ [.loop "k" "J2" tail_inner])) ∧ b ≠ "ck" ∧
        b ≠ "r1" ∧ b ≠ "acc" ∧ b ≠ "mu" := by
      refine ⟨fun h => hb (List.mem_append_left _ h), ?_, ?_, ?_, ?_⟩
      all_goals rintro rfl; exact hb (by simp [writes, writesAll, decTail])
    rw [f6 b hb'.2.2.2.2, o5.1 b hb'.2.2.1, o4.1 b hb'.2.2.1, o3.1 b hb'.2.2.2.1,
      o2.1 b hb'.2.2.1, o1.1 b hb'.2.1, hff b hb'.1]
  have hi0 : Index.eval κ (envG S κ) ({ base := 0, terms := [] } : Index) = 0 := by
    simp only [Index.eval, size_eval_lit, List.map_nil, List.sum_nil, Nat.add_zero]
  rw [hi0] at ha6
  obtain ⟨a', ha', hz⟩ := size_of_fits S κ hs5 (bufsf_mu S)
  rw [ha] at ha'
  cases ha'
  rw [lookup_full ⟨a, ha, ha6⟩ ha (by simpa using hz)]
  have e5 : rv (dims S κ).N (dims S κ).K s5 "r1" 0 =
      rv (dims S κ).N (dims S κ).K s4 "r1" 0 - rv (dims S κ).N (dims S κ).K s4 "acc" 0 := by
    simpa using o5.2.1 0 (by norm_num)
  have e4 : rv (dims S κ).N (dims S κ).K s4 "r1" 0 =
      rv (dims S κ).N (dims S κ).K s3 "ct" (ccm (dims S κ) κ) -
        rv (dims S κ).N (dims S κ).K s3 "mpk" (od (dims S κ) κ + 1) := by
    simpa using o4.2.1 0 (by norm_num)
  have e3 : rv (dims S κ).N (dims S κ).K s3 "acc" 0 =
      rv (dims S κ).N (dims S κ).K s2 "acc" 0 + rv (dims S κ).N (dims S κ).K s2 "r1" 0 := by
    simpa using o3.2.1 0 (by norm_num)
  have e2 : rv (dims S κ).N (dims S κ).K s2 "r1" 0 = ∑ a ∈ Finset.range (nC2 (dims S κ)),
      rv (dims S κ).N (dims S κ).K s1 "ck" a * rv (dims S κ).N (dims S κ).K s1 "key"
        (kL (dims S κ) + a) := by
    simpa using o2.2.1 0 (by norm_num)
  have e1 : ∑ a ∈ Finset.range (nC2 (dims S κ)),
      rv (dims S κ).N (dims S κ).K s1 "ck" a * rv (dims S κ).N (dims S κ).K s1 "key"
        (kL (dims S κ) + a) = ∑ a ∈ Finset.range (nC2 (dims S κ)),
      (rv (dims S κ).N (dims S κ).K s0 "ccur" a - rv (dims S κ).N (dims S κ).K s0 "Acur"
        (nC2 (dims S κ) + a)) * rv (dims S κ).N (dims S κ).K s0 "key" (kL (dims S κ) + a) := by
    refine Finset.sum_congr rfl fun a ha => ?_
    have v1 := o1.2.1 a (Finset.mem_range.mp ha)
    simp only [Nat.zero_add] at v1
    rw [v1, tail_rv_keep o1 (by decide), hrf _ (by simp), hrf _ (by simp), hrf _ (by simp)]
  have hg : ∀ c : Col (dims S κ).K, rv (dims S κ).N (dims S κ).K s0 "g1" (colIdx c) =
      (setting (dims S κ)).G 1 c := fun c => by simpa using hcst.2.2.2.2.1 c
  have hcc' : ∀ c : Col (dims S κ).K, rv (dims S κ).N (dims S κ).K s0 "ccur" (colIdx c) =
      evalCiphertext (helperMap (dims S κ)) mpk F ct c := fun c => by simpa using hcc c
  have hA' : ∀ c : Col (dims S κ).K, rv (dims S κ).N (dims S κ).K s0 "Acur"
      (nC2 (dims S κ) + colIdx c) = keyPK (helperMap (dims S κ)) mpk F 1 c := fun c => by
    simpa using hA 1 c
  have hr : rv (dims S κ).N (dims S κ).K s5 "r1" 0 =
      decryptRaw (helperMap (dims S κ)) mpk F k ct := by
    rw [← tail_math (dims S κ) mpk k ct F _ _ _ _ _ _ hw.2.2 hw.1 hw.2.1 hg hcc' hA', e5, e4,
      tail_rv_keep o4 (by decide), e3, e2, e1, tail_rv_keep o3 (by decide),
      tail_rv_keep o2 (by decide), tail_rv_keep o1 (by decide), tail_rv_keep o3 (by decide),
      tail_rv_keep o2 (by decide), tail_rv_keep o1 (by decide), hrf _ (by simp), hrf _ (by simp),
      tail_rv_keep o2 (by decide), tail_rv_keep o1 (by decide), haf]
  rw [hr]
  unfold decrypt
  rw [tail_decodeBit]

end AdvancedCryptography.ExpLUT.Arch

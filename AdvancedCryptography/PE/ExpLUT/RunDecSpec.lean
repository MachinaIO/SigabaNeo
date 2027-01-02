import SigabaNeoStd.Encode.ListBlocks
import SigabaNeoStd.Circuit.Ports.Query
import PE.ExpLUT.RunDecState

/-!
# `DecSpec` from the parts

The constants of `decPre` (`decConsts`), the masking of the bit with `vok = 1`, and the assembly
of `HeadSpec`, `EvalLoopSpec` and `TailSpec` into `DecSpec`.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo.Encode
open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Matrix Dim
open AdvancedCryptography.PE.BranchingProgram

/-! ### Zero buffers -/

theorem spec_relem_nil (N K : ℕ) : relem N K [] = 0 := by
  apply Negacyclic.ext
  funext i
  simp [relem]

theorem spec_rv_replicate {N K : ℕ} {s : Store} {b : String} {n : ℕ}
    (h : s.lookup b = some (Array.replicate n 0)) (r : ℕ) : rv N K s b r = 0 := by
  rw [rv_of_lookup h]
  unfold relems
  rw [← spec_relem_nil N K]
  refine relem_congr fun i _ => ?_
  simp [List.getD_eq_getElem?_getD, List.getElem?_replicate]
  split_ifs <;> rfl

/-! ### The masking with `vok = 1` -/

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (S κ : ℕ) (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))

include hc in
/-- **The masking of `dec`** with `vok = 1`: the framed bit `mu`. -/
theorem spec_dec_end_good {s : Store} (hs : Fits (explutCircuit S) κ (envG S κ) s) (v : Bool)
    (hv : s.lookup "vok" = some #[1]) (hmu : s.lookup "mu" = some #[v.toNat]) :
    Good NF (fun s' => s'.lookup "dout" = some #[1, v.toNat, 0])
      (Node.runAll (explutCircuit S) κ H decEnd (envG S κ) s) := by
  have hall : SafeAll (explutCircuit S) κ decEnd (envG S κ) := by simp only [decEnd]; sf_safe
  simp only [decEnd, SafeAll] at hall
  obtain ⟨h1, h2, -⟩ := hall
  simp only [decEnd, Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  refine good_bind NF (good_call_vals (explutCircuit S) κ H NF hc h1 hs (by decide))
    fun s1 ⟨hs1, _, cs, hval⟩ => ?_
  have hm : s1.lookup "mu" = some #[v.toNat] := by
    have hxs : (Mask.inputs.zip [({ buf := "vok" } : Ref), { buf := "mu" }]).map (fun q =>
        rdRef κ s (envG S κ) q.2 (q.1.count.eval 0 (Mask.env [1, 1]))) = [[1], [v.toNat]] := by
      simp only [Mask, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
        Size.eval, Component.env, lookup_cons_ite]
      simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some,
        rdRef_full (c := 1) hv rfl, rdRef_full (c := 1) hmu rfl]
    have hpv : ([1, 1] : List Size).map (·.eval κ (envG S κ)) = [1, 1] := rfl
    rw [hpv, hxs] at hval
    have hmean : Mask.meaning [1, 1] [[1], [v.toNat]] cs = [[v.toNat]] := by
      cases v <;> rfl
    rw [hmean] at hval
    simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq, Index.eval, List.map_nil, List.sum_nil, size_eval_lit, Nat.add_zero] at hval
    exact lookup_full hval hmu rfl
  obtain ⟨aD, haD, hzD⟩ := fits_lookup _ κ hs1 (bufsf_dout S)
  refine good_mono NF ?_ (good_call_vals (explutCircuit S) κ H NF hc h2 hs1 (by decide))
  rintro s2 ⟨-, -, cs', hval'⟩
  have hxs : (Frame.inputs.zip [({ buf := "mu" } : Ref)]).map (fun q =>
      rdRef κ s1 (envG S κ) q.2 (q.1.count.eval 0 (Frame.env [1]))) = [[v.toNat]] := by
    simp only [Frame, List.zip_cons_cons, List.zip_nil_left, List.map_cons, List.map_nil, pt,
      Size.eval, Component.env, lookup_cons_ite]
    simp (config := {decide := true}) only [ite_true, ite_false, Option.getD_some,
      rdRef_full (c := 1) hm rfl]
  have hpv : ([1] : List Size).map (·.eval κ (envG S κ)) = [1] := rfl
  rw [hpv, hxs] at hval'
  have hmean : Frame.meaning [1] [[v.toNat]] cs' = [[1, v.toNat, 0]] := by
    cases v <;> rfl
  rw [hmean] at hval'
  simp only [List.zip_cons_cons, List.zip_nil_left, List.mem_cons, List.not_mem_nil, or_false,
    forall_eq, Index.eval, List.map_nil, List.sum_nil, size_eval_lit, Nat.add_zero] at hval'
  exact lookup_full hval' haD (by simpa [Size.eval] using hzD)

end Run

/-! ### The constants -/

section Consts

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m)
  (hc : ∀ n, NF.P (H.coins n))

include hc in
/-- `MonoMul⟨N, K, 1, 0⟩`: the ring element `1`. -/
theorem spec_monoMul_ring {env : String → ℕ} {s : Store} {N K : ℕ} (hK : 0 < K) {ps : List Size}
    {x z : Ref} {oz : ℕ}
    (hsafe : Safe impl κ (.call ⟨MonoMul, MonoMul.tm⟩ ps [x] [z]) env) (hs : Fits impl κ env s)
    (hps : ps.map (·.eval κ env) = [N, K, 1, 0]) (hz : z.idx.eval κ env = oz * N) :
    Good NF (fun s' => Fits impl κ env s' ∧ RingOut N K s s' z.buf oz 1 (fun _ => 1))
      (Node.run impl κ H (.call ⟨MonoMul, MonoMul.tm⟩ ps [x] [z]) env s) := by
  refine ring_call impl κ H NF hc hsafe hs hK _ (fun cs => ?_) hz
  rw [hps]
  change [rcoefs N K (monoX N ^ (0 * _))] = _
  simp only [rlist, zero_mul, pow_zero, List.range_one, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  exact congrArg (fun a => [rcoefs N K a]) (pow_zero _)

end Consts

theorem spec_size_var (κ : ℕ) (env : String → ℕ) (x : String) :
    Size.eval κ env (.var x) = env x := rfl

theorem spec_size_one (κ : ℕ) (env : String → ℕ) : Size.eval κ env 1 = 1 := rfl

theorem spec_size_zero (κ : ℕ) (env : String → ℕ) : Size.eval κ env 0 = 0 := rfl

theorem spec_size_mul_var (κ : ℕ) (env : String → ℕ) (x y : String) :
    Size.eval κ env (.mul (.var x) (.var y)) = env x * env y := rfl

theorem spec_index_zero (κ : ℕ) (env : String → ℕ) :
    Index.eval κ env { base := 0, terms := [] } = 0 * env "N" := by
  simp [Index.eval]

theorem spec_index_var (κ : ℕ) (env : String → ℕ) (x : String) :
    Index.eval κ env { base := .var x, terms := [] } = env x := by
  simp [Index.eval, spec_size_var]

theorem spec_index_mul (κ : ℕ) (env : String → ℕ) (x y : String) :
    Index.eval κ env { base := .mul (.var x) (.var y), terms := [] } = env x * env y := by
  simp [Index.eval, spec_size_mul_var]

theorem spec_envD_oA0 (S κ : ℕ) : envG S κ "oA0" = oA0 (dims S κ) κ := by
  simp only [env_oA0, env_oa, env_oH, env_BC, env_J2, env_M4, env_C2, envD_K, envD_mb, envD_b,
    oA0, oa, oH, BC, J2, M4, C2]

theorem spec_envD_cc0 (S κ : ℕ) : envG S κ "cc0" = cc0 (dims S κ) κ := by
  simp only [env_cc0, env_cci, env_ccb, env_cca, env_ch, env_BC, env_J2, env_C2, env_CD, envD_K,
    envD_mb, envD_b, cc0, cci, ccb, cca, ch, BC, J2, C2, CD]

theorem spec_oA0_lt (D : Dims) (κ : ℕ) (a : Fin 2) (c : Col D.K) :
    oA0 D κ + ((a : ℕ) * C2 D + colIdx c) < nMPK D κ := by
  have h1 := mul_add_lt_mul a.isLt (colIdx_lt c)
  rw [show nMPK D κ = oA0 D κ + 4 * D.K + (κ * (16 * D.K ^ 3) + D.b * (16 * D.K ^ 3) + 2) by
    simp only [nMPK, oA0, oa, oH, BC, J2, M4, C2]; ring]
  simp only [C2] at h1 ⊢
  omega

theorem spec_cc0_lt (D : Dims) (κ : ℕ) (c : Col D.K) : cc0 D κ + colIdx c < nCT D κ := by
  have h1 := colIdx_lt c
  rw [show nCT D κ = cc0 D κ + 2 * D.K + 1 by
    simp only [nCT, cc0, cci, ccb, cca, ch, BC, J2, C2, CD]; ring]
  omega

theorem spec_colIdx_div (D : Dims) (c : Col D.K) : colIdx c / (2 * D.K) = 0 :=
  Nat.div_eq_of_lt (by simpa [C2] using colIdx_lt c)

theorem spec_colIdx_row (D : Dims) (c : Col D.K) : colIdx c % (2 * D.K) / D.K = c.1 := by
  rw [Nat.mod_eq_of_lt (by simpa [C2] using colIdx_lt c)]
  unfold colIdx
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ D.K_pos, Nat.div_eq_of_lt c.2.isLt, Nat.zero_add]

theorem spec_colIdx_col (D : Dims) (c : Col D.K) : colIdx c % D.K = c.2 := by
  unfold colIdx
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt c.2.isLt]

section ConstsRun

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (S κ : ℕ) (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))

include hc in
/-- **The constants of `decMid`**: `e10`, `e01`, `g1`, and `Acur = A₀`, `ccur = c₀`. -/
theorem spec_consts {s : Store} (hs : Fits (explutCircuit S) κ (envG S κ) s)
    (mpk : MPKt (dims S κ) κ) (k : Keyt (dims S κ)) (ct : CTt (dims S κ) κ)
    (hw : WordsAt (dims S κ) κ mpk k ct s)
    (hzero : ∀ r, rv (dims S κ).N (dims S κ).K s "zero" r = 0)
    (he10 : ∀ r, rv (dims S κ).N (dims S κ).K s "e10" r = 0)
    (he01 : ∀ r, rv (dims S κ).N (dims S κ).K s "e01" r = 0) :
    Good NF (fun s' => Fits (explutCircuit S) κ (envG S κ) s' ∧
        (∀ b, b ∉ writesAll decConsts → s'.lookup b = s.lookup b) ∧
        ConstAt (dims S κ) s' ∧ MatAt (dims S κ) s' "Acur" 0 mpk.A0 ∧
        ColAt (dims S κ) s' "ccur" 0 ct.c0)
      (Node.runAll (explutCircuit S) κ H decConsts (envG S κ) s) := by
  have hall : SafeAll (explutCircuit S) κ decConsts (envG S κ) := by simp only [decConsts]; sf_safe
  simp only [decConsts, SafeAll] at hall
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := hall
  have hK := (dims S κ).K_pos
  simp only [decConsts, Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  -- `one = 1`
  refine good_bind NF (spec_monoMul_ring (explutCircuit S) κ H NF hc (N := (dims S κ).N) (K := (dims S κ).K) hK h1 hs
    (by simp only [List.map_cons, List.map_nil, spec_size_var, spec_size_one, spec_size_zero,
      envD_N, envD_K]) (oz := 0) (by rw [spec_index_zero, envD_N]))
    fun s1 ⟨hs1, hk1, hv1, _⟩ => ?_
  have hone1 : rv (dims S κ).N (dims S κ).K s1 "one" 0 = 1 := hv1 0 Nat.one_pos
  -- `e10`
  refine good_bind NF (copy_ring (explutCircuit S) κ H NF h2 hs1 (N := (dims S κ).N) (K := (dims S κ).K) (n := 1) (os := 0) (od := 0)
    (by rw [spec_size_var, envD_N, Nat.one_mul]) (by rw [spec_index_zero, envD_N])
    (by rw [spec_index_zero, envD_N])) fun s2 ⟨hs2, hk2, hv2, ho2⟩ => ?_
  -- `e01`
  refine good_bind NF (copy_ring (explutCircuit S) κ H NF h3 hs2 (N := (dims S κ).N) (K := (dims S κ).K) (n := 1) (os := 0) (od := 1)
    (by rw [spec_size_var, envD_N, Nat.one_mul]) (by rw [spec_index_zero, envD_N])
    (by rw [spec_index_var, envD_N, Nat.one_mul])) fun s3 ⟨hs3, hk3, hv3, ho3⟩ => ?_
  have hone3 : rv (dims S κ).N (dims S κ).K s3 "one" 0 = 1 := by
    rw [rv_congr (hk3 _ (by decide)), rv_congr (hk2 _ (by decide)), hone1]
  have he10_3 : ∀ r, rv (dims S κ).N (dims S κ).K s3 "e10" r = if r = 0 then 1 else 0 := by
    intro r
    rw [rv_congr (hk3 _ (by decide))]
    split_ifs with hr
    · subst hr; rw [hv2 0 Nat.one_pos, hone1]
    · rw [ho2 r (Or.inr (by omega)), rv_congr (hk1 _ (by decide)), he10]
  have he01_3 : ∀ r, rv (dims S κ).N (dims S κ).K s3 "e01" r = if r = 1 then 1 else 0 := by
    intro r
    split_ifs with hr
    · subst hr; rw [hv3 0 Nat.one_pos, rv_congr (hk2 _ (by decide)), hone1]
    · rw [ho3 r (by omega), rv_congr (hk2 _ (by decide)), rv_congr (hk1 _ (by decide)), he01]
  -- `g1`
  refine good_bind NF (scaleG_ring (explutCircuit S) κ H NF hc (N := (dims S κ).N) (K := (dims S κ).K) hK h4 hs3 (mm := 1) (ox := 0) (oy := 0)
    (oz := 0)
    (by simp only [List.map_cons, List.map_nil, spec_size_var, spec_size_one, envD_N, envD_K])
    (by rw [spec_index_zero, envD_N]) (by rw [spec_index_zero, envD_N])
    (by rw [spec_index_zero, envD_N])) fun s4 ⟨hs4, hk4, hv4, _⟩ => ?_
  have hg4 : ColAt (dims S κ) s4 "g1" 0 (fun c => (setting (dims S κ)).G 1 c) := by
    intro c
    refine (hv4 (colIdx c) (by simpa [C2] using colIdx_lt c)).trans ?_
    simp only [Nat.zero_add, spec_colIdx_div, spec_colIdx_row, spec_colIdx_col, hone3, he01_3, G_eq]
    rcases c with ⟨r, i⟩
    fin_cases r <;> simp
  -- `Acur`
  refine good_bind NF (copy_ring (explutCircuit S) κ H NF h5 hs4 (N := (dims S κ).N) (K := (dims S κ).K) (n := 4 * (dims S κ).K)
    (os := oA0 (dims S κ) κ) (od := 0)
    (by rw [spec_size_mul_var, env_M4, envD_K, envD_N]) (by rw [spec_index_mul, spec_envD_oA0, envD_N])
    (by rw [spec_index_zero, envD_N])) fun s5 ⟨hs5, hk5, hv5, _⟩ => ?_
  -- `ccur`
  refine good_mono NF ?_ (copy_ring (explutCircuit S) κ H NF h6 hs5 (N := (dims S κ).N) (K := (dims S κ).K) (n := 2 * (dims S κ).K)
    (os := cc0 (dims S κ) κ) (od := 0)
    (by rw [spec_size_mul_var, env_C2, envD_K, envD_N]) (by rw [spec_index_mul, spec_envD_cc0, envD_N])
    (by rw [spec_index_zero, envD_N]))
  rintro s6 ⟨hs6, hk6, hv6, -⟩
  have hk : ∀ b, b ≠ "one" → b ≠ "e10" → b ≠ "e01" → b ≠ "g1" → b ≠ "Acur" → b ≠ "ccur" →
      s6.lookup b = s.lookup b := fun b n1 n2 n3 n4 n5 n6 => by
    rw [hk6 b n6, hk5 b n5, hk4 b n4, hk3 b n3, hk2 b n2, hk1 b n1]
  refine ⟨hs6, fun b hb => ?_, ⟨?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  · simp only [writesAll, writes, List.map_cons, List.map_nil, List.mem_append, List.mem_cons,
      List.not_mem_nil, or_false, not_or, List.append_nil] at hb
    exact hk b hb.1 hb.2.1 hb.2.2.1 hb.2.2.2.1 hb.2.2.2.2.1 hb.2.2.2.2.2
  · rw [rv_congr (hk6 _ (by decide)), rv_congr (hk5 _ (by decide)), rv_congr (hk4 _ (by decide)),
      he10_3]; rfl
  · rw [rv_congr (hk6 _ (by decide)), rv_congr (hk5 _ (by decide)), rv_congr (hk4 _ (by decide)),
      he10_3]; rfl
  · rw [rv_congr (hk6 _ (by decide)), rv_congr (hk5 _ (by decide)), rv_congr (hk4 _ (by decide)),
      he01_3]; rfl
  · rw [rv_congr (hk6 _ (by decide)), rv_congr (hk5 _ (by decide)), rv_congr (hk4 _ (by decide)),
      he01_3]; rfl
  · intro c
    rw [rv_congr (hk6 _ (by decide)), rv_congr (hk5 _ (by decide)), hg4 c]
  · intro p _
    rw [rv_congr (hk _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)),
      hzero]
  · intro a c
    have hr : (a : ℕ) * C2 (dims S κ) + colIdx c < 4 * (dims S κ).K := by
      have := mul_add_lt_mul a.isLt (colIdx_lt c); simp only [C2] at this ⊢; omega
    rw [rv_congr (hk6 _ (by decide)), hv5 _ hr, rv_congr (hk4 _ (by decide)),
      rv_congr (hk3 _ (by decide)), rv_congr (hk2 _ (by decide)), rv_congr (hk1 _ (by decide)),
      hw.1 _ (spec_oA0_lt _ _ a c), ← Nat.add_assoc, getD_mpkList_A0]
  · intro c
    rw [hv6 _ (by simpa [C2] using colIdx_lt c), rv_congr (hk5 _ (by decide)),
      rv_congr (hk4 _ (by decide)), rv_congr (hk3 _ (by decide)), rv_congr (hk2 _ (by decide)),
      rv_congr (hk1 _ (by decide)), hw.2.2 _ (spec_cc0_lt _ _ c), getD_ctList_c0]

end ConstsRun

/-! ### Frames -/

theorem spec_wordsAt_congr {D : Dims} {κ : ℕ} {mpk : MPKt D κ} {k : Keyt D} {ct : CTt D κ}
    {s s' : Store} (h1 : s'.lookup "mpk" = s.lookup "mpk") (h2 : s'.lookup "key" = s.lookup "key")
    (h3 : s'.lookup "ct" = s.lookup "ct") (hw : WordsAt D κ mpk k ct s) : WordsAt D κ mpk k ct s' :=
  ⟨fun p hp => (rv_congr h1 p).trans (hw.1 p hp), fun p hp => (rv_congr h2 p).trans (hw.2.1 p hp),
    fun p hp => (rv_congr h3 p).trans (hw.2.2 p hp)⟩

theorem spec_tabAt_congr {κ W : ℕ} {L : ℕ → ℕ → ℕ} {s s' : Store}
    (h1 : s'.lookup "tab" = s.lookup "tab") (h2 : s'.lookup "mode" = s.lookup "mode")
    (ht : TabAt κ W L s) : TabAt κ W L s' := by
  obtain ⟨ta, mo, h3, h4, h5, h6⟩ := ht
  exact ⟨ta, mo, h1.trans h3, h2.trans h4, h5, h6⟩

theorem spec_constAt_congr {D : Dims} {s s' : Store} (h1 : s'.lookup "e10" = s.lookup "e10")
    (h2 : s'.lookup "e01" = s.lookup "e01") (h3 : s'.lookup "g1" = s.lookup "g1")
    (h4 : s'.lookup "zero" = s.lookup "zero") (hc : ConstAt D s) : ConstAt D s' := by
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := hc
  exact ⟨(rv_congr h1 _).trans c1, (rv_congr h1 _).trans c2, (rv_congr h2 _).trans c3,
    (rv_congr h2 _).trans c4, fun c => (rv_congr h3 _).trans (c5 c),
    fun p hp => (rv_congr h4 _).trans (c6 p hp)⟩

theorem spec_dec_list : decHead ++ decMid ++ decEnd =
    (decHead ++ [decPack]) ++ (decConsts ++ ([.loop "i" .kappa evalBody] ++
      ((finalLoop :: decTail) ++ decEnd))) := by
  rw [decMid_eq]; simp

theorem spec_runAll_single {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m]
    [LawfulFailure m] (impl : Implementation) (κ : ℕ) (H : Handler m) (n : Node)
    (env : String → ℕ) (s : Store) :
    Node.runAll impl κ H [n] env s = Node.run impl κ H n env s := by
  rw [Node.runAll_cons]
  simp only [Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]

/-! ### The body of `dec` -/

section Body

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))

include hc in
/-- **The body of `dec` on a well-formed input** ends with `dout` the framed decryption. -/
theorem spec_dec_body_good (hH : HeadSpec) (hE : ∀ κ, EvalLoopSpec Sw κ)
    (hT : ∀ κ, TailSpec Sw κ) (t : ℕ) (mpk : MPKt (Dk (t + 1)) (t + 1)) (k : Keyt (Dk (t + 1)))
    (F : Growing.Program Sw (t + 1)) (ct : CTt (Dk (t + 1)) (t + 1)) {s0 : Store}
    (hs0 : Fits (explutCircuit Sw) (t + 1) (envG Sw (t + 1)) s0)
    (hdin : s0.lookup "din" = some (chunks (envG Sw (t + 1) "Din") 1
      (encodeTuple [given (t + 1), skWord (Dk (t + 1)) mpk k,
        Growing.tableWord Growing.width_pos (t + 1) F, ctWord (Dk (t + 1)) ct])).toArray)
    (hdlen : s0.lookup "dlen" = some #[min (encodeTuple [given (t + 1), skWord (Dk (t + 1)) mpk k,
        Growing.tableWord Growing.width_pos (t + 1) F, ctWord (Dk (t + 1)) ct]).length
        (envG Sw (t + 1) "Din" * 1) % 2 ^ envG Sw (t + 1) "Wl"])
    (hz : ∀ b ∈ ["zero", "acc", "e10", "e01"], ∀ r,
      rv (dims Sw (t + 1)).N (dims Sw (t + 1)).K s0 b r = 0) :
    Good NF (fun s' => s'.lookup "dout" = some #[1, (decrypt (decodeBit (Dk (t + 1)).N_pos)
        (helperMap (Dk (t + 1))) mpk
        (Predicate.bp Growing.width_pos (F : LayeredProgram (Symbol w8) Sw t)) k ct).toNat, 0])
      (Node.run (explutCircuit Sw) (t + 1) H (.seq (decHead ++ decMid ++ decEnd))
        (envG Sw (t + 1)) s0) := by
  rw [Node.run_seq, spec_dec_list, Node.runAll_append _ _ _ (decHead ++ [decPack])]
  -- the head
  refine good_bind NF (hH H NF hc t mpk k F ct s0 hs0 hdin hdlen)
    fun s1 ⟨hs1, hv1, hw1, ht1, hk1⟩ => ?_
  have hz1 : ∀ b ∈ ["zero", "acc", "e10", "e01"], ∀ r,
      rv (dims Sw (t + 1)).N (dims Sw (t + 1)).K s1 b r = 0 := fun b hb r =>
    (rv_congr (hk1 b hb) r).trans (hz b hb r)
  -- the constants
  rw [Node.runAll_append _ _ _ decConsts]
  refine good_bind NF (spec_consts Sw (t + 1) H NF hc hs1 mpk k ct hw1
    (hz1 "zero" (by simp)) (hz1 "e10" (by simp)) (hz1 "e01" (by simp)))
    fun s2 ⟨hs2, hk2, hc2, hA2, hc02⟩ => ?_
  have hk2' : ∀ b ∈ ["mpk", "key", "ct", "tab", "mode", "vok", "acc"],
      s2.lookup b = s1.lookup b := fun b hb => hk2 b (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have hw2 := spec_wordsAt_congr (hk2' "mpk" (by simp)) (hk2' "key" (by simp))
    (hk2' "ct" (by simp)) hw1
  have ht2 := spec_tabAt_congr (hk2' "tab" (by simp)) (hk2' "mode" (by simp)) ht1
  -- the evaluation loop
  rw [Node.runAll_append _ _ _ [Node.loop "i" .kappa evalBody], spec_runAll_single]
  have hT1 : (Predicate.bp Growing.width_pos (F : LayeredProgram (Symbol w8) Sw t)).T = t + 1 := rfl
  have hread : ∀ i (h : i < t + 1),
      (Predicate.bp Growing.width_pos (F : LayeredProgram (Symbol w8) Sw t)).read i = ⟨i, h⟩ :=
    fun i h => Fin.ext (Nat.mod_eq_of_lt h)
  refine good_bind NF (hE (t + 1) H NF hc mpk k ct _ hT1 hread s2 hs2 hw2 ht2 hc2 hA2 hc02)
    fun s3 ⟨hs3, hk3, hA3, hc3⟩ => ?_
  have hk3' : ∀ b ∈ ["mpk", "key", "ct", "e10", "e01", "g1", "zero", "acc", "vok"],
      s3.lookup b = s2.lookup b := fun b hb => hk3 b (by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide)
  have hw3 := spec_wordsAt_congr (hk3' "mpk" (by simp)) (hk3' "key" (by simp))
    (hk3' "ct" (by simp)) hw2
  have hc3' := spec_constAt_congr (hk3' "e10" (by simp)) (hk3' "e01" (by simp))
    (hk3' "g1" (by simp)) (hk3' "zero" (by simp)) hc2
  have hacc3 : rv (dims Sw (t + 1)).N (dims Sw (t + 1)).K s3 "acc" 0 = 0 := by
    rw [rv_congr (hk3' "acc" (by simp)), rv_congr (hk2' "acc" (by simp))]
    exact hz1 "acc" (by simp) 0
  -- the tail
  rw [Node.runAll_append _ _ _ (finalLoop :: decTail)]
  refine good_bind NF (hT (t + 1) H NF hc mpk k ct _ s3 hs3 hw3 hc3' hacc3 hA3 hc3)
    fun s4 ⟨hs4, hk4, hmu4⟩ => ?_
  have hv4 : s4.lookup "vok" = some #[1] := by
    rw [hk4 "vok" (by decide), hk3' "vok" (by simp), hk2' "vok" (by simp), hv1]
  exact spec_dec_end_good Sw (t + 1) H NF hc hs4 _ hv4 hmu4

end Body

/-! ### The program -/

theorem spec_init_rv (S κ : ℕ) (x1 x2 : Array ℕ) (N K : ℕ) {b : String} (hb1 : b ≠ "din")
    (hb2 : b ≠ "dlen") {bf : Buffer} (hbf : (explutCircuit S).buffer? b = some bf) (r : ℕ) :
    rv N K ((explutCircuit S).initStore κ ["din", "dlen"] [x1, x2]) b r = 0 :=
  spec_rv_replicate ((initStore_two_lookup S κ x1 x2 hb1 hb2).trans (by rw [hbf]; rfl)) r

theorem spec_init_zero (S κ : ℕ) (x1 x2 : Array ℕ) (N K : ℕ) :
    ∀ b ∈ ["zero", "acc", "e10", "e01"], ∀ r,
      rv N K ((explutCircuit S).initStore κ ["din", "dlen"] [x1, x2]) b r = 0 := by
  intro b hb r
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl
  · exact spec_init_rv S κ x1 x2 N K (by decide) (by decide) (bufsf_zero S) r
  · exact spec_init_rv S κ x1 x2 N K (by decide) (by decide) (bufsf_acc S) r
  · exact spec_init_rv S κ x1 x2 N K (by decide) (by decide) (bufsf_e10 S) r
  · exact spec_init_rv S κ x1 x2 N K (by decide) (by decide) (bufsf_e01 S) r

/-- **`DecSpec` from the parts.** -/
theorem spec_decSpec_of (hH : HeadSpec) (hE : ∀ κ, EvalLoopSpec Sw κ) (hT : ∀ κ, TailSpec Sw κ) :
    DecSpec := by
  intro t mpk k F ct
  generalize hx : encodeTuple [given (t + 1), skWord (Dk (t + 1)) mpk k,
    Growing.tableWord Growing.width_pos (t + 1) F, ctWord (Dk (t + 1)) ct] = x
  generalize hv : decrypt (decodeBit (Dk (t + 1)).N_pos) (helperMap (Dk (t + 1))) mpk
    (Predicate.bp Growing.width_pos (F : LayeredProgram (Symbol w8) Sw t)) k ct = v
  obtain ⟨a, halg, hin, hout, hbody⟩ := algorithm?_dec Sw
  have hw : Program.wordIn (Program.shapes (explutCircuit Sw) (t + 1) a.inputs) x =
      [chunks (envG Sw (t + 1) "Din") 1 x,
        [min x.length (envG Sw (t + 1) "Din" * 1) % 2 ^ envG Sw (t + 1) "Wl"]] := by
    rw [hin, shapes_dec, wordIn_two]
  have hfit : (explutCircuit Sw).inputsFit (t + 1) a.inputs
      ((Program.wordIn (Program.shapes (explutCircuit Sw) (t + 1) a.inputs) x).map
        List.toArray) = true := by
    rw [hw, hin]
    simp only [Implementation.inputsFit, List.map_cons, List.map_nil, List.zip_cons_cons,
      List.zip_nil_left, List.all_cons, List.all_nil, bufsf_din, bufsf_dlen, Bool.and_true]
    simp only [List.size_toArray, length_chunks, List.toList_toArray, Size.eval, beq_self_eq_true,
      Bool.true_and, all_chunks, List.length_singleton, List.all_cons, List.all_nil, Bool.and_true,
      decide_eq_true_eq]
    rw [Bool.and_eq_true]
    exact ⟨all_chunks _ _ _, decide_eq_true (Nat.mod_lt _ (Nat.two_pow_pos _))⟩
  change (⟨explutCircuit Sw, "dec", t + 1⟩ : Program).run x = _
  rw [program_run_eq_pure (κ := t + 1) halg x
    (by rw [Ports.length_wordIn', Program.shapes, List.length_map]) hfit [#[1, v.toNat, 0]]]
  · rw [hout]; cases v <;> rfl
  rw [hbody, hw, hin]
  simp only [List.map_cons, List.map_nil]
  have hs0 := fits_initStore (explutCircuit Sw) (t + 1) _ _ hfit
  rw [hw, hin] at hs0
  simp only [List.map_cons, List.map_nil] at hs0
  subst hx
  refine good_mono _ (fun s h => ?_) (spec_dec_body_good Program.handler (nfOpt 0) nfOpt_coins
    hH hE hT t mpk k F ct hs0
    (initStore_two_fst Sw (t + 1) _ _ (by decide) (by rw [bufsf_din]; rfl))
    (initStore_two_snd Sw (t + 1) _ _ (by rw [bufsf_dlen]; rfl))
    (spec_init_zero Sw (t + 1) _ _ _ _))
  rw [hout, ← hv]
  simp [Store.get, h]

end AdvancedCryptography.ExpLUT.Arch

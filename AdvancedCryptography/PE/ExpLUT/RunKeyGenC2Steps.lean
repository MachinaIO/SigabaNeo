import PE.ExpLUT.RunKeyGenC2Math

/-!
# The run of the loop of `keyMidC2`

* `call_full`, `call_patch`: a call with one output, as a function written over a buffer;
* `body1_step`: one round of the loop;
* `run_loop1`: after the loop, `key` holds `p + X z`.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGC2

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim AdvancedCryptography.ExpLUT.Arch

section Calls

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (impl : Implementation) (κ : ℕ) (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))

include hc in
/-- A call writing a whole buffer. -/
theorem call_full {op : Op} {ps : List Size} {ins : List Ref} {out : Ref} {env : String → ℕ}
    {s : Store} (hsafe : Safe impl κ (.call op ps ins [out]) env) (hs : Fits impl κ env s)
    {N K n : ℕ} {g : ℕ → RR N K} (hsz : ∃ a, s.lookup out.buf = some a ∧ a.size = n * N)
    (hidx : out.idx.eval κ env = 0)
    (hY : ∀ cs, op.component.meaning (ps.map (·.eval κ env))
          ((op.component.inputs.zip ins).map fun q => rdRef κ s env q.2
            (q.1.count.eval 0 (op.component.env (ps.map (·.eval κ env))))) cs = [rlist N K n g]) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ≠ out.buf → s'.lookup c = s.lookup c) ∧
      HasR N K s' out.buf n g) (Node.run impl κ H (.call op ps ins [out]) env s) := by
  obtain ⟨a, ha, hz⟩ := hsz
  refine good_mono NF ?_ (call1_vals impl κ H NF hc hsafe hs (Y := rlist N K n g) fun cs => hY cs)
  rintro s' ⟨hs', hk, hw⟩
  refine ⟨hs', hk, hasR_full ha hz fun a' ha' => ?_⟩
  rw [hw a' ha', hidx]

include hc in
/-- A call writing a part of a buffer. -/
theorem call_patch {op : Op} {ps : List Size} {ins : List Ref} {out : Ref} {env : String → ℕ}
    {s : Store} (hsafe : Safe impl κ (.call op ps ins [out]) env) (hs : Fits impl κ env s)
    {N K n o k : ℕ} {f g : ℕ → RR N K} (h0 : HasR N K s out.buf n f)
    (hidx : out.idx.eval κ env = o * N) (hok : o + k ≤ n)
    (hY : ∀ cs, op.component.meaning (ps.map (·.eval κ env))
          ((op.component.inputs.zip ins).map fun q => rdRef κ s env q.2
            (q.1.count.eval 0 (op.component.env (ps.map (·.eval κ env))))) cs = [rlist N K k g]) :
    Good NF (fun s' => Fits impl κ env s' ∧ (∀ c, c ≠ out.buf → s'.lookup c = s.lookup c) ∧
      HasR N K s' out.buf n (patch f o k g)) (Node.run impl κ H (.call op ps ins [out]) env s) := by
  refine good_mono NF ?_ (call1_vals impl κ H NF hc hsafe hs (Y := rlist N K k g) fun cs => hY cs)
  rintro s' ⟨hs', hk, hw⟩
  refine ⟨hs', hk, hasR_wr h0 (fun a ha => ?_) hok⟩
  rw [hw a ha, hidx]

end Calls

theorem hasR_frame {N K : ℕ} {s s' : Store} {b : String} {n : ℕ} {f : ℕ → RR N K}
    (h : HasR N K s b n f) (he : s'.lookup b = s.lookup b) : HasR N K s' b n f := by
  unfold HasR at *; rw [he, h]

theorem size_of_hasR {N K : ℕ} {s : Store} {b : String} {n : ℕ} {f : ℕ → RR N K}
    (h : HasR N K s b n f) : ∃ a, s.lookup b = some a ∧ a.size = n * N :=
  ⟨_, h, by simp⟩

theorem blk_le {k n : ℕ} (hk : k < n) (B : ℕ) : k * B + B ≤ n * B :=
  calc k * B + B = (k + 1) * B := by ring
    _ ≤ n * B := Nat.mul_le_mul_right B hk

/-- `gk_step` on a buffer (stated over abstract dimensions, to keep the ring types apart from
the concrete ones). -/
theorem hasR_gk_step (D : Dims) (T : Matrix (Wb D) (Fin (setting D).τ) (Rg D))
    (z : Samplers.ZI D → Rg D) (p : Keyt D) {k : ℕ} (hk : k < 2 ^ D.b)
    (sB : ℕ → RR D.N D.K)
    (hsB : ∀ w < D.mb, sB w = ∑ c ∈ Finset.range D.K,
      sigmaE D.N D.K (2 ^ D.b) k (trF D T (w * D.K + c)) * zF D z (k * D.K + c))
    {s : Store} {b : String} {n : ℕ}
    (h : HasR D.N D.K s b n (patch (Gz D T z p k) (k * (D.mb + D.K)) D.mb
      (fun w => Gz D T z p k (k * (D.mb + D.K) + w) + sB w))) :
    HasR D.N D.K s b n (Gk D (kOf D T z p) p (k + 1)) :=
  hasR_congr h fun r _ => gk_step D T z p hk sB hsB r

/-- The key buffer after the first node of a round (over abstract dimensions). -/
theorem hasR_gz (D : Dims) (T : Matrix (Wb D) (Fin (setting D).τ) (Rg D))
    (z : Samplers.ZI D → Rg D) (p : Keyt D) (k : ℕ) {s : Store} {b : String} {n : ℕ}
    (h : HasR D.N D.K s b n (patch (Gk D (kOf D T z p) p k) (k * (D.mb + D.K) + D.mb) D.K
      (fun c => Gk D (kOf D T z p) p k (k * (D.mb + D.K) + D.mb + c) + zF D z (k * D.K + c)))) :
    HasR D.N D.K s b n (Gz D T z p k) := h

/-! ### The loop -/

section Loop1

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (S κ : ℕ) (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n))
variable (msk : MSKt (dims S κ) κ) (F : BP (Pos κ)) (p : Keyt (dims S κ))

/-- The invariant of the loop after `k` rounds, from the store `s0`. -/
def I1 (s0 : Store) (k : ℕ) (s : Store) : Prop :=
  Fits (explutCircuit S) κ (envG S κ) s ∧
  (∀ c, c ≠ "key" → c ≠ "sT" → c ≠ "sB" → s.lookup c = s0.lookup c) ∧
  HasR (dims S κ).N (dims S κ).K s "key" (envG S κ "KC")
    (Gk (dims S κ) (kOf (dims S κ) msk.T (zOf S κ msk F p) p) p k) ∧
  (∃ g, HasR (dims S κ).N (dims S κ).K s "sB" (envG S κ "BC") g) ∧
  (∃ g, HasR (dims S κ).N (dims S κ).K s "sT" (envG S κ "Tn") g)

include hc in
/-- **One round of the loop.** -/
theorem body1_step (s0 : Store)
    (htr : HasR (dims S κ).N (dims S κ).K s0 "tr" (envG S κ "Tn") (trF (dims S κ) msk.T))
    (hzk : HasR (dims S κ).N (dims S κ).K s0 "zk" (envG S κ "W" * envG S κ "K")
      (zF (dims S κ) (zOf S κ msk F p)))
    (hsafe : Safe (explutCircuit S) κ (.loop "i" "W" body1) (envG S κ))
    (k : ℕ) (hk : k < envG S κ "W") (s : Store) (hI : I1 S κ msk F p s0 k s) :
    Good NF (I1 S κ msk F p s0 (k + 1))
      (Node.run (explutCircuit S) κ H body1 (bindVar (envG S κ) "i" k) s) := by
  obtain ⟨hfit, hfr, hkey, ⟨gB, hB⟩, ⟨gT, hT⟩⟩ := hI
  have hsb : Safe (explutCircuit S) κ body1 (bindVar (envG S κ) "i" k) := hsafe.2 k hk
  obtain ⟨hs1, hs2, hs3, hs4, -⟩ := hsb
  have hN := envD_N S κ
  have hK := envD_K S κ
  have hmb := envD_mb S κ
  have hW := envD_W S κ
  have hBC := hBC S κ
  have hTn := hTn S κ
  have hKC := hKC S κ
  rw [hW] at hk
  have htr' := hasR_frame htr (hfr "tr" (by decide) (by decide) (by decide))
  have hzk' := hasR_frame hzk (hfr "zk" (by decide) (by decide) (by decide))
  rw [hTn] at htr' hT
  rw [hW, hK] at hzk'
  rw [hBC] at hB
  rw [hKC] at hkey
  have hbk := blk_le hk ((dims S κ).mb + (dims S κ).K)
  have hbz := blk_le hk (dims S κ).K
  have hfit' := (fits_bindVar (explutCircuit S) κ k (noBufVar_i S) s).mpr hfit
  have e1 : ({ base := (.mul "mb" "N"), terms := [("i", (.mul "BC" "N"))] } : Index).eval κ
      (bindVar (envG S κ) "i" k) = (k * ((dims S κ).mb + (dims S κ).K) + (dims S κ).mb) * (dims S κ).N := by
    simp only [Index.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Size.eval, bindVar]
    simp (config := {decide := true}) only [ite_true, ite_false, hN, hmb, hBC]
    ring
  have e2 : ({ base := 0, terms := [("i", (.mul "K" "N"))] } : Index).eval κ
      (bindVar (envG S κ) "i" k) = (k * (dims S κ).K) * (dims S κ).N := by
    simp only [Index.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Size.eval, bindVar]
    simp (config := {decide := true}) only [ite_true, ite_false, hN, hK]
    ring
  have hK0 := (dims S κ).K_pos
  rw [body1, Node.run_seq]
  simp only [Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
  refine good_bind NF (call_patch (explutCircuit S) κ H NF hc hs1 hfit' hkey e1 (k := (dims S κ).K)
    (by omega) (g := fun c =>
      Gk (dims S κ) (kOf (dims S κ) msk.T (zOf S κ msk F p) p) p k
          (k * ((dims S κ).mb + (dims S κ).K) + (dims S κ).mb + c) +
        zF (dims S κ) (zOf S κ msk F p) (k * (dims S κ).K + c)) fun cs => ?_)
    fun s1 ⟨hf1, hk1, hkey1'⟩ => ?_
  · simp only [List.map_cons, List.map_nil, Size.eval, bindVar]
    simp (config := {decide := true}) only [ite_false, hN, hK]
    show RAdd.meaning _ ((RAdd.inputs.zip _).map _) cs = _
    rw [reads_RAdd, rdRef_hasR hkey e1 (by omega), rdRef_hasR hzk' e2 hbz, meaning_RAdd hK0]
  have hkey1 := hasR_gz (dims S κ) msk.T (zOf S κ msk F p) p k (b := "key") hkey1'
  have htr1 := hasR_frame htr' (hk1 "tr" (by decide))
  have hf1' := hf1
  refine good_bind NF (call_full (explutCircuit S) κ H NF hc hs2 hf1 (size_of_hasR
    (hasR_frame hT (hk1 "sT" (by decide)))) (by simp [Index.eval])
    (g := fun r => sigmaE (dims S κ).N (dims S κ).K (2 ^ (dims S κ).b) k (trF (dims S κ) msk.T r))
    fun cs => ?_) fun s2 ⟨hf2, hk2, hsT2⟩ => ?_
  · simp only [List.map_cons, List.map_nil, Size.eval, bindVar]
    simp (config := {decide := true}) only [ite_true, ite_false, hTn, hN, hK, hW]
    show Aut.meaning _ ((Aut.inputs.zip _).map _) cs = _
    rw [reads_Aut, rdRef_hasR (o := 0) htr1 (by simp [Index.eval]) (by omega), meaning_Aut hK0]
    simp [expOf]
  have hzk2 := hasR_frame hzk' ((hk2 "zk" (by decide)).trans (hk1 "zk" (by decide)))
  have hB2 := hasR_frame hB ((hk2 "sB" (by decide)).trans (hk1 "sB" (by decide)))
  refine good_bind NF (call_patch (explutCircuit S) κ H NF hc hs3 hf2 hB2 (o := 0) (k := (dims S κ).mb * 1)
    (by simp [Index.eval]) (by omega)
    (g := fun w => ∑ c ∈ Finset.range (dims S κ).K, sigmaE (dims S κ).N (dims S κ).K (2 ^ (dims S κ).b) k
      (trF (dims S κ) msk.T (w * (dims S κ).K + c)) * zF (dims S κ) (zOf S κ msk F p) (k * (dims S κ).K + c))
    fun cs => ?_) fun s3 ⟨hf3, hk3, hsB3⟩ => ?_
  · simp only [List.map_cons, List.map_nil, Size.eval, bindVar]
    simp (config := {decide := true}) only [ite_false, hN, hK, hmb]
    show MatMulT.meaning _ ((MatMulT.inputs.zip _).map _) cs = _
    rw [reads_MatMulT, rdRef_hasR (o := 0) hsT2 (by simp [Index.eval]) (by omega),
      rdRef_hasR hzk2 e2 (by simpa using hbz), meaning_MatMulT hK0]
    simp only [Nat.div_one, Nat.mod_one, Nat.zero_mul, Nat.zero_add]
  have hkey3 := hasR_frame hkey1 ((hk3 "key" (by decide)).trans (hk2 "key" (by decide)))
  have e4 : ({ base := 0, terms := [("i", (.mul "BC" "N"))] } : Index).eval κ
      (bindVar (envG S κ) "i" k) = (k * ((dims S κ).mb + (dims S κ).K)) * (dims S κ).N := by
    simp only [Index.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Size.eval, bindVar]
    simp (config := {decide := true}) only [ite_true, ite_false, hN, hBC]
    ring
  refine good_mono NF ?_ (call_patch (explutCircuit S) κ H NF hc hs4 hf3 hkey3 e4 (k := (dims S κ).mb)
    (by omega) (g := fun w =>
      Gz (dims S κ) msk.T (zOf S κ msk F p) p k (k * ((dims S κ).mb + (dims S κ).K) + w) +
      patch gB 0 ((dims S κ).mb * 1) (fun w => ∑ c ∈ Finset.range (dims S κ).K,
        sigmaE (dims S κ).N (dims S κ).K (2 ^ (dims S κ).b) k
          (trF (dims S κ) msk.T (w * (dims S κ).K + c)) * zF (dims S κ) (zOf S κ msk F p)
            (k * (dims S κ).K + c)) (0 + w)) fun cs => ?_)
  · rintro s4 ⟨hf4, hk4, hkey4⟩
    refine ⟨(fits_bindVar (explutCircuit S) κ k (noBufVar_i S) s4).mp hf4, fun c h1 h2 h3 => ?_, ?_,
      ⟨_, by rw [hBC]; exact hasR_frame hsB3 (hk4 "sB" (by decide))⟩,
      ⟨_, by rw [hTn]; exact hasR_frame hsT2 ((hk4 "sT" (by decide)).trans (hk3 "sT" (by decide)))⟩⟩
    · rw [hk4 c h1, hk3 c h3, hk2 c h2, hk1 c h1, hfr c h1 h2 h3]
    · rw [hKC]
      refine hasR_gk_step (dims S κ) msk.T (zOf S κ msk F p) p hk
        (fun w => patch gB 0 ((dims S κ).mb * 1) (fun w => ∑ c ∈ Finset.range (dims S κ).K,
          sigmaE (dims S κ).N (dims S κ).K (2 ^ (dims S κ).b) k
            (trF (dims S κ) msk.T (w * (dims S κ).K + c)) * zF (dims S κ) (zOf S κ msk F p)
              (k * (dims S κ).K + c)) (0 + w)) (fun w hw => ?_) hkey4
      rw [patch_in _ _ (Nat.zero_le _) (by omega), Nat.sub_zero, Nat.zero_add]
  · simp only [List.map_cons, List.map_nil, Size.eval, bindVar]
    simp (config := {decide := true}) only [ite_false, hN, hK, hmb]
    show RAdd.meaning _ ((RAdd.inputs.zip _).map _) cs = _
    rw [reads_RAdd, rdRef_hasR hkey3 e4 (by omega),
      rdRef_hasR (o := 0) hsB3 (by simp [Index.eval]) (by omega), meaning_RAdd hK0]

include hc in
/-- **The loop**: `key` holds `p + X z`. -/
theorem run_loop1 (s0 : Store) (hpre : PreC2 S κ msk F p s0) :
    Good NF (fun s => Fits (explutCircuit S) κ (envG S κ) s ∧
        (∀ c, c ≠ "key" → c ≠ "sT" → c ≠ "sB" → s.lookup c = s0.lookup c) ∧
        HasR (dims S κ).N (dims S κ).K s "key" (envG S κ "KC")
          (keyF (dims S κ) (keyOut S κ msk F p)))
      (Node.run (explutCircuit S) κ H (.loop "i" "W" body1) (envG S κ) s0) := by
  obtain ⟨hfit, -, htr, hkey, hzk, hsB, hsT⟩ := hpre
  have hsafe : Safe (explutCircuit S) κ (.loop "i" "W" body1) (envG S κ) := by
    have := safe_C2 S κ
    rw [keyMidC2_eq] at this
    exact this.1
  refine good_mono NF ?_ (good_loop (explutCircuit S) κ H NF (I1 S κ msk F p s0)
    (fun k hk s hs => body1_step S κ H NF hc msk F p s0 htr hzk hsafe k hk s hs)
    ⟨hfit, fun _ _ _ _ => rfl, hasR_gk_zero (dims S κ) hkey, hsB, hsT⟩)
  rintro s ⟨h1, h2, h3, -, -⟩
  refine ⟨h1, h2, ?_⟩
  have e : (Size.var "W").eval κ (envG S κ) = 2 ^ (dims S κ).b := envD_W S κ
  rw [e] at h3
  rw [keyOut_eq]
  exact hasR_gk_last (dims S κ) msk.T (zOf S κ msk F p) p h3

end Loop1

end AdvancedCryptography.ExpLUT.Arch.KGC2

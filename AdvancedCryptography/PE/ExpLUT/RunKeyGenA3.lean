import PE.ExpLUT.RunKeyGenA2

/-!
# Part A of `keyGen`: the nodes

One lemma per node of `keyMidA`, for an environment that agrees with the dimensions (`EnvA`): the
buffer it writes, as a function, and the store elsewhere unchanged.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGA

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Matrix
open AdvancedCryptography.ExpLUT.Arch

/-! ### Environments -/

/-- The sizes of an environment, in terms of the dimensions. -/
structure EnvA (D : Dims) (κ : ℕ) (env : String → ℕ) : Prop where
  N : env "N" = D.N
  K : env "K" = D.K
  C2 : env "C2" = 2 * D.K
  M4 : env "M4" = 4 * D.K
  G4 : env "G4" = 4 * D.K * D.K
  AD : env "AD" = 16 * D.K ^ 3
  W : env "W" = 2 ^ D.b
  b : env "b" = D.b
  oA0 : env "oA0" = oA0' D κ
  oAin : env "oAin" = oAin' D κ
  oAaut : env "oAaut" = oAaut' D κ
  oH : env "oH" = oH' D
  P : env "P" = oAaut' D κ + D.b * (16 * D.K ^ 3) + 2

theorem envA_bind {D : Dims} {κ : ℕ} {env : String → ℕ} (h : EnvA D κ env) {x : String}
    (hx : x = "i" ∨ x = "t" ∨ x = "j") (k : ℕ) : EnvA D κ (bindVar env x k) := by
  have e : ∀ y, y ≠ "i" → y ≠ "t" → y ≠ "j" → bindVar env x k y = env y := by
    intro y h1 h2 h3
    unfold bindVar
    rw [if_neg]
    rcases hx with rfl | rfl | rfl <;> assumption
  exact ⟨(e _ (by decide) (by decide) (by decide)).trans h.N,
    (e _ (by decide) (by decide) (by decide)).trans h.K,
    (e _ (by decide) (by decide) (by decide)).trans h.C2,
    (e _ (by decide) (by decide) (by decide)).trans h.M4,
    (e _ (by decide) (by decide) (by decide)).trans h.G4,
    (e _ (by decide) (by decide) (by decide)).trans h.AD,
    (e _ (by decide) (by decide) (by decide)).trans h.W,
    (e _ (by decide) (by decide) (by decide)).trans h.b,
    (e _ (by decide) (by decide) (by decide)).trans h.oA0,
    (e _ (by decide) (by decide) (by decide)).trans h.oAin,
    (e _ (by decide) (by decide) (by decide)).trans h.oAaut,
    (e _ (by decide) (by decide) (by decide)).trans h.oH,
    (e _ (by decide) (by decide) (by decide)).trans h.P⟩

theorem envA_base (S κ : ℕ) : EnvA (dims S κ) κ (envG S κ) := by
  have hBC := env_BC S κ
  have hK := envD_K S κ
  have hmb := envD_mb S κ
  have hb := envD_b S κ
  have hC2 := env_C2 S κ
  have hM4 := env_M4 S κ
  have hAD := env_AD S κ
  have hJ2 := env_J2 S κ
  have hoH := env_oH S κ
  have hoa := env_oa S κ
  have hoA0 := env_oA0 S κ
  have hoAin := env_oAin S κ
  have hoAaut := env_oAaut S κ
  have hod := env_od S κ
  have hP := env_P S κ
  refine ⟨envD_N S κ, hK, by rw [hC2, hK], by rw [hM4, hK], by rw [env_G4, hK],
    by rw [hAD, hK]; ring, envD_W S κ, hb, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hoA0, hoa, hoH, hBC, hJ2, hM4, hC2, hK, hmb, hb]; simp only [oA0', oH']
  · rw [hoAin, hoA0, hoa, hoH, hBC, hJ2, hM4, hC2, hK, hmb, hb]; simp only [oAin', oA0', oH']
  · rw [hoAaut, hoAin, hoA0, hoa, hoH, hBC, hJ2, hM4, hC2, hAD, hK, hmb, hb]
    simp only [oAaut', oAin', oA0', oH']; ring
  · rw [hoH, hBC, hK, hmb]; rfl
  · rw [hP, hod, hoAaut, hoAin, hoA0, hoa, hoH, hBC, hJ2, hM4, hC2, hAD, hK, hmb, hb]
    simp only [oAaut', oAin', oA0', oH']; ring

theorem idx_nil (κ : ℕ) (env : String → ℕ) (b : Size) :
    ({ base := b, terms := [] } : Index).eval κ env = b.eval κ env := by
  simp [Index.eval]

/-! ### Calls with one output -/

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

theorem size_of_hasR {N K : ℕ} {s : Store} {b : String} {n : ℕ} {f : ℕ → RR N K}
    (h : HasR N K s b n f) : ∃ a, s.lookup b = some a ∧ a.size = n * N :=
  ⟨_, h, by simp⟩

theorem size_of_fits {impl : Implementation} {κ : ℕ} {env : String → ℕ} {s : Store} {nm : String}
    {len w : Size} (hs : Fits impl κ env s) (hb : impl.buffer? nm = some ⟨nm, len, w⟩) :
    ∃ a, s.lookup nm = some a ∧ a.size = len.eval κ env := by
  obtain ⟨a, ha, hz, -⟩ := hs nm _ hb
  exact ⟨a, ha, hz⟩

end AdvancedCryptography.ExpLUT.Arch.KGA

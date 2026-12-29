import PE.ExpLUT.RunKeyGenC1Loop1

noncomputable section

/-!
# The second loop of `keyMidC1`

For every `t < b`, the gadget parts of the blocks `η_{i,(t,s)}` are computed into `gk`, rotated by
the exponent of the helper `(t, s)` and subtracted from `yk` (`loop2`).
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.KGC1

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim AdvancedCryptography.ExpLUT.Arch

/-! ### `RotBlocks` on ring elements -/

theorem rcoefs_mod' {N K : ℕ} (a : RR N K) : (rcoefs N K a).map (· % 2 ^ K) = rcoefs N K a := by
  simp [rcoefs, List.map_ofFn, Function.comp_def]

theorem meaning_RotBlocks {N K : ℕ} (cs : List Bool) (W s neg : ℕ) (f : ℕ → RR N K) :
    RotBlocks.meaning [W, N, K, s, neg] [rlist N K W f] cs =
      [rlist N K W fun i => f ((i + W - expOf W s neg % W) % W)] := by
  rw [show RotBlocks.meaning [W, N, K, s, neg] [rlist N K W f] cs =
    [(List.range W).flatMap fun i => (((fit (W * N) (rlist N K W f)).drop
      ((i + W - expOf W s neg % W) % W * N)).take N).map (· % 2 ^ K)] from rfl,
    fit_of_length (length_rlist_sf N K W f)]
  congr 1
  have key : ∀ i ∈ List.range W, (((rlist N K W f).drop ((i + W - expOf W s neg % W) % W * N)).take
      N).map (· % 2 ^ K) = rcoefs N K (f ((i + W - expOf W s neg % W) % W)) := by
    intro i hi
    have hW : 0 < W := by have := List.mem_range.mp hi; omega
    have ho : (i + W - expOf W s neg % W) % W + 1 ≤ W := Nat.mod_lt _ hW
    have h := slice_rlist f ho
    rw [Nat.one_mul] at h
    rw [h]
    simp [rlist, rcoefs_mod']
  rw [List.flatMap_congr key]
  rfl

/-! ### The nodes -/

def mmN (base : Size) : Node :=
  .call ⟨MatMulT, MatMulT.tm⟩ [1, "C2", 1, "N", "K"] [{ buf := "g0", idx := { base := 0, terms := [] } }, { buf := "key", idx := { base := base, terms := [("i", (.mul (.mul "J2" "C2") "N")), ("t", (.mul (.mul 2 "C2") "N"))] } }] [{ buf := "gk", idx := { base := 0, terms := [("i", "N")] } }]
def rotN (ng : Size) : Node :=
  .call ⟨RotBlocks, RotBlocks.tm⟩ ["W", "N", "K", (.pow2 "t"), ng] [{ buf := "gk", idx := { base := 0, terms := [] } }] [{ buf := "tg", idx := { base := 0, terms := [] } }]
def subN : Node :=
  .call ⟨RSub, RSub.tm⟩ ["W", "N", "K"] [{ buf := "yk", idx := { base := 0, terms := [] } }, { buf := "tg", idx := { base := 0, terms := [] } }] [{ buf := "yk", idx := { base := 0, terms := [] } }]

/-- The body of the second loop. -/
def body2 : Node := .seq [.loop "i" "W" (mmN (.mul "kE" "N")), rotN 0, subN,
  .loop "i" "W" (mmN (.mul (.add "kE" "C2") "N")), rotN 1, subN]

section Loop

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (S κ : ℕ) (D : Dims) (he : EnvOK S κ D) (msk : MSKt D κ) (p : Samplers.PI D → Rg D)
  (H : Handler m) (NF : NoFail m) (hc : ∀ n, NF.P (H.coins n)) (s0 : Store)

/-- The invariant of the loops computing `gk`. -/
def Kinv (sb t : ℕ) (gy : ℕ → RD D) (i : ℕ) (s : Store) : Prop :=
  Fits (explutCircuit S) κ (envG S κ) s ∧ Fr s0 s ∧
  (∃ g, HasR D.N D.K s "gk" (envG S κ "W") g ∧ ∀ r < i, g r = gv D p sb t r) ∧
  HasR D.N D.K s "yk" (envG S κ "W") gy ∧ (∃ g, HasR D.N D.K s "tg" (envG S κ "W") g) ∧
  (∃ g, HasR D.N D.K s "sB" (envG S κ "BC") g)

include hc he in
/-- **A loop computing `gk`**: the gadget parts of the blocks `η_{i,(t,sb)}`. -/
theorem gk_loop (hg0 : HasR D.N D.K s0 "g0" (envG S κ "C2") (g0F D))
    (hkey : HasR D.N D.K s0 "key" (envG S κ "KC") (keyF D (assemble p 0)))
    (hNt : NoBufVar (explutCircuit S) "t") {t : ℕ} (ht : t < D.b) {sb : ℕ} (hsb : sb < 2)
    (base : Size)
    (hidx : ∀ i, Index.eval κ (bindVar (bindVar (envG S κ) "t" t) "i" i)
      { base := base, terms := [("i", (.mul (.mul "J2" "C2") "N")), ("t", (.mul (.mul 2 "C2") "N"))] } =
      (2 ^ D.b * (D.mb + D.K) + (i * (2 * D.b) + (t * 2 + sb)) * (2 * D.K)) * D.N)
    (hsafe : Safe (explutCircuit S) κ (.loop "i" "W" (mmN base)) (bindVar (envG S κ) "t" t))
    (gy : ℕ → RD D) (s : Store) (hs : Kinv S κ D p s0 sb t gy 0 s) :
    Good NF (Kinv S κ D p s0 sb t gy (2 ^ D.b))
      (Node.run (explutCircuit S) κ H (.loop "i" "W" (mmN base)) (bindVar (envG S κ) "t" t) s) := by
  obtain ⟨hNi, hb⟩ := hsafe
  have hK0 : 0 < D.K := Dims.K_pos _
  have hn : (Size.var "W").eval κ (bindVar (envG S κ) "t" t) = 2 ^ D.b := by
    simp only [Size.eval, bindVar]; rw [if_neg (by decide), he.W]
  have := good_loop (explutCircuit S) κ H NF (i := "i") (n := "W") (b := mmN base)
    (env := bindVar (envG S κ) "t" t) (s := s) (fun i s => Kinv S κ D p s0 sb t gy i s)
    (fun i hi s hs => ?_) hs
  · rwa [hn] at this
  rw [hn] at hi
  obtain ⟨hf, hfr, ⟨g, hg, hg1⟩, hy, htg, hsB⟩ := hs
  have hfit : Fits (explutCircuit S) κ (bindVar (bindVar (envG S κ) "t" t) "i" i) s :=
    (fits_bindVar _ κ i hNi s).mpr ((fits_bindVar _ κ t hNt s).mpr hf)
  have hg0' := hasR_fr hfr (by decide) hg0
  have hkey' := hasR_fr hfr (by decide) hkey
  have hKC : 2 ^ D.b * (D.mb + D.K) + (i * (2 * D.b) + (t * 2 + sb)) * (2 * D.K) + 1 * (2 * D.K) ≤
      envG S κ "KC" := by
    rw [he.KC]; unfold nKey
    have h1 : (i + 1) * (2 * D.b) ≤ 2 ^ D.b * (2 * D.b) := Nat.mul_le_mul_right _ hi
    rw [Nat.succ_mul] at h1
    have h2 : i * (2 * D.b) + (t * 2 + sb) + 1 ≤ 2 ^ D.b * (2 * D.b) := by omega
    have h3 : (i * (2 * D.b) + (t * 2 + sb) + 1) * (2 * D.K) ≤ 2 ^ D.b * (2 * D.b) * (2 * D.K) :=
      Nat.mul_le_mul_right _ h2
    rw [Nat.succ_mul] at h3
    omega
  refine good_mono NF (fun s' hs' => ?_) (call_hasR' _ κ H NF hc (hb i (hn ▸ hi)) hfit hg
    (N := D.N) (K := D.K) (o := i) (mm := 1) (by ev he <;> ring) (by rw [he.W]; omega)
    [1, 2 * D.K, 1, D.N, D.K] (by ev he) (fun cs => by
      rw [reads_MatMulT, rdRef_hasR hg0' (o := 0) (by ev he) (by rw [he.C2]; omega),
        rdRef_hasR hkey' (o := 2 ^ D.b * (D.mb + D.K) + (i * (2 * D.b) + (t * 2 + sb)) * (2 * D.K))
          (hidx i) hKC, meaning_MatMulT hK0]))
  obtain ⟨hf', hk', hg'⟩ := hs'
  refine ⟨(fits_bindVar _ κ t hNt s').mp ((fits_bindVar _ κ i hNi s').mp hf'),
    fr_step (by decide) hfr hk', ⟨_, hg', fun r hr => ?_⟩, hasR_frame hk' (by decide) hy,
    htg.imp fun _ h => hasR_frame hk' (by decide) h, hsB.imp fun _ h => hasR_frame hk' (by decide) h⟩
  rcases Nat.lt_succ_iff_lt_or_eq.mp hr with hr | rfl
  · rw [patch_out _ _ (Or.inl hr)]; exact hg1 r hr
  · rw [patch_in _ _ le_rfl (by omega), Nat.sub_self, gv]
    refine Finset.sum_congr rfl fun c _ => ?_
    simp only [Nat.zero_div, Nat.zero_mod, Nat.zero_mul, Nat.zero_add, Nat.add_assoc]
    rfl

/-- The invariant of the second loop. -/
def I2 (t : ℕ) (s : Store) : Prop :=
  Fits (explutCircuit S) κ (envG S κ) s ∧ Fr s0 s ∧
  (∃ g, HasR D.N D.K s "yk" (envG S κ "W") g ∧
    ∀ r < 2 ^ D.b, g r = Y1 κ D msk p r - ∑ t' ∈ Finset.range t, rot D p t' r) ∧
  (∃ g, HasR D.N D.K s "gk" (envG S κ "W") g) ∧ (∃ g, HasR D.N D.K s "tg" (envG S κ "W") g) ∧
  (∃ g, HasR D.N D.K s "sB" (envG S κ "BC") g)

include hc he in
theorem outer2_step (hg0 : HasR D.N D.K s0 "g0" (envG S κ "C2") (g0F D))
    (hkey : HasR D.N D.K s0 "key" (envG S κ "KC") (keyF D (assemble p 0)))
    (hNt : NoBufVar (explutCircuit S) "t") {t : ℕ} (ht : t < D.b)
    (hsafe : Safe (explutCircuit S) κ body2 (bindVar (envG S κ) "t" t))
    (s : Store) (hs : I2 S κ D msk p s0 t s) :
    Good NF (I2 S κ D msk p s0 (t + 1))
      (Node.run (explutCircuit S) κ H body2 (bindVar (envG S κ) "t" t) s) := by
  obtain ⟨hf, hfr, ⟨gy, hy, hyv⟩, ⟨ggk, hgk⟩, htg, hsB⟩ := hs
  obtain ⟨hL1, hR1, hS1, hL2, hR2, hS2, -⟩ := hsafe
  have hK0 : 0 < D.K := Dims.K_pos _
  have hfitT : ∀ s, Fits (explutCircuit S) κ (envG S κ) s →
      Fits (explutCircuit S) κ (bindVar (envG S κ) "t" t) s := fun s h => (fits_bindVar _ κ t hNt s).mpr h
  have hfitT' : ∀ s, Fits (explutCircuit S) κ (bindVar (envG S κ) "t" t) s →
      Fits (explutCircuit S) κ (envG S κ) s := fun s h => (fits_bindVar _ κ t hNt s).mp h
  have hWp : 0 < 2 ^ D.b := by positivity
  unfold body2
  simp only [Node.run_seq, Node.runAll_cons, Node.runAll_nil]
  refine good_bind NF (gk_loop S κ D he p H NF hc s0 hg0 hkey hNt ht (sb := 0) (by omega) _
    (fun i => by ev he <;> ring) hL1 gy s
    ⟨hf, hfr, ⟨ggk, hgk, fun r hr => absurd hr (Nat.not_lt_zero _)⟩, hy, htg, hsB⟩) fun s1 hs1 => ?_
  obtain ⟨hf1, hfr1, ⟨g1, hg1, hg1v⟩, hy1, ⟨gt1, ht1⟩, hsB1⟩ := hs1
  refine good_bind NF (call_hasR' _ κ H NF hc hR1 (hfitT s1 hf1) ht1 (N := D.N) (K := D.K) (o := 0)
    (mm := 2 ^ D.b) (by ev he) (by rw [he.W]; omega) [2 ^ D.b, D.N, D.K, 2 ^ t, 0] (by ev he)
    (fun cs => by
      rw [reads_RotBlocks, rdRef_hasR hg1 (o := 0) (by ev he) (by rw [he.W]; omega),
        meaning_RotBlocks])) fun s2 hs2 => ?_
  obtain ⟨hf2, hk2, ht2⟩ := hs2
  have hy2 := hasR_frame hk2 (by decide) hy1
  refine good_bind NF (call_hasR' _ κ H NF hc hS1 hf2 hy2 (N := D.N) (K := D.K) (o := 0)
    (mm := 2 ^ D.b) (by ev he) (by rw [he.W]; omega) [2 ^ D.b, D.N, D.K] (by ev he)
    (fun cs => by
      rw [reads_RSub, rdRef_hasR hy2 (o := 0) (by ev he) (by rw [he.W]; omega),
        rdRef_hasR ht2 (o := 0) (by ev he) (by rw [he.W]; omega), meaning_RSub hK0])) fun s3 hs3 => ?_
  obtain ⟨hf3, hk3, hy3⟩ := hs3
  have fr3 : Fr s0 s3 := fr_step (by decide) (fr_step (by decide) hfr1 hk2) hk3
  refine good_bind NF (gk_loop S κ D he p H NF hc s0 hg0 hkey hNt ht (sb := 1) (by omega) _
    (fun i => by ev he <;> ring) hL2 _ s3
    ⟨hfitT' s3 hf3, fr3, ⟨_, hasR_frame hk3 (by decide) (hasR_frame hk2 (by decide) hg1),
      fun r hr => absurd hr (Nat.not_lt_zero _)⟩, hy3, ⟨_, hasR_frame hk3 (by decide) ht2⟩,
      hsB1.imp fun _ h => hasR_frame hk3 (by decide) (hasR_frame hk2 (by decide) h)⟩) fun s4 hs4 => ?_
  obtain ⟨hf4, hfr4, ⟨g4, hg4, hg4v⟩, hy4, ⟨gt4, ht4⟩, hsB4⟩ := hs4
  refine good_bind NF (call_hasR' _ κ H NF hc hR2 (hfitT s4 hf4) ht4 (N := D.N) (K := D.K) (o := 0)
    (mm := 2 ^ D.b) (by ev he) (by rw [he.W]; omega) [2 ^ D.b, D.N, D.K, 2 ^ t, 1] (by ev he)
    (fun cs => by
      rw [reads_RotBlocks, rdRef_hasR hg4 (o := 0) (by ev he) (by rw [he.W]; omega),
        meaning_RotBlocks])) fun s5 hs5 => ?_
  obtain ⟨hf5, hk5, ht5⟩ := hs5
  have hy5 := hasR_frame hk5 (by decide) hy4
  refine good_bind NF (call_hasR' _ κ H NF hc hS2 hf5 hy5 (N := D.N) (K := D.K) (o := 0)
    (mm := 2 ^ D.b) (by ev he) (by rw [he.W]; omega) [2 ^ D.b, D.N, D.K] (by ev he)
    (fun cs => by
      rw [reads_RSub, rdRef_hasR hy5 (o := 0) (by ev he) (by rw [he.W]; omega),
        rdRef_hasR ht5 (o := 0) (by ev he) (by rw [he.W]; omega), meaning_RSub hK0])) fun s6 hs6 => ?_
  obtain ⟨hf6, hk6, hy6⟩ := hs6
  rw [LawfulFailure.pure_eq]
  refine good_pure NF ⟨hfitT' s6 hf6, fr_step (by decide) (fr_step (by decide) hfr4 hk5) hk6,
    ⟨_, hy6, fun r hr => ?_⟩, ⟨_, hasR_frame hk6 (by decide) (hasR_frame hk5 (by decide) hg4)⟩,
    ⟨_, hasR_frame hk6 (by decide) ht5⟩,
    hsB4.imp fun _ h => hasR_frame hk6 (by decide) (hasR_frame hk5 (by decide) h)⟩
  simp only [Nat.zero_add, patch_all _ _ _ hr]
  rw [hg1v _ (Nat.mod_lt _ hWp), hg4v _ (Nat.mod_lt _ hWp), hyv r hr, Finset.sum_range_succ, rot]
  simp only [expOf, if_neg (show (0 : ℕ) ≠ 1 by decide), if_true]
  ring

include hc he in
/-- **The second loop.** -/
theorem loop2 (hg0 : HasR D.N D.K s0 "g0" (envG S κ "C2") (g0F D))
    (hkey : HasR D.N D.K s0 "key" (envG S κ "KC") (keyF D (assemble p 0)))
    (hsafe : Safe (explutCircuit S) κ (.loop "t" "b" body2) (envG S κ))
    (s : Store) (hs : I2 S κ D msk p s0 0 s) :
    Good NF (I2 S κ D msk p s0 D.b) (Node.run (explutCircuit S) κ H (.loop "t" "b" body2) (envG S κ) s) := by
  obtain ⟨hNt, hb⟩ := hsafe
  have hn : (Size.var "b").eval κ (envG S κ) = D.b := he.b
  have := good_loop (explutCircuit S) κ H NF (i := "t") (n := "b") (b := body2) (env := envG S κ) (s := s)
    (fun t s => I2 S κ D msk p s0 t s)
    (fun t ht s hs => outer2_step S κ D he msk p H NF hc s0 hg0 hkey hNt (hn ▸ ht) (hb t ht) s hs) hs
  rwa [hn] at this

end Loop

end AdvancedCryptography.ExpLUT.Arch.KGC1

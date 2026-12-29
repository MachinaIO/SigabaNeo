import PE.ExpLUT.RunKeyGenDefs

noncomputable section

/-!
# The proposal of box rejection in `keyGen`

`keyMidB` draws the proposal `p` of box rejection: `W` blocks of `m̄` ring elements into the short
coordinates of the blocks `β_i` of `key`, then the blocks `η_{i,k}` and the last `2K` columns.

* `drawsM`: `k` draws of the coins of a block, as a function of the block index;
* `run_keyMidB`: the exact run of `keyMidB`: the store is a function of the draws.
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim

namespace KGB

/-- `k` draws of `c`, the draw `i` at the index `i`. -/
def drawsM {m : Type → Type} [Monad m] (c : m (List Bool)) : ℕ → m (ℕ → List Bool)
  | 0 => pure fun _ => []
  | k + 1 => drawsM c k >>= fun g => c >>= fun cs => pure fun i => if i = k then cs else g i

/-- The big-box ring element `w` of a block of coins. -/
def bxr (N K B : ℕ) (cs : List Bool) (w : ℕ) : RR N K :=
  Negacyclic.ofCoeffs fun c : Fin N => boxCoef K B (Samplers.block B cs (w * N + c))

theorem ofFn_eq_range' {α : Type} (n : ℕ) (g : ℕ → α) :
    List.ofFn (fun j : Fin n => g j) = (List.range n).map g := by
  apply List.ext_getElem (by simp)
  intro i h1 h2
  simp

/-- **The samples of `SampleBox` are ring elements.** -/
theorem sampleCoefs_box (N K n B : ℕ) (cs : List Bool) :
    sampleCoefs N K n B (boxCoef K B) cs = rlist N K n (bxr N K B cs) := by
  induction n with
  | zero => simp [sampleCoefs, rlist]
  | succ n ih =>
    simp only [sampleCoefs] at ih ⊢
    rw [Nat.succ_mul, List.range_add, List.map_append, ih, rlist, rlist, List.range_succ,
      List.flatMap_append]
    congr 1
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, List.map_map]
    rw [rcoefs, ← ofFn_eq_range']
    congr 1

/-- The key buffer after `k` blocks of short coordinates. -/
def fill {N K : ℕ} (B BC mb k : ℕ) (g : ℕ → List Bool) (f0 : ℕ → RR N K) : ℕ → RR N K := fun r =>
  if r < k * BC ∧ r % BC < mb then bxr N K B (g (r / BC)) (r % BC) else f0 r

theorem fill_zero {N K : ℕ} (B BC mb : ℕ) (g : ℕ → List Bool) (f0 : ℕ → RR N K) :
    fill B BC mb 0 g f0 = f0 := by
  funext r; simp [fill]

theorem fill_congr {N K : ℕ} {B BC mb k : ℕ} {g g' : ℕ → List Bool} (f0 : ℕ → RR N K)
    (h : ∀ i < k, g i = g' i) : fill B BC mb k g f0 = fill B BC mb k g' f0 := by
  funext r
  unfold fill
  split_ifs with h1
  · have hBC : 0 < BC := by
      rcases Nat.eq_zero_or_pos BC with h0 | h0
      · rw [h0] at h1; simp at h1
      · exact h0
    rw [h _ ((Nat.div_lt_iff_lt_mul hBC).mpr h1.1)]
  · rfl

theorem div_mod_block {BC k r : ℕ} (h1 : k * BC ≤ r) (h2 : r < (k + 1) * BC) :
    r / BC = k ∧ r % BC = r - k * BC := by
  have hq : r / BC = k := Nat.div_eq_of_lt_le h1 h2
  refine ⟨hq, ?_⟩
  have := Nat.mod_add_div r BC
  rw [hq] at this
  rw [Nat.mul_comm] at this
  omega

theorem fill_succ {N K : ℕ} {B BC mb k : ℕ} (hmb : mb ≤ BC) (g : ℕ → List Bool) (cs : List Bool)
    (f0 : ℕ → RR N K) :
    patch (fill B BC mb k g f0) (k * BC) mb (bxr N K B cs) =
      fill B BC mb (k + 1) (fun i => if i = k then cs else g i) f0 := by
  funext r
  unfold patch fill
  by_cases h1 : k * BC ≤ r ∧ r < k * BC + mb
  · obtain ⟨hq, hm⟩ := div_mod_block (BC := BC) h1.1 (by rw [Nat.succ_mul]; omega)
    rw [if_pos h1, if_pos ⟨by rw [Nat.succ_mul]; omega, by omega⟩, hq, hm]
    simp
  · rw [if_neg h1]
    by_cases h2 : r < k * BC
    · have hq : r / BC < k := by
        have hBC : 0 < BC := by
          rcases Nat.eq_zero_or_pos BC with h0 | h0
          · rw [h0] at h2; simp at h2
          · exact h0
        exact (Nat.div_lt_iff_lt_mul hBC).mpr h2
      have hlt : r < (k + 1) * BC := by rw [Nat.succ_mul]; omega
      simp only [h2, hlt, true_and, if_neg (Nat.ne_of_lt hq)]
    · have h3 : k * BC + mb ≤ r := by omega
      rw [if_neg (fun h => h2 h.1), if_neg]
      rintro ⟨h4, h5⟩
      obtain ⟨-, hm⟩ := div_mod_block (BC := BC) (by omega) h4
      omega

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (S κ : ℕ) (H : Handler m)

/-- **`SampleBox` into `key`**: `n` big-box ring elements from the element `o`. -/
theorem run_box {ps : List Size} {idx : Index} {env : String → ℕ} {N K n B o KC : ℕ}
    (hpv : pvOf κ env ps = [n, N, K, B]) (hidx : idx.eval κ env = o * N)
    (hKw : (Size.var "K").eval κ env = K) (ho : o + n ≤ KC) {s : Store} {f : ℕ → RR N K}
    (hs : HasR N K s "key" KC f) :
    Node.run (explutCircuit S) κ H (.call ⟨SampleBox, SampleBox.tm⟩ ps [] [{ buf := "key", idx := idx }])
        env s =
      H.coins (n * N * B) >>= fun cs =>
        pure (s.put "key" (rlist N K KC (patch f o n (bxr N K B cs))).toArray) := by
  have hY : ∀ cs, SampleBox.meaning (pvOf κ env ps) [] cs = [rlist N K n (bxr N K B cs)] := by
    intro cs; rw [hpv]; exact congrArg (· :: []) (sampleCoefs_box N K n B cs)
  have hr : SampleBox.randAt (pvOf κ env ps) = n * N * B := by rw [hpv]; rfl
  have hreq : SampleBox.require (pvOf κ env ps) [] = true := by rw [hpv]; rfl
  rw [run_call_0_1 (explutCircuit S) κ H (op := ⟨SampleBox, SampleBox.tm⟩) (ps := ps)
    (r := { buf := "key", idx := idx }) (b := ⟨"key", .mul "KC" "N", "K"⟩) rfl rfl hreq hY hs
    (bufsf_key S)
    (fun cs => by
      simp only [length_rlist_sf, List.size_toArray, hidx]
      nlinarith)
    (fun cs y hy => by rw [hKw]; exact rlist_lt_sf N K _ _ y hy)]
  simp only [hr, hidx]
  congr 1; funext cs
  rw [wr_rlist f _ ho]

/-- `Fits` after a write of ring elements over all of `key`. -/
theorem fits_key {N K KC : ℕ} (hK : envG S κ "K" = K) {s : Store} {f : ℕ → RR N K}
    (hfit : Fits (explutCircuit S) κ (envG S κ) s) (hs : HasR N K s "key" KC f) (g : ℕ → RR N K) :
    Fits (explutCircuit S) κ (envG S κ) (s.put "key" (rlist N K KC g).toArray) := by
  have h := fits_put (explutCircuit S) κ hfit (bufsf_key S) hs (i := 0) (ys := rlist N K KC g)
    (by simp) (fun y hy => by
      rw [show (Size.var "K").eval κ (envG S κ) = K by simp only [Size.eval, hK]]
      exact rlist_lt_sf N K _ _ y hy)
  rwa [wr_all _ _ (by simp)] at h

/-- The invariant of the first sampling loop after `k` blocks. -/
def LoopInv (N K B BC mb KC : ℕ) (f : ℕ → RR N K) (s : Store) (k : ℕ)
    (σ : (ℕ → List Bool) → Store) : Prop :=
  (∀ g, Fits (explutCircuit S) κ (envG S κ) (σ g) ∧
    HasR N K (σ g) "key" KC (fill B BC mb k g f) ∧ ∀ c, c ≠ "key" → (σ g).lookup c = s.lookup c) ∧
  ∀ g g', (∀ i < k, g i = g' i) → σ g = σ g'

/-- The body of the first sampling loop. -/
def sampleNode : Node :=
  .call ⟨SampleBox, SampleBox.tm⟩ ["mb", "N", "K", "bxB"] []
    [{ buf := "key", idx := { base := 0, terms := [("i", (.mul "BC" "N"))] } }]

/-- **The first sampling loop**: `k` blocks of short coordinates. -/
theorem run_sampleLoop {N K : ℕ} (hN : envG S κ "N" = N) (hK : envG S κ "K" = K)
    {s : Store} {f : ℕ → RR N K} (hfit : Fits (explutCircuit S) κ (envG S κ) s)
    (hs : HasR N K s "key" (envG S κ "KC") f) :
    ∀ k, k * envG S κ "BC" ≤ envG S κ "KC" → ∃ σ,
      LoopInv S κ N K (envG S κ "bxB") (envG S κ "BC") (envG S κ "mb") (envG S κ "KC") f s k σ ∧
      (List.range k).foldlM (fun s i => Node.run (explutCircuit S) κ H sampleNode
        (bindVar (envG S κ) "i" i) s) s =
      drawsM (H.coins (envG S κ "mb" * N * envG S κ "bxB")) k >>= fun g => pure (σ g) := by
  have hmb : envG S κ "mb" ≤ envG S κ "BC" := by rw [env_BC]; omega
  intro k
  induction k with
  | zero =>
    intro _
    refine ⟨fun _ => s, ⟨fun g => ⟨hfit, by rw [fill_zero]; exact hs, fun _ _ => rfl⟩,
      fun _ _ _ => rfl⟩, ?_⟩
    simp only [List.range_zero, List.foldlM_nil, drawsM, pure_bind, LawfulFailure.pure_eq]
  | succ k ih =>
    intro hk
    obtain ⟨σ, ⟨hσ, hdep⟩, hrun⟩ := ih (by rw [Nat.succ_mul] at hk; omega)
    refine ⟨fun g => (σ g).put "key" (rlist N K (envG S κ "KC")
      (fill (envG S κ "bxB") (envG S κ "BC") (envG S κ "mb") (k + 1) g f)).toArray, ⟨fun g => ?_,
      fun g g' h => ?_⟩, ?_⟩
    · obtain ⟨h1, h2, h3⟩ := hσ g
      refine ⟨fits_key S κ hK h1 h2 _, lookup_put_self' _ _ _ (by rw [h2]; rfl), fun c hc => ?_⟩
      rw [lookup_put_ne' _ _ _ _ hc, h3 c hc]
    · show (σ g).put _ _ = (σ g').put _ _
      rw [hdep g g' (fun i hi => h i (by omega)), fill_congr f h]
    · rw [List.range_succ, List.foldlM_append, hrun, drawsM]
      simp only [bind_assoc, pure_bind, List.foldlM_cons, List.foldlM_nil, bind_pure,
        LawfulFailure.pure_eq]
      congr 1; funext g
      obtain ⟨-, h2, -⟩ := hσ g
      have hpv : pvOf κ (bindVar (envG S κ) "i" k) ["mb", "N", "K", "bxB"] =
          [envG S κ "mb", N, K, envG S κ "bxB"] := by
        simp only [pvOf, List.map_cons, List.map_nil, Size.eval, bindVar]
        simp (config := {decide := true}) only [ite_false, hN, hK]
      have hidx : ({ base := 0, terms := [("i", (.mul "BC" "N"))] } : Index).eval κ
          (bindVar (envG S κ) "i" k) = (k * envG S κ "BC") * N := by
        simp only [Index.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Size.eval,
          bindVar]
        simp (config := {decide := true}) only [ite_true, ite_false, hN]
        ring
      have hKw : (Size.var "K").eval κ (bindVar (envG S κ) "i" k) = K := by
        simp only [Size.eval, bindVar]
        simp (config := {decide := true}) only [ite_false, hK]
      rw [sampleNode, run_box S κ H hpv hidx hKw (by rw [Nat.succ_mul] at hk; omega) h2]
      congr 1; funext cs
      beta_reduce
      rw [fill_succ hmb g cs f, hdep (fun i => if i = k then cs else g i) g
        (fun i hi => by simp [Nat.ne_of_lt hi])]
      simp only [LawfulFailure.pure_eq]

/-- The key buffer after `keyMidB`. -/
def keyB {N K : ℕ} (B BC mb W kE n2 : ℕ) (f : ℕ → RR N K) (g : ℕ → List Bool) (c2 : List Bool) :
    ℕ → RR N K :=
  patch (fill B BC mb W g f) kE n2 (bxr N K B c2)

/-- **The run of `keyMidB`**: a function of `W` draws of `m̄ N B` coins and one of
`(W J₂ C₂ + C₂) N B` coins, writing only `key`. -/
theorem run_keyMidB {N K : ℕ} (hN : envG S κ "N" = N) (hK : envG S κ "K" = K)
    {s : Store} {f : ℕ → RR N K} (hfit : Fits (explutCircuit S) κ (envG S κ) s)
    (hs : HasR N K s "key" (envG S κ "KC") f) :
    ∃ σ : (ℕ → List Bool) → List Bool → Store,
      (∀ g c2, Fits (explutCircuit S) κ (envG S κ) (σ g c2) ∧
        HasR N K (σ g c2) "key" (envG S κ "KC")
          (keyB (envG S κ "bxB") (envG S κ "BC") (envG S κ "mb") (envG S κ "W") (envG S κ "kE")
            (envG S κ "W" * envG S κ "J2" * envG S κ "C2" + envG S κ "C2") f g c2) ∧
        ∀ c, c ≠ "key" → (σ g c2).lookup c = s.lookup c) ∧
      Node.runAll (explutCircuit S) κ H keyMidB (envG S κ) s =
        drawsM (H.coins (envG S κ "mb" * N * envG S κ "bxB")) (envG S κ "W") >>= fun g =>
          H.coins ((envG S κ "W" * envG S κ "J2" * envG S κ "C2" + envG S κ "C2") * N *
            envG S κ "bxB") >>= fun c2 => pure (σ g c2) := by
  have hW : envG S κ "W" * envG S κ "BC" ≤ envG S κ "KC" := by
    rw [env_KC, env_kL, env_kE]; omega
  obtain ⟨σ, ⟨hσ, -⟩, hrun⟩ := run_sampleLoop S κ H hN hK hfit hs _ hW
  refine ⟨fun g c2 => (σ g).put "key" (rlist N K (envG S κ "KC")
    (keyB (envG S κ "bxB") (envG S κ "BC") (envG S κ "mb") (envG S κ "W") (envG S κ "kE")
      (envG S κ "W" * envG S κ "J2" * envG S κ "C2" + envG S κ "C2") f g c2)).toArray,
    fun g c2 => ?_, ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hσ g
    refine ⟨fits_key S κ hK h1 h2 _, lookup_put_self' _ _ _ (by rw [h2]; rfl), fun c hc => ?_⟩
    rw [lookup_put_ne' _ _ _ _ hc, h3 c hc]
  · simp only [keyMidB, Node.runAll_cons, Node.runAll_nil, LawfulFailure.pure_eq, bind_pure]
    rw [Node.run_loop, show (Size.var "W").eval κ (envG S κ) = envG S κ "W" from rfl]
    rw [show (fun s k => Node.run (explutCircuit S) κ H
        (.call ⟨SampleBox, SampleBox.tm⟩ ["mb", "N", "K", "bxB"] []
          [{ buf := "key", idx := { base := 0, terms := [("i", (.mul "BC" "N"))] } }])
        (bindVar (envG S κ) "i" k) s) = (fun s i => Node.run (explutCircuit S) κ H sampleNode
        (bindVar (envG S κ) "i" i) s) from rfl, hrun, bind_assoc]
    congr 1; funext g
    simp only [LawfulFailure.pure_eq, pure_bind]
    obtain ⟨-, h2, -⟩ := hσ g
    have hpv : pvOf κ (envG S κ) [(.add (.mul (.mul "W" "J2") "C2") "C2"), "N", "K", "bxB"] =
        [envG S κ "W" * envG S κ "J2" * envG S κ "C2" + envG S κ "C2", N, K, envG S κ "bxB"] := by
      simp only [pvOf, List.map_cons, List.map_nil, Size.eval, hN, hK]
    have hidx : ({ base := (.mul "kE" "N"), terms := [] } : Index).eval κ (envG S κ) =
        envG S κ "kE" * N := by
      simp only [Index.eval, List.map_nil, List.sum_nil, Size.eval, hN, Nat.add_zero]
    have hKw : (Size.var "K").eval κ (envG S κ) = K := by simp only [Size.eval, hK]
    rw [run_box S κ H hpv hidx hKw (by rw [env_KC, env_kL]; omega) h2]
    congr 1; funext c2
    simp only [keyB, LawfulFailure.pure_eq]

end Run

end KGB

end AdvancedCryptography.ExpLUT.Arch

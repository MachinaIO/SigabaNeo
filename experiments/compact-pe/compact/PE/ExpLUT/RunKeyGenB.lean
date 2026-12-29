import PE.ExpLUT.RunKeyGenDefs

noncomputable section

/-!
# The proposal of box rejection in `keyGen`

`keyMidB` draws the proposal `p` of box rejection: `W` blocks of `m̄` ring elements into the short
coordinates of the blocks `β_i` of `key`, one ring per call `SampleBox⟨1, N, K, bxB⟩` in the
original coin order, then the blocks `η_{i,k}` and the last `2K` columns.

* `drawsM`: `k` draws of the coins of a block, as a function of the block index;
* `joinB`, `blkM`: the coins of a block are `m̄` draws of `N B` coins, joined (`bxr_joinB`: ring
  `j` of the joined coins is the ring of the draw `j`);
* `run_tiles`: the exact run of the `m̄` calls of a block;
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

/-- `m` lists of `n` coins, joined: coin `k` is coin `k % n` of the list `k / n` (missing coins
read as `false`). -/
def joinB (n m : ℕ) (h : ℕ → List Bool) : List Bool :=
  List.ofFn fun k : Fin (m * n) => Samplers.bit (h (k / n)) (k % n)

theorem bit_joinB (n m : ℕ) (h : ℕ → List Bool) {p : ℕ} (hp : p < m * n) :
    Samplers.bit (joinB n m h) p = Samplers.bit (h (p / n)) (p % n) := by
  simp [Samplers.bit, joinB, List.getD_eq_getElem?_getD, hp]

/-- **Ring `j` of the joined draws** is ring `0` of the draw `j`. -/
theorem bxr_joinB (N K B m : ℕ) (h : ℕ → List Bool) {j : ℕ} (hj : j < m) :
    bxr N K B (joinB (N * B) m h) j = bxr N K B (h j) 0 := by
  unfold bxr
  congr 1; funext c
  congr 1
  unfold Samplers.block
  congr 1; funext i
  have hc := c.isLt
  have hi := i.isLt
  have h1 : B * (c : ℕ) + i < N * B := by
    calc B * (c : ℕ) + i < B * c + B := by omega
      _ = B * (c + 1) := by ring
      _ ≤ B * N := Nat.mul_le_mul_left _ hc
      _ = N * B := by ring
  have hp : B * (j * N + c) + i = N * B * j + (B * c + i) := by ring
  have hlt : N * B * j + (B * c + i) < m * (N * B) := by
    calc N * B * j + (B * c + i) < N * B * j + N * B := by omega
      _ = N * B * (j + 1) := by ring
      _ ≤ N * B * m := Nat.mul_le_mul_left _ hj
      _ = m * (N * B) := by ring
  have hpos : 0 < N * B := by omega
  rw [hp, bit_joinB _ _ _ hlt, Nat.add_comm (N * B * j), Nat.add_mul_div_left _ _ hpos,
    Nat.add_mul_mod_self_left, Nat.div_eq_of_lt h1, Nat.mod_eq_of_lt h1, Nat.zero_add,
    Nat.zero_mul, Nat.zero_add]

/-! ### The tiled proposal loop -/

/-- One ring of the block `i` per call: ring `k` at `i BC + k`. -/
def tileNode : Node :=
  .call ⟨SampleBox, SampleBox.tm⟩ [1, "N", "K", "bxB"] []
    [{ buf := "key", idx := { base := 0, terms := [("i", (.mul "BC" "N")), ("k", "N")] } }]

/-- The coins of one block: `mb` draws of `N B` coins, joined. -/
def blkM {m : Type → Type} [Monad m] (H : Handler m) (N B mb : ℕ) : m (List Bool) :=
  drawsM (H.coins (1 * N * B)) mb >>= fun h => pure (joinB (N * B) mb h)

theorem patch_tile {α : Type*} (f : ℕ → α) (o k : ℕ) (G : ℕ → α) (x : α) (y : ℕ → α)
    (hy : y 0 = x) :
    patch (patch f o k G) (o + k) 1 y = patch f o (k + 1) (fun j => if j = k then x else G j) := by
  funext r
  unfold patch
  by_cases h1 : o + k ≤ r ∧ r < o + k + 1
  · rw [if_pos h1, if_pos ⟨by omega, by omega⟩]
    beta_reduce
    rw [if_pos (by omega), show r - (o + k) = 0 by omega, hy]
  · rw [if_neg h1]
    by_cases h2 : o ≤ r ∧ r < o + k
    · rw [if_pos h2, if_pos ⟨h2.1, by omega⟩]
      beta_reduce
      rw [if_neg (by omega)]
    · rw [if_neg h2, if_neg (by omega)]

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

/-- **The tiled block**: `mb` calls of `SampleBox⟨1, N, K, B⟩` write the block `[o, o + mb)` of
`key` from the joined draws. -/
theorem run_tiles {env : String → ℕ} {N K B mb o KC : ℕ}
    (hN : env "N" = N) (hK : env "K" = K) (hB : env "bxB" = B) (hmb : env "mb" = mb)
    (ho : env "i" * env "BC" = o) (hmb0 : 0 < mb) (hle : o + mb ≤ KC)
    {s : Store} {f : ℕ → RR N K} (hs : HasR N K s "key" KC f) :
    Node.run (explutCircuit S) κ H (.loop "k" "mb" tileNode) env s =
      blkM H N B mb >>= fun cs =>
        pure (s.put "key" (rlist N K KC (patch f o mb (bxr N K B cs))).toArray) := by
  have hpv : ∀ k, pvOf κ (bindVar env "k" k) [1, "N", "K", "bxB"] = [1, N, K, B] := by
    intro k
    simp only [pvOf, List.map_cons, List.map_nil, Size.eval, bindVar]
    simp (config := {decide := true}) only [ite_false, hN, hK, hB]
  have hidx : ∀ k, ({ base := 0, terms := [("i", (.mul "BC" "N")), ("k", "N")] } : Index).eval κ
      (bindVar env "k" k) = (o + k) * N := by
    intro k
    simp only [Index.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Size.eval,
      bindVar]
    simp (config := {decide := true}) only [ite_true, ite_false, hN]
    rw [← ho]; ring
  have hKw : ∀ k, (Size.var "K").eval κ (bindVar env "k" k) = K := by
    intro k
    simp only [Size.eval, bindVar]
    simp (config := {decide := true}) only [ite_false, hK]
  have hsome : (s.lookup "key").isSome := by rw [hs]; rfl
  -- the first `k + 1` calls
  have key : ∀ k, k + 1 ≤ mb →
      (List.range (k + 1)).foldlM (fun s j => Node.run (explutCircuit S) κ H tileNode
        (bindVar env "k" j) s) s =
      drawsM (H.coins (1 * N * B)) (k + 1) >>= fun h =>
        pure (s.put "key" (rlist N K KC (patch f o (k + 1) fun j => bxr N K B (h j) 0)).toArray) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp only [Nat.zero_add, List.range_one, List.foldlM_cons, List.foldlM_nil, bind_pure]
      rw [tileNode, run_box S κ H (hpv 0) (hidx 0) (hKw 0) (by omega) hs]
      simp only [drawsM, pure_bind, bind_assoc, LawfulFailure.pure_eq]
      refine congrArg (_ >>= ·) (funext fun cs => ?_)
      have hp : patch f (o + 0) 1 (bxr N K B cs) =
          patch f o (0 + 1) (fun j => bxr N K B (if j = 0 then cs else ([] : List Bool)) 0) := by
        funext r
        simp only [patch]
        split_ifs <;> first | rfl | (exfalso; omega) | congr 1
      rw [hp]
    | succ k ih =>
      intro hk
      rw [List.range_succ, List.foldlM_append, ih (by omega)]
      conv_rhs => rw [drawsM]
      simp only [bind_assoc, pure_bind, List.foldlM_cons, List.foldlM_nil, bind_pure,
        LawfulFailure.pure_eq]
      refine congrArg (_ >>= ·) (funext fun g => ?_)
      have h2 : HasR N K (s.put "key" (rlist N K KC (patch f o (k + 1) fun j =>
          bxr N K B (g j) 0)).toArray) "key" KC (patch f o (k + 1) fun j => bxr N K B (g j) 0) :=
        lookup_put_self' _ _ _ hsome
      rw [tileNode, run_box S κ H (hpv (k + 1)) (hidx (k + 1)) (hKw (k + 1)) (by omega) h2]
      refine congrArg (_ >>= ·) (funext fun cs => ?_)
      rw [put_put', show o + (k + 1) = o + (k + 1) from rfl,
        patch_tile f o (k + 1) _ (bxr N K B cs 0) (bxr N K B cs) rfl]
      have hfun : (fun j => if j = k + 1 then bxr N K B cs 0 else bxr N K B (g j) 0) =
          (fun j => bxr N K B (if j = k + 1 then cs else g j) 0) :=
        funext fun j => by split_ifs <;> rfl
      rw [hfun]
      simp only [LawfulFailure.pure_eq]
  rw [Node.run_loop, show (Size.var "mb").eval κ env = mb from hmb]
  obtain ⟨k, rfl⟩ : ∃ k, mb = k + 1 := ⟨mb - 1, by omega⟩
  rw [show (fun s j => Node.run (explutCircuit S) κ H tileNode (bindVar env "k" j) s) =
    (fun s j => Node.run (explutCircuit S) κ H tileNode (bindVar env "k" j) s) from rfl,
    key k le_rfl, blkM, bind_assoc]
  refine congrArg (_ >>= ·) (funext fun h => ?_)
  simp only [pure_bind]
  congr 4
  funext r
  unfold patch
  split_ifs with hr
  · exact (bxr_joinB N K B (k + 1) h (by omega)).symm
  · rfl

/-- The body of the first sampling loop: the block `i`, one ring per call. -/
def sampleNode : Node := .loop "k" "mb" tileNode

/-- **The first sampling loop**: `k` blocks of short coordinates, one ring per call. -/
theorem run_sampleLoop {N K : ℕ} (hN : envG S κ "N" = N) (hK : envG S κ "K" = K)
    {s : Store} {f : ℕ → RR N K} (hfit : Fits (explutCircuit S) κ (envG S κ) s)
    (hs : HasR N K s "key" (envG S κ "KC") f) :
    ∀ k, k * envG S κ "BC" ≤ envG S κ "KC" → ∃ σ,
      LoopInv S κ N K (envG S κ "bxB") (envG S κ "BC") (envG S κ "mb") (envG S κ "KC") f s k σ ∧
      (List.range k).foldlM (fun s i => Node.run (explutCircuit S) κ H sampleNode
        (bindVar (envG S κ) "i" i) s) s =
      drawsM (blkM H N (envG S κ "bxB") (envG S κ "mb")) k >>= fun g => pure (σ g) := by
  have hmb : envG S κ "mb" ≤ envG S κ "BC" := by rw [env_BC]; omega
  have hmb0 : 0 < envG S κ "mb" := by
    have : 0 < (envG S κ "b" + 16) * (κ + 1) := Nat.mul_pos (by omega) (by omega)
    rw [env_mb, env_u]; omega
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
      refine congrArg (_ >>= ·) (funext fun g => ?_)
      obtain ⟨-, h2, -⟩ := hσ g
      have e1 : bindVar (envG S κ) "i" k "N" = N := by
        simp only [bindVar]; simp (config := {decide := true}) only [ite_false, hN]
      have e2 : bindVar (envG S κ) "i" k "K" = K := by
        simp only [bindVar]; simp (config := {decide := true}) only [ite_false, hK]
      have e3 : bindVar (envG S κ) "i" k "bxB" = envG S κ "bxB" := by
        simp only [bindVar]; simp (config := {decide := true}) only [ite_false]
      have e4 : bindVar (envG S κ) "i" k "mb" = envG S κ "mb" := by
        simp only [bindVar]; simp (config := {decide := true}) only [ite_false]
      have e5 : bindVar (envG S κ) "i" k "i" * bindVar (envG S κ) "i" k "BC" =
          k * envG S κ "BC" := by
        simp only [bindVar]; simp (config := {decide := true}) only [ite_true, ite_false]
      have hle : k * envG S κ "BC" + envG S κ "mb" ≤ envG S κ "KC" := by
        rw [Nat.succ_mul] at hk; omega
      rw [sampleNode, run_tiles S κ H (env := bindVar (envG S κ) "i" k) (N := N) (K := K)
        (B := envG S κ "bxB") (mb := envG S κ "mb") (o := k * envG S κ "BC")
        (KC := envG S κ "KC") e1 e2 e3 e4 e5 hmb0 hle h2]
      refine congrArg (_ >>= ·) (funext fun cs => ?_)
      rw [fill_succ hmb g cs f, hdep (fun i => if i = k then cs else g i) g
        (fun i hi => by simp [Nat.ne_of_lt hi])]
      simp only [LawfulFailure.pure_eq]

/-- The key buffer after `keyMidB`. -/
def keyB {N K : ℕ} (B BC mb W kE n2 : ℕ) (f : ℕ → RR N K) (g : ℕ → List Bool) (c2 : List Bool) :
    ℕ → RR N K :=
  patch (fill B BC mb W g f) kE n2 (bxr N K B c2)

/-- **The run of `keyMidB`**: a function of `W` blocks of `m̄` draws of `N B` coins (each
block joined) and one draw of `(W J₂ C₂ + C₂) N B` coins, writing only `key`. -/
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
        drawsM (blkM H N (envG S κ "bxB") (envG S κ "mb")) (envG S κ "W") >>= fun g =>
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
    rw [show (fun s k => Node.run (explutCircuit S) κ H (.loop "k" "mb"
        (.call ⟨SampleBox, SampleBox.tm⟩ [1, "N", "K", "bxB"] []
          [{ buf := "key", idx := { base := 0, terms := [("i", (.mul "BC" "N")), ("k", "N")] } }]))
        (bindVar (envG S κ) "i" k) s) = (fun s i => Node.run (explutCircuit S) κ H sampleNode
        (bindVar (envG S κ) "i" i) s) from rfl, hrun, bind_assoc]
    refine congrArg (_ >>= ·) (funext fun g => ?_)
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
    refine congrArg (_ >>= ·) (funext fun c2 => ?_)
    simp only [keyB, LawfulFailure.pure_eq]

end Run

end KGB

end AdvancedCryptography.ExpLUT.Arch

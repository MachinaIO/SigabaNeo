import PE.ExpLUT.RunEncBody

/-!
# Running `enc`: the samplers

The samplers of `enc` (`encSamp`) draw `s` into `sv` and the errors into the blocks of `ct`
(`sampStmt`). A write is followed as a pair of the contents of the buffers of ring elements and the
store (`chain`); the contents of `ct` after the samplers are `ct0` (`ct_regions`).
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 100000

namespace AdvancedCryptography.ExpLUT.Arch.EncRun

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim

/-! ### Writes as pairs -/

section Chain

variable {D : Dims} {κ : ℕ}

variable (D κ) in
/-- A write of `g` at `o, …, o + n − 1` into the buffer `b`: the contents and the store. -/
def chain (p : (RB → ℕ → Rg D) × Store) (b : RB) (o n : ℕ) (g : ℕ → Rg D) :
    (RB → ℕ → Rg D) × Store :=
  (Function.update p.1 b (upd (p.1 b) o n g),
    p.2.put b.name (rlist D.N D.K (b.len D κ) (upd (p.1 b) o n g)).toArray)

theorem chain_rep {p : (RB → ℕ → Rg D) × Store} (h : Rep D κ p.2 p.1) (b : RB) (o n : ℕ)
    (g : ℕ → Rg D) : Rep D κ (chain D κ p b o n g).2 (chain D κ p b o n g).1 :=
  rep_put h b _

@[simp] theorem chain_self (p : (RB → ℕ → Rg D) × Store) (b : RB) (o n : ℕ) (g : ℕ → Rg D) :
    (chain D κ p b o n g).1 b = upd (p.1 b) o n g := Function.update_self ..

@[simp] theorem chain_ne (p : (RB → ℕ → Rg D) × Store) {b b' : RB} (h : b' ≠ b) (o n : ℕ)
    (g : ℕ → Rg D) : (chain D κ p b o n g).1 b' = p.1 b' := Function.update_of_ne h ..

theorem chain_lookup (p : (RB → ℕ → Rg D) × Store) (b : RB) (o n : ℕ) (g : ℕ → Rg D) {x : String}
    (hx : ∀ b : RB, b.name ≠ x) : (chain D κ p b o n g).2.lookup x = p.2.lookup x :=
  lookup_put_ring b _ hx

end Chain

/-! ### The contents of `ct` -/

theorem upd_in' {α : Type*} {f g : ℕ → α} {o n r : ℕ} (h1 : o ≤ r) (h2 : r < o + n) :
    upd f o n g r = g (r - o) := by simp [upd, h1, h2]

theorem upd_out' {α : Type*} {f g : ℕ → α} {o n r : ℕ} (h : ¬ (o ≤ r ∧ r < o + n)) :
    upd f o n g r = f r := by simp [upd, h]

/-- Seven consecutive blocks written over `f` hold the lists `L₁, …, L₆` and `em`. -/
theorem ct_regions {R : Type*} [Zero R] (f g1 g2 g3 g4 g5 g6 g7 : ℕ → R)
    (L1 L2 L3 L4 L5 L6 : List R) (em : R) (n1 n2 n3 n4 n5 n6 : ℕ)
    (h1 : ∀ r < n1, L1.getD r 0 = g1 r) (h2 : ∀ r < n2, L2.getD r 0 = g2 r)
    (h3 : ∀ r < n3, L3.getD r 0 = g3 r) (h4 : ∀ r < n4, L4.getD r 0 = g4 r)
    (h5 : ∀ r < n5, L5.getD r 0 = g5 r) (h6 : ∀ r < n6, L6.getD r 0 = g6 r) (h7 : g7 0 = em)
    (r : ℕ) (hr : r < n1 + n2 + n3 + n4 + n5 + n6 + 1) :
    upd (upd (upd (upd (upd (upd (upd f 0 n1 g1) n1 n2 g2) (n1 + n2) n3 g3) (n1 + n2 + n3) n4 g4)
      (n1 + n2 + n3 + n4) n5 g5) (n1 + n2 + n3 + n4 + n5) n6 g6) (n1 + n2 + n3 + n4 + n5 + n6) 1 g7 r =
    (if r < n1 then L1.getD r 0
      else if r < n1 + n2 then L2.getD (r - n1) 0
      else if r < n1 + n2 + n3 then L3.getD (r - (n1 + n2)) 0
      else if r < n1 + n2 + n3 + n4 then L4.getD (r - (n1 + n2 + n3)) 0
      else if r < n1 + n2 + n3 + n4 + n5 then L5.getD (r - (n1 + n2 + n3 + n4)) 0
      else if r < n1 + n2 + n3 + n4 + n5 + n6 then L6.getD (r - (n1 + n2 + n3 + n4 + n5)) 0
      else em) := by
  by_cases c1 : r < n1
  · rw [if_pos c1, upd_out' (by omega), upd_out' (by omega), upd_out' (by omega), upd_out' (by omega),
      upd_out' (by omega), upd_out' (by omega), upd_in' (by omega) (by omega), h1 _ (by omega)]; rfl
  rw [if_neg c1]
  by_cases c2 : r < n1 + n2
  · rw [if_pos c2, upd_out' (by omega), upd_out' (by omega), upd_out' (by omega), upd_out' (by omega),
      upd_out' (by omega), upd_in' (by omega) (by omega), h2 _ (by omega)]
  rw [if_neg c2]
  by_cases c3 : r < n1 + n2 + n3
  · rw [if_pos c3, upd_out' (by omega), upd_out' (by omega), upd_out' (by omega), upd_out' (by omega),
      upd_in' (by omega) (by omega), h3 _ (by omega)]
  rw [if_neg c3]
  by_cases c4 : r < n1 + n2 + n3 + n4
  · rw [if_pos c4, upd_out' (by omega), upd_out' (by omega), upd_out' (by omega),
      upd_in' (by omega) (by omega), h4 _ (by omega)]
  rw [if_neg c4]
  by_cases c5 : r < n1 + n2 + n3 + n4 + n5
  · rw [if_pos c5, upd_out' (by omega), upd_out' (by omega), upd_in' (by omega) (by omega),
      h5 _ (by omega)]
  rw [if_neg c5]
  by_cases c6 : r < n1 + n2 + n3 + n4 + n5 + n6
  · rw [if_pos c6, upd_out' (by omega), upd_in' (by omega) (by omega), h6 _ (by omega)]
  rw [if_neg c6, upd_in' (by omega) (by omega), show r - (n1 + n2 + n3 + n4 + n5 + n6) = 0 by omega,
    h7]

theorem getD_blocksOf (D : Dims) (n c : ℕ) (f : List Bool → Rg D) (cs : List Bool) {r : ℕ}
    (hr : r < n) : (blocksOf D n c f cs).getD r 0 = f (Samplers.block (D.N * c) cs r) := by
  simp [blocksOf, List.getD_eq_getElem?_getD, hr]

/-! ### The meanings of the samplers -/

theorem meaning_CBD (D : Dims) (n η : ℕ) (cs : List Bool) :
    SampleCBD.meaning [n, D.N, D.K, η] [] cs =
      [rlist D.N D.K n (fun r => Samplers.cbdRing D η (Samplers.block (D.N * (η + η)) cs r))] := by
  show [sampleCoefs D.N D.K n (2 * η) (cbdCoef D.K η) cs] = _
  rw [two_mul]
  exact congrArg (fun l => [l]) (sampleCoefs_eq D n _ (Samplers.cbdCoef D.q η) cs)

theorem meaning_Flood (D : Dims) (n B : ℕ) (cs : List Bool) :
    SampleFlood.meaning [n, D.N, D.K, B] [] cs =
      [rlist D.N D.K n (fun r => Samplers.floodRingOf D B (Samplers.block (D.N * B) cs r))] := by
  show [sampleCoefs D.N D.K n B (floodCoef D.K B) cs] = _
  exact congrArg (fun l => [l]) (sampleCoefs_eq D n _ (Samplers.floodCoef D B) cs)

theorem randAt_CBD (n N K η : ℕ) : SampleCBD.randAt [n, N, K, η] = n * N * (2 * η) := rfl

theorem randAt_Flood (n N K B : ℕ) : SampleFlood.randAt [n, N, K, B] = n * N * B := rfl

/-! ### The samplers -/

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (κ S : ℕ) (H : Handler m)

/-- A `CBD(η)` sampler into a buffer of ring elements. -/
theorem run_cbd {ps : List Size} {env : String → ℕ} {bo : RB} {io : Index} {oo n c : ℕ}
    {p : (RB → ℕ → Rg (dims S κ)) × Store} (hrep : Rep (dims S κ) κ p.2 p.1)
    (hps : pvOf κ env ps = [n, (dims S κ).N, (dims S κ).K, Samplers.eta S κ])
    (hc : n * (dims S κ).N * (2 * Samplers.eta S κ) = c)
    (hio : io.eval κ env = oo * (dims S κ).N) (hbo : oo + n ≤ bo.len (dims S κ) κ)
    (hK : env "K" = (dims S κ).K) :
    Node.run (explutCircuit S) κ H (.call ⟨SampleCBD, SampleCBD.tm⟩ ps [] [{ buf := bo.name, idx := io }])
        env p.2 =
      H.coins c >>= fun cs => pure (chain (dims S κ) κ p bo oo n (fun r =>
        Samplers.cbdRing (dims S κ) (Samplers.eta S κ)
          (Samplers.block ((dims S κ).N * (Samplers.eta S κ + Samplers.eta S κ)) cs r))).2 := by
  have h := rcall0 (D := dims S κ) (κ := κ) S H (op := ⟨SampleCBD, SampleCBD.tm⟩) (ps := ps)
    (env := env) (bo := bo) (io := io) (oo := oo) (n := n)
    (g := fun cs r => Samplers.cbdRing (dims S κ) (Samplers.eta S κ)
      (Samplers.block ((dims S κ).N * (Samplers.eta S κ + Samplers.eta S κ)) cs r))
    (s := p.2) (σ := p.1) hrep rfl rfl rfl
    (fun cs => by rw [hps]; exact meaning_CBD _ n _ cs)
    hio hbo hK
  have hr : SampleCBD.randAt (pvOf κ env ps) = c := by
    rw [hps, randAt_CBD, hc]
  rw [h]
  exact congrArg (· >>= _) (congrArg H.coins hr)

/-- A flooding sampler into a buffer of ring elements. -/
theorem run_flood {ps : List Size} {env : String → ℕ} {bo : RB} {io : Index} {oo n c : ℕ}
    {p : (RB → ℕ → Rg (dims S κ)) × Store} (hrep : Rep (dims S κ) κ p.2 p.1)
    (hps : pvOf κ env ps = [n, (dims S κ).N, (dims S κ).K, floodBits S κ])
    (hc : n * (dims S κ).N * floodBits S κ = c)
    (hio : io.eval κ env = oo * (dims S κ).N) (hbo : oo + n ≤ bo.len (dims S κ) κ)
    (hK : env "K" = (dims S κ).K) :
    Node.run (explutCircuit S) κ H (.call ⟨SampleFlood, SampleFlood.tm⟩ ps [] [{ buf := bo.name, idx := io }])
        env p.2 =
      H.coins c >>= fun cs => pure (chain (dims S κ) κ p bo oo n (fun r =>
        Samplers.floodRingOf (dims S κ) (floodBits S κ)
          (Samplers.block ((dims S κ).N * floodBits S κ) cs r))).2 := by
  have h := rcall0 (D := dims S κ) (κ := κ) S H (op := ⟨SampleFlood, SampleFlood.tm⟩) (ps := ps)
    (env := env) (bo := bo) (io := io) (oo := oo) (n := n)
    (g := fun cs r => Samplers.floodRingOf (dims S κ) (floodBits S κ)
      (Samplers.block ((dims S κ).N * floodBits S κ) cs r))
    (s := p.2) (σ := p.1) hrep rfl rfl rfl
    (fun cs => by rw [hps]; exact meaning_Flood _ n _ cs)
    hio hbo hK
  have hr : SampleFlood.randAt (pvOf κ env ps) = c := by
    rw [hps, randAt_Flood, hc]
  rw [h]
  exact congrArg (· >>= _) (congrArg H.coins hr)

/-- A sampler, then the rest of a sequence. -/
theorem step_coins {α : Type} {node : Node} {ns : List Node} {env : String → ℕ} {s : Store} {c : ℕ}
    {F : List Bool → Store}
    (h : Node.run (explutCircuit S) κ H node env s = H.coins c >>= fun cs => pure (F cs))
    (k : Store → m α) :
    (Node.runAll (explutCircuit S) κ H (node :: ns) env s >>= k) =
      H.coins c >>= fun cs => Node.runAll (explutCircuit S) κ H ns env (F cs) >>= k := by
  simp only [Node.runAll_cons, h, bind_assoc, LawfulFailure.pure_eq, pure_bind]

/-- A deterministic node, then the rest of a sequence. -/
theorem step_pure {α : Type} {node : Node} {ns : List Node} {env : String → ℕ} {s s' : Store}
    (h : (Node.run (explutCircuit S) κ H node env s : m Store) = pure s') (k : Store → m α) :
    (Node.runAll (explutCircuit S) κ H (node :: ns) env s >>= k) =
      Node.runAll (explutCircuit S) κ H ns env s' >>= k := by
  simp only [Node.runAll_cons, h, bind_assoc, LawfulFailure.pure_eq, pure_bind]

/-- A sampler, then the rest of a sequence, with the continuation. -/
theorem step_coins' {α : Type} {node : Node} {ns : List Node} {env : String → ℕ} {s : Store} {c : ℕ}
    {F : List Bool → Store} {k : Store → m α} {G : List Bool → m α}
    (h : Node.run (explutCircuit S) κ H node env s = H.coins c >>= fun cs => pure (F cs))
    (hk : ∀ cs, (Node.runAll (explutCircuit S) κ H ns env (F cs) >>= k) = G cs) :
    (Node.runAll (explutCircuit S) κ H (node :: ns) env s >>= k) = H.coins c >>= G := by
  rw [step_coins κ S H h k]
  exact congrArg (H.coins c >>= ·) (funext hk)

/-- A deterministic node, then the rest of a sequence, with the continuation. -/
theorem step_pure' {α : Type} {node : Node} {ns : List Node} {env : String → ℕ} {s s' : Store}
    {k : Store → m α} {G : m α}
    (h : (Node.run (explutCircuit S) κ H node env s : m Store) = pure s')
    (hk : (Node.runAll (explutCircuit S) κ H ns env s' >>= k) = G) :
    (Node.runAll (explutCircuit S) κ H (node :: ns) env s >>= k) = G := by
  rw [step_pure κ S H h k]; exact hk

/-- The contents and the store after the samplers. -/
noncomputable def sampP (p : (RB → ℕ → Rg (dims S κ)) × Store) (c0 c1 c2 c3 c4 c5 c6 c7 : List Bool) :
    (RB → ℕ → Rg (dims S κ)) × Store :=
  let D := dims S κ
  let cbd := fun (cs : List Bool) (r : ℕ) => Samplers.cbdRing D (Samplers.eta S κ)
    (Samplers.block (D.N * (Samplers.eta S κ + Samplers.eta S κ)) cs r)
  let fld := fun (cs : List Bool) (r : ℕ) => Samplers.floodRingOf D (floodBits S κ)
    (Samplers.block (D.N * floodBits S κ) cs r)
  let p1 := chain D κ p .sv 0 1 (cbd c0)
  let p2 := chain D κ p1 .sv 1 1 (fun r => p1.1 .one (0 + r))
  chain D κ (chain D κ (chain D κ (chain D κ (chain D κ (chain D κ (chain D κ p2
    .ct 0 (BC D) (cbd c1)) .ct (ch D) (J2 D * C2 D) (cbd c2)) .ct (cca D) (D.b * CD D) (fld c3))
    .ct (ccb D) (κ * C2 D) (fld c4)) .ct (cci D κ) (κ * CD D) (fld c5)) .ct (cc0 D κ) (C2 D) (fld c6))
    .ct (ccm D κ) 1 (cbd c7)

theorem idxM (env : String → ℕ) (x : String) (D : Dims) (hN : env "N" = D.N) :
    ({ base := .mul x "N", terms := [] } : Index).eval κ env = env x * D.N := by
  simp [Index.eval, Size.eval, hN]

theorem idxZ (env : String → ℕ) (D : Dims) :
    ({ base := 0, terms := [] } : Index).eval κ env = 0 * D.N := by
  simp [Index.eval, Size.eval]

end Run

namespace Tiles

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable {H : Handler m}

/-- The prefix drawn by the first call has the advertised length.
The continuation can depend on both pieces, even in a failing monad. -/
def SplitCoins (H : Handler m) : Prop :=
  ∀ (a b : ℕ) (f : List Bool → List Bool → m Store) (g : List Bool → m Store),
    (∀ x, x.length = a → ∀ y, f x y = g (x ++ y)) →
    (H.coins a >>= fun x => H.coins b >>= f x) = H.coins (a + b) >>= g

theorem split_of_cons (h0 : H.coins 0 = pure []) (bit : m Bool)
    (hs : ∀ n, H.coins (n + 1) = bit >>= fun z => H.coins n >>= fun xs => pure (z :: xs)) :
    SplitCoins H := by
  intro a b f g h
  induction a generalizing f g with
  | zero =>
    rw [h0, Nat.zero_add, LawfulFailure.pure_eq, pure_bind]
    exact congrArg (H.coins b >>= ·) (funext (h [] rfl))
  | succ a ih =>
    rw [Nat.succ_add, hs, hs (a + b)]
    simp only [bind_assoc, LawfulFailure.pure_eq, pure_bind]
    refine congrArg (bit >>= ·) (funext fun z => ?_)
    exact ih (fun x => f (z :: x)) (fun xy => g (z :: xy))
      (fun x hx y => h (z :: x) (by simp [hx]) y)

/-- This is an equality of the lifted computations, before evaluating any PMF. -/
theorem program_split {ops : ℕ} : SplitCoins (Program.handler (ops := ops)) := by
  refine split_of_cons handler_coins_zero
    (OptionT.lift (ProbOracleComp.sample (ProbComp.uniform Bool))) ?_
  intro n
  have e : Program.coins (n + 1) =
      ProbComp.uniform Bool >>= fun z => Program.coins n >>= fun xs => pure (z :: xs) := by
    simp [Program.coins, List.replicate_succ, List.mapM_cons]
  simp only [Program.handler, e, ProbOracleComp.sample_bind, ProbOracleComp.sample_pure,
    ← optionT_lift_bind, optionT_lift_pure]

open Samplers (block bit)

theorem block_left {w j k : ℕ} {x : List Bool} (hx : x.length = k * w)
    (y : List Bool) (hj : j < k) : block w (x ++ y) j = block w x j := by
  unfold block
  congr 1
  funext i
  have h : w * j + i.val < x.length := by
    rw [hx, Nat.mul_comm w]
    exact lt_of_lt_of_le (by rw [Nat.succ_mul]; exact Nat.add_lt_add_left i.isLt _)
      (Nat.mul_le_mul_right w hj)
  simp only [bit, List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem block_right {w k : ℕ} {x : List Bool} (hx : x.length = k * w)
    (y : List Bool) : block w (x ++ y) k = block w y 0 := by
  unfold block
  congr 1
  funext i
  simp [bit, List.getD_eq_getElem?_getD, Nat.mul_comm w k, ← hx,
    List.getElem?_append_right]

theorem upd_next {R : Type} (old : ℕ → R) (f : List Bool → R) (o k w : ℕ)
    (x y : List Bool) (hx : x.length = k * w) :
    upd (upd old o k (fun j => f (block w x j))) (o + k) 1 (fun j => f (block w y j)) =
      upd old o (k + 1) (fun j => f (block w (x ++ y) j)) := by
  funext r
  by_cases hr : r = o + k
  · subst r
    simp [upd, block_right hx]
  by_cases hi : o ≤ r ∧ r < o + k
  · rw [upd_out' (by omega), upd_in' hi.1 hi.2, upd_in' hi.1 (by omega),
      block_left hx y (by omega)]
  rw [upd_out' (by omega), upd_out' hi, upd_out' (by omega)]

variable {D : Dims} {κ S : ℕ}

/-- Before the first iteration no write has taken place. This matters when the
store has duplicate keys, since Rep constrains only the first lookup. -/
def partialWrite (D : Dims) (κ : ℕ) (p : (RB → ℕ → Rg D) × Store) (o k : ℕ)
    (g : ℕ → Rg D) : (RB → ℕ → Rg D) × Store :=
  if k = 0 then p else chain D κ p .ct o k g

theorem next_write (p : (RB → ℕ → Rg D) × Store) (o k w : ℕ) (f : List Bool → Rg D)
    (x y : List Bool) (hx : x.length = k * w) :
    (chain D κ (partialWrite D κ p o k (fun j => f (block w x j)))
      .ct (o + k) 1 (fun j => f (block w y j))).2 =
    (partialWrite D κ p o (k + 1) (fun j => f (block w (x ++ y) j))).2 := by
  have e := upd_next (p.1 .ct) f o k w x y hx
  simp only [partialWrite, Nat.succ_ne_zero, ite_false, chain]
  split
  · subst k
    have hz : upd (p.1 .ct) o 0 (fun j => f (block w x j)) = p.1 .ct := by
      funext r; simp [upd]
    rw [hz] at e
    rw [e]
  · simp only [Function.update_self, put_put', e]

/-- The empty update is literally redundant following another write to ct. -/
theorem empty_after (p : (RB → ℕ → Rg D) × Store) (o n : ℕ) (g : ℕ → Rg D)
    (a : ℕ) (h : ℕ → Rg D) :
    (chain D κ (chain D κ p .ct o n g) .ct a 0 h).2 = (chain D κ p .ct o n g).2 := by
  have e : ∀ u : ℕ → Rg D, upd u a 0 h = u := by intro u; funext r; simp [upd]
  simp only [chain, Function.update_self, put_put', e]

/-- Collapse the actual fold of one-ring calls to a single coin draw and
the original chain update. The starting ring offset need not be zero. -/
theorem run_tiles {p : (RB → ℕ → Rg D) × Store} {o w n : ℕ}
    {sz : Size} {body : Node} {env : String → ℕ}
    (h0 : H.coins 0 = pure []) (hs : SplitCoins H) (f : List Bool → Rg D)
    (hr : Rep D κ p.2 p.1) (hn : sz.eval κ env = n)
    (hz : n = 0 → ∀ g, (chain D κ p .ct o 0 g).2 = p.2)
    (step : ∀ k < n, ∀ q : (RB → ℕ → Rg D) × Store, Rep D κ q.2 q.1 →
      q.2.lookup "wC" = p.2.lookup "wC" →
      Node.run (explutCircuit S) κ H body (bindVar env "tile" k) q.2 =
        H.coins w >>= fun y => pure (chain D κ q .ct (o + k) 1 (fun j => f (block w y j))).2) :
    Node.run (explutCircuit S) κ H (.loop "tile" sz body) env p.2 =
      H.coins (n * w) >>= fun x => pure (chain D κ p .ct o n (fun j => f (block w x j))).2 := by
  let state := fun k x => partialWrite D κ p o k (fun j => f (block w x j))
  have rep : ∀ k x, Rep D κ (state k x).2 (state k x).1 := by
    intro k x
    unfold state partialWrite
    split
    · exact hr
    · exact chain_rep hr _ _ _ _
  have saved : ∀ k x, (state k x).2.lookup "wC" = p.2.lookup "wC" := by
    intro k x
    unfold state partialWrite
    split
    · rfl
    · exact chain_lookup _ _ _ _ _ (by intro b; cases b <;> decide)
  rw [Node.run_loop, hn]
  suffices h : ∀ k ≤ n,
      (List.range k).foldlM (fun s i => Node.run (explutCircuit S) κ H body (bindVar env "tile" i) s)
        p.2 = H.coins (k * w) >>= fun x => pure (state k x).2 by
    rw [h n le_rfl]
    refine congrArg (H.coins (n * w) >>= ·) (funext fun x => ?_)
    unfold state partialWrite
    split
    · rename_i he; rw [he, hz he]
    · rfl
  intro k hk
  induction k with
  | zero =>
    simp only [List.range_zero, List.foldlM_nil, Nat.zero_mul, h0, LawfulFailure.pure_eq, pure_bind]
    rfl
  | succ k ih =>
    simp only [List.range_succ, List.foldlM_append, ih (by omega), List.foldlM_cons,
      List.foldlM_nil, LawfulFailure.pure_eq, bind_pure, bind_assoc, pure_bind,
      step k hk _ (rep k _) (saved k _), Nat.succ_mul]
    apply hs
    intro x hx y
    unfold state
    rw [next_write p o k w f x y hx]

/-- Consecutive writes coalesce, including when the destination has a nonempty prefix. -/
theorem wr_append_at (a : Array ℕ) {o : ℕ} (ho : o ≤ a.size) (u v : List ℕ) :
    wr (wr a o u) (o + u.length) v = wr a o (u ++ v) := by
  have e : (a.toList.take o ++ u).length = o + u.length := by
    simp [Nat.min_eq_left ho]
  simp only [wr, List.toList_toArray, List.length_append]
  rw [List.take_left' e, ← List.drop_drop (j := o + u.length) (i := v.length),
    List.drop_left' e, List.drop_drop]
  simp only [List.append_assoc, Nat.add_assoc]

/-- A prefix of complete coin blocks is unaffected by the final draw. -/
theorem sample_succ {k w K : ℕ} (f : List Bool → ZMod (modQ K))
    (x y : List Bool) (hx : x.length = k * w) :
    sampleCoefs (k + 1) K 1 w f (x ++ y) =
      sampleCoefs k K 1 w f x ++ sampleCoefs 1 K 1 w f y := by
  simp only [sampleCoefs, Nat.one_mul, List.range_succ, List.map_append,
    List.map_cons, List.map_nil, block_right hx]
  congr 1
  apply List.map_congr_left
  intro i hi
  rw [block_left hx y (List.mem_range.mp hi)]

/-- Run any one-word sampler consecutively. The conclusion identifies the
entire store, preserving the prefix and suffix of the destination. A positive
length ensures at least one actual put, even for stores with duplicate keys. -/
theorem run_coefficients_core {impl : Implementation} {env : String → ℕ} {s : Store}
    {a : Array ℕ} {op : Op} {ps : List Size} {ins : List Ref} {r : Ref} {sz : Size}
    {i : String} {n o w K : ℕ} (h0 : H.coins 0 = pure []) (hs : SplitCoins H)
    (f : List Bool → ZMod (modQ K)) (hn : sz.eval κ env = n) (hp : 0 < n)
    (ha : s.lookup r.buf = some a)
    (hfit : o + n ≤ a.size)
    (call : ∀ j < n, ∀ (t : Store) (a' : Array ℕ), t.lookup r.buf = some a' → a'.size = a.size →
      (∀ b, b ≠ r.buf → t.lookup b = s.lookup b) →
      Node.run impl κ H (.call op ps ins [r]) (bindVar env i j) t =
        H.coins w >>= fun cs => pure (t.put r.buf (wr a' (o + j) (sampleCoefs 1 K 1 w f cs)))) :
    Node.run impl κ H (.loop i sz (.call op ps ins [r])) env s =
      H.coins (n * w) >>= fun x => pure (s.put r.buf (wr a o (sampleCoefs n K 1 w f x))) := by
  let arr := fun k x => wr a o (sampleCoefs k K 1 w f x)
  let state := fun k x => if k = 0 then s else s.put r.buf (arr k x)
  have len (k : ℕ) (x : List Bool) : (sampleCoefs k K 1 w f x).length = k := by
    simp [sampleCoefs]
  have lookup (k : ℕ) (x : List Bool) : (state k x).lookup r.buf = some (arr k x) := by
    unfold state
    split
    · subst k
      simp [ha, arr, wr, sampleCoefs]
    · exact lookup_put_self' _ _ _ (by simp [ha])
  have step (k : ℕ) (hk : k < n) (x : List Bool) :
      Node.run impl κ H (.call op ps ins [r]) (bindVar env i k) (state k x) =
        H.coins w >>= fun y =>
          pure ((state k x).put r.buf (wr (arr k x) (o + k) (sampleCoefs 1 K 1 w f y))) := by
    have size : (arr k x).size = a.size := size_wr _ _ _ (by rw [len]; omega)
    apply call k hk _ _ (lookup k x) size
    intro b hb'
    unfold state
    split
    · rfl
    · exact lookup_put_ne' _ _ _ _ hb'
  rw [Node.run_loop, hn]
  suffices loop : ∀ k ≤ n,
      (List.range k).foldlM (fun t j => Node.run impl κ H (.call op ps ins [r])
        (bindVar env i j) t) s = H.coins (k * w) >>= fun x => pure (state k x) by
    rw [loop n le_rfl]
    simp only [state, hp.ne', ite_false, arr]
  intro k hk
  induction k with
  | zero =>
    simp only [List.range_zero, List.foldlM_nil, Nat.zero_mul, h0, LawfulFailure.pure_eq, pure_bind]
    rfl
  | succ k ih =>
    simp only [List.range_succ, List.foldlM_append, ih (by omega), List.foldlM_cons,
      List.foldlM_nil, LawfulFailure.pure_eq, bind_pure, bind_assoc, pure_bind,
      step k hk, Nat.succ_mul]
    apply hs
    intro x hx y
    have e := wr_append_at a (o := o) (by omega)
      (sampleCoefs k K 1 w f x) (sampleCoefs 1 K 1 w f y)
    rw [len, ← sample_succ f x y hx] at e
    simp only [state, arr, e, Nat.succ_ne_zero, ite_false]
    split <;> simp only [put_put']

theorem run_coefficients {impl : Implementation} {env : String → ℕ} {s : Store}
    {a : Array ℕ} {b : Buffer} {op : Op} {ps : List Size} {r : Ref} {sz : Size}
    {i : String} {n o w K : ℕ} (h0 : H.coins 0 = pure []) (hs : SplitCoins H)
    (f : List Bool → ZMod (modQ K)) (hn : sz.eval κ env = n) (hp : 0 < n)
    (ha : s.lookup r.buf = some a) (hb : impl.buffer? r.buf = some b)
    (hfit : o + n ≤ a.size)
    (hi : ∀ j < n, r.idx.eval κ (bindVar env i j) = o + j)
    (hw : ∀ j < n, b.width.eval κ (bindVar env i j) = K)
    (hin : op.component.inputs = []) (hout : op.component.outputs.length = 1)
    (hreq : ∀ j < n, op.component.require (pvOf κ (bindVar env i j) ps) [] = true)
    (hrand : ∀ j < n, op.component.randAt (pvOf κ (bindVar env i j) ps) = w)
    (hmean : ∀ j < n, ∀ cs, op.component.meaning (pvOf κ (bindVar env i j) ps) [] cs =
      [sampleCoefs 1 K 1 w f cs]) :
    Node.run impl κ H (.loop i sz (.call op ps [] [r])) env s =
      H.coins (n * w) >>= fun x => pure (s.put r.buf (wr a o (sampleCoefs n K 1 w f x))) := by
  refine run_coefficients_core h0 hs f hn hp ha hfit ?_
  intro k hk t a' ht size _
  have len (cs : List Bool) : (sampleCoefs 1 K 1 w f cs).length = 1 := rfl
  rw [run_call_0_1 impl κ H (Y := sampleCoefs 1 K 1 w f) hin hout (hreq k hk)
      (hmean k hk) ht hb (fun cs => by rw [hi k hk, len, size]; omega)
      (fun cs y hy => by rw [hw k hk]; exact sampleCoefs_lt_sf _ _ _ _ _ _ y hy),
      hrand k hk, hi k hk]

end Tiles

section Sites
variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (κ S : ℕ) (H : Handler m)

/-- **Per-coefficient `CBD(η)` tiles**: the same coins and the same write as one call
`SampleCBD⟨n, N, K, eta⟩` at ring offset `o`. -/
theorem run_cbdCoefTiles (h0 : H.coins 0 = pure []) (hs : Tiles.SplitCoins H)
    {sz base : Size} {o n : ℕ}
    {p : (RB → ℕ → Rg (dims S κ)) × Store} (hr : Rep (dims S κ) κ p.2 p.1)
    (hn : sz.eval κ (envG S κ) = n)
    (hbase : ∀ k j, base.eval κ (bindVar (bindVar (envG S κ) "tile" k) "ci" j) = o * (dims S κ).N)
    (hb : o + n ≤ RB.ct.len (dims S κ) κ)
    (hz : n = 0 → ∀ g, (chain (dims S κ) κ p .ct o 0 g).2 = p.2) :
    Node.run (explutCircuit S) κ H (cbdCoefTiles sz base) (envG S κ) p.2 =
      H.coins (n * ((dims S κ).N * (Samplers.eta S κ + Samplers.eta S κ))) >>= fun x =>
        pure (chain (dims S κ) κ p .ct o n (fun j =>
          Samplers.cbdRing (dims S κ) (Samplers.eta S κ)
            (Samplers.block ((dims S κ).N * (Samplers.eta S κ + Samplers.eta S κ)) x j))).2 := by
  unfold cbdCoefTiles
  refine Tiles.run_tiles h0 hs (Samplers.cbdRing _ _) hr hn hz ?_
  intro k hk q hq _
  have bound : o + k + 1 ≤ RB.ct.len (dims S κ) κ := by omega
  have pv (j : ℕ) : pvOf κ (bindVar (bindVar (envG S κ) "tile" k) "ci" j) [1, 1, "K", "eta"] =
      [1, 1, (dims S κ).K, Samplers.eta S κ] := by
    simp [pvOf, Size.eval, bindVar, envE_K, envE_eta]
  have inner := Tiles.run_coefficients (κ := κ) (env := bindVar (envG S κ) "tile" k) (i := "ci")
    (sz := "N") (op := ⟨SampleCBD, SampleCBD.tm⟩) (ps := [1, 1, "K", "eta"])
    (r := ⟨RB.ct.name, ⟨base, [("tile", "N"), ("ci", 1)]⟩⟩)
    (n := (dims S κ).N) (w := Samplers.eta S κ + Samplers.eta S κ) (o := (o + k) * (dims S κ).N)
    h0 hs (cbdCoef (dims S κ).K (Samplers.eta S κ))
    (by simp [Size.eval, bindVar, envE_N]) (dims S κ).N_pos (hq .ct) (RB.buffer S .ct)
    (by
      simpa only [List.size_toArray, length_rlistE, Nat.succ_mul] using
        Nat.mul_le_mul_right (dims S κ).N bound)
    (by
      intro j _
      simp only [Index.eval, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, hbase k j]
      simp [Size.eval, bindVar, envE_N]
      ring)
    (by intro j _; simp [Size.eval, bindVar, envE_K]) rfl rfl (fun _ _ => rfl)
    (fun j _ => by
      rw [pv]
      exact (randAt_CBD 1 1 (dims S κ).K (Samplers.eta S κ)).trans (by ring))
    (fun j _ cs => by
      rw [pv]
      show [sampleCoefs 1 (dims S κ).K 1 (2 * Samplers.eta S κ)
        (cbdCoef (dims S κ).K (Samplers.eta S κ)) cs] = _
      rw [two_mul])
  refine inner.trans ?_
  refine congrArg (H.coins ((dims S κ).N * (Samplers.eta S κ + Samplers.eta S κ)) >>= ·)
    (funext fun x => ?_)
  have e : sampleCoefs (dims S κ).N (dims S κ).K 1 (Samplers.eta S κ + Samplers.eta S κ)
      (cbdCoef (dims S κ).K (Samplers.eta S κ)) x = rlist (dims S κ).N (dims S κ).K 1
      (fun j => Samplers.cbdRing (dims S κ) (Samplers.eta S κ)
        (Samplers.block ((dims S κ).N * (Samplers.eta S κ + Samplers.eta S κ)) x j)) :=
    sampleCoefs_eq (dims S κ) 1 _ (Samplers.cbdCoef (dims S κ).q (Samplers.eta S κ)) x
  rw [e, wr_rlist _ _ bound]
  rfl

/-- Site 4: the error rings `ct[0, BC)`, one coefficient per call. -/
theorem run_cbdTiles (h0 : H.coins 0 = pure []) (hs : Tiles.SplitCoins H)
    {p : (RB → ℕ → Rg (dims S κ)) × Store} (hr : Rep (dims S κ) κ p.2 p.1) :
    Node.run (explutCircuit S) κ H cbdTiles (envG S κ) p.2 =
      H.coins (BC (dims S κ) * ((dims S κ).N * (Samplers.eta S κ + Samplers.eta S κ))) >>=
        fun x => pure (chain (dims S κ) κ p .ct 0 (BC (dims S κ)) (fun j =>
          Samplers.cbdRing (dims S κ) (Samplers.eta S κ)
            (Samplers.block ((dims S κ).N * (Samplers.eta S κ + Samplers.eta S κ)) x j))).2 := by
  unfold cbdTiles
  refine run_cbdCoefTiles κ S H h0 hs hr (envE_BC S κ) (fun _ _ => by simp [Size.eval])
    (by elay) ?_
  have hp := (dims S κ).K_pos
  unfold BC
  omega

/-- The flooding block always fits strictly below the modulus width. -/
theorem flood_lt_K (S κ : ℕ) : floodBits S κ < (dims S κ).K := by
  change 16 * unit S κ < 8 * volume S κ
  have : 16 * unit S κ ≤ volume S κ := by rw [Nat.mul_comm]; unfold volume; exact Nat.mul_le_mul_left _ (by unfold logUnit; omega)
  have := sixteen_le_unit S κ
  omega

/-- Both input words come from the unwritten ciphertext serialization buffer. -/
theorem run_padded {env : String → ℕ} {s : Store} {r : Ref} {a : Array ℕ}
    {b : Buffer} {j : ℕ}
    (hc : s.lookup "wC" = some (Array.replicate (envG S κ "Lct") 0))
    (ha : s.lookup r.buf = some a) (hb : (explutCircuit S).buffer? r.buf = some b)
    (hi : r.idx.eval κ env = j) (hfit : j < a.size)
    (hw : b.width.eval κ env = (dims S κ).K)
    (pv : pvOf κ env ["K", "fl"] = [(dims S κ).K, floodBits S κ]) :
    Node.run (explutCircuit S) κ H (.call ⟨PaddedFlood, PaddedFlood.tm⟩ ["K", "fl"]
        [⟨"wC", ⟨0, []⟩⟩, ⟨"wC", ⟨0, []⟩⟩] [r]) env s =
      H.coins (floodBits S κ) >>= fun y =>
        pure (s.put r.buf (wr a j (sampleCoefs 1 (dims S κ).K 1 (floodBits S κ)
          (floodCoef (dims S κ).K (floodBits S κ)) y))) := by
  have hK : (dims S κ).K ≤ envG S κ "Lct" := by
    rw [envE_Lct]
    exact (Nat.le_mul_of_pos_left _ (dims S κ).N_pos).trans
      (Nat.le_mul_of_pos_left _ (by unfold Cc; omega))
  have hB := flood_lt_K S κ
  let src : Ref := ⟨"wC", ⟨0, []⟩⟩
  have hsrc : src.idx.eval κ env = 0 := by simp [src, Index.eval, Size.eval]
  have bits (n : ℕ) : ∀ x ∈ ((Array.replicate (envG S κ "Lct") (0:ℕ)).toList.drop
      (src.idx.eval κ env)).take n, x < 2 ^ (1:ℕ) := by
    intro x hx
    have hx' := List.mem_of_mem_drop (List.mem_of_mem_take hx)
    simp at hx'
    rw [hx'.2]
    decide
  have call := run_call_2_1 (explutCircuit S) κ H (op := ⟨PaddedFlood, PaddedFlood.tm⟩)
    (ps := ["K", "fl"]) (env := env) (r0 := src) (r1 := src) (r := r)
    (p0 := pt "dst" "K" 1) (p1 := pt "src" "B" 1)
    (Y := sampleCoefs 1 (dims S κ).K 1 (floodBits S κ) (floodCoef (dims S κ).K (floodBits S κ)))
    rfl rfl hc (by rw [pv, hsrc, Nat.zero_add, Array.size_replicate]; exact hK) (bits _)
    hc (by rw [pv, hsrc, Nat.zero_add, Array.size_replicate]; exact hB.le.trans hK) (bits _)
    rfl (fun cs => by rw [pv]; exact PaddedFlood.meaning hB _ cs) ha hb
    (fun cs => by rw [hi]; exact hfit)
    (fun cs y hy => by rw [hw]; exact sampleCoefs_lt_sf _ _ _ _ _ _ y hy)
  rw [pv, hi] at call
  exact call

/-- Partition any contiguous flooding block into scalar draws. A preceding
write to ct justifies the empty case, including the two κ-indexed blocks at κ = 0. -/
theorem run_floodTiles (h0 : H.coins 0 = pure []) (hs : Tiles.SplitCoins H)
    {sz : Size} {start : String} {o n : ℕ}
    {p : (RB → ℕ → Rg (dims S κ)) × Store} (hr : Rep (dims S κ) κ p.2 p.1)
    (hc : p.2.lookup "wC" = some (Array.replicate (envG S κ "Lct") 0))
    (hn : sz.eval κ (envG S κ) = n) (ho : envG S κ start = o) (hstart : start ≠ "tile")
    (hci : start ≠ "ci")
    (hb : o + n ≤ RB.ct.len (dims S κ) κ)
    (hz : ∀ g, (chain (dims S κ) κ p .ct o 0 g).2 = p.2) :
    Node.run (explutCircuit S) κ H (floodTiles sz start) (envG S κ) p.2 =
      H.coins (n * ((dims S κ).N * floodBits S κ)) >>= fun x =>
        pure (chain (dims S κ) κ p .ct o n (fun j =>
          Samplers.floodRingOf (dims S κ) (floodBits S κ)
            (Samplers.block ((dims S κ).N * floodBits S κ) x j))).2 := by
  unfold floodTiles
  refine Tiles.run_tiles h0 hs (Samplers.floodRingOf _ _) hr hn (fun _ => hz) ?_
  intro k hk q hq saved
  let D := dims S κ
  let B := floodBits S κ
  let env := bindVar (envG S κ) "tile" k
  have bound : o + k + 1 ≤ RB.ct.len (dims S κ) κ := by omega
  have pv (j : ℕ) : pvOf κ (bindVar env "ci" j) ["K", "fl"] = [D.K, B] := by
    simp [pvOf, Size.eval, env, bindVar, envE_K, envE_fl, D, B]
  have inner := Tiles.run_coefficients_core (impl := explutCircuit S) (κ := κ) (env := env) (i := "ci") (sz := "N")
    (op := ⟨PaddedFlood, PaddedFlood.tm⟩) (ps := ["K", "fl"])
    (ins := [⟨"wC", ⟨0, []⟩⟩, ⟨"wC", ⟨0, []⟩⟩])
    (r := ⟨RB.ct.name, ⟨.mul (.var start) "N", [("tile", "N"), ("ci", 1)]⟩⟩)
    (n := D.N) (w := B) (o := (o + k) * D.N) h0 hs (floodCoef D.K B)
    (by simp [Size.eval, env, bindVar, envE_N, D]) D.N_pos (hq .ct)
    (by
      simpa only [List.size_toArray, length_rlistE, Nat.succ_mul] using
        Nat.mul_le_mul_right D.N bound)
    (by
      intro j hj t a ht size keep
      refine run_padded κ S H (by rw [keep "wC" (by change "wC" ≠ "ct"; decide), saved, hc]) ht (RB.buffer S .ct)
        ?_ ?_ (by simp [Size.eval, env, bindVar, envE_K]) (pv j)
      · simp [Index.eval, Size.eval, env, bindVar, envE_N, hstart, hci, ho, D]
        ring
      · rw [size, List.size_toArray, length_rlistE]
        have h := Nat.mul_le_mul_right D.N bound
        rw [Nat.succ_mul] at h
        exact lt_of_lt_of_le (Nat.add_lt_add_left hj _) h)
  refine inner.trans ?_
  refine congrArg (H.coins (D.N * B) >>= ·) (funext fun x => ?_)
  have e : sampleCoefs D.N D.K 1 B (floodCoef D.K B) x = rlist D.N D.K 1
      (fun j => Samplers.floodRingOf D B (Samplers.block (D.N * B) x j)) :=
    sampleCoefs_eq D 1 B (Samplers.floodCoef D B) x
  rw [e, wr_rlist _ _ bound]
  rfl
end Sites

section Run

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (κ S : ℕ) (H : Handler m)

set_option maxHeartbeats 600000 in
theorem sampStmt (h0 : H.coins 0 = pure []) (hs : Tiles.SplitCoins H) : SampStmt κ m S H := by
  intro s1 σ hrep hone hc
  have nw : ∀ b : RB, b.name ≠ "wC" := by intro b; cases b <;> decide
  have hK := envE_K S κ
  have hN := envE_N S κ
  refine ⟨fun c0 c1 c2 c3 c4 c5 c6 c7 => (sampP κ S (σ, s1) c0 c1 c2 c3 c4 c5 c6 c7).2,
    fun c0 c1 c2 c3 c4 c5 c6 c7 => ⟨(sampP κ S (σ, s1) c0 c1 c2 c3 c4 c5 c6 c7).1, ?_, ?_, ?_, ?_, ?_, ?_⟩,
    fun α k => ?_⟩
  · simp only [sampP]
    repeat' apply chain_rep
    exact hrep
  · simp [sampP]
  · simp [sampP, hone]
  · intro r hr
    simp only [sampP, ne_eq, reduceCtorEq, not_false_eq_true, chain_ne, chain_self]
    interval_cases r
    · rw [upd_out' (by omega), upd_in' (by omega) (by omega)]; rfl
    · rw [upd_in' (by omega) (by omega), hone]; rfl
  · intro r hr
    simp only [sampP, ne_eq, reduceCtorEq, not_false_eq_true, chain_ne, chain_self]
    exact ct_regions _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      (fun r hr => getD_blocksOf _ _ _ _ _ hr) (fun r hr => getD_blocksOf _ _ _ _ _ hr)
      (fun r hr => getD_blocksOf _ _ _ _ _ hr) (fun r hr => getD_blocksOf _ _ _ _ _ hr)
      (fun r hr => getD_blocksOf _ _ _ _ _ hr) (fun r hr => getD_blocksOf _ _ _ _ _ hr) rfl r hr
  · intro x hx
    simp only [sampP, chain_lookup _ _ _ _ _ hx]
  · have hrep0 : Rep (dims S κ) κ (σ, s1).2 (σ, s1).1 := hrep
    have pv : ∀ (n : Size) (v : ℕ) (B : String) (w : ℕ), n.eval κ (envG S κ) = v →
        envG S κ B = w → pvOf κ (envG S κ) [n, "N", "K", .var B] = [v, (dims S κ).N, (dims S κ).K, w] :=
      fun n v B w h1 h2 => by simp [pvOf, Size.eval, h1, h2, hN, hK]
    have he := envE_eta S κ
    show (Node.runAll (explutCircuit S) κ H [_, _, _, _, _, _, _, _, _] (envG S κ) s1 >>= k) = _
    refine step_coins' κ S H (run_cbd κ S H (p := (σ, s1)) (bo := .sv) (oo := 0) (n := 1) hrep
      (pv 1 1 "eta" _ rfl he) (by ring) (idxZ κ _ _) (by elay) hK) (fun c0 => ?_)
    let v := fun r => Samplers.cbdRing (dims S κ) (Samplers.eta S κ)
      (Samplers.block ((dims S κ).N * (Samplers.eta S κ + Samplers.eta S κ)) c0 r)
    let p1 := chain (dims S κ) κ (σ, s1) .sv 0 1 v
    have hr1 : Rep (dims S κ) κ p1.2 p1.1 := chain_rep hrep0 .sv 0 1 v
    refine step_pure' κ S H (rcopy (b0 := .one) (bo := .sv) (o0 := 0) (oo := 1) (n := 1) S H
      hr1 (by simp [Size.eval, hN]) (idxZ κ _ _) (by elay)
      (by simp [Index.eval, Size.eval, hN]) (by elay) hK) ?_
    have hr2 := chain_rep hr1 .sv 1 1 (fun r => p1.1 .one (0 + r))
    let p2 := chain (dims S κ) κ p1 .sv 1 1 (fun r => p1.1 .one (0 + r))
    let p3 := fun x => chain (dims S κ) κ p2 .ct 0 (BC (dims S κ)) (fun j =>
      Samplers.cbdRing (dims S κ) (Samplers.eta S κ)
        (Samplers.block ((dims S κ).N * (Samplers.eta S κ + Samplers.eta S κ)) x j))
    refine step_coins' κ S H (s := p2.2) (F := fun x => (p3 x).2)
      (run_cbdTiles κ S H h0 hs hr2) (fun c1 => ?_)
    refine step_coins' κ S H (run_cbdCoefTiles κ S H h0 hs (sz := .mul "J2" "C2")
      (base := .mul "ch" "N") (o := ch (dims S κ)) (n := J2 (dims S κ) * C2 (dims S κ))
      (chain_rep hr2 _ _ _ _)
      (by simp [Size.eval, envE_J2, envE_C2])
      (fun _ _ => by simp [Size.eval, bindVar, envE_ch, hN]) (by elay)
      (fun _ => Tiles.empty_after _ _ _ _ _)) (fun c2 => ?_)
    refine step_coins' κ S H (run_floodTiles κ S H h0 hs (sz := .mul "b" "CD")
      (n := (dims S κ).b * CD (dims S κ)) (chain_rep (chain_rep hr2 _ _ _ _) _ _ _ _)
      (by simp only [p3, p2, p1, chain_lookup _ _ _ _ _ nw, hc])
      (by simp [Size.eval, envE_b, envE_CD]) (envE_cca S κ) (by decide) (by decide) (by elay)
      (Tiles.empty_after _ _ _ _ _)) (fun c3 => ?_)
    refine step_coins' κ S H (run_floodTiles κ S H h0 hs (sz := .mul .kappa "C2")
      (n := κ * C2 (dims S κ)) (chain_rep (chain_rep (chain_rep hr2 _ _ _ _) _ _ _ _) _ _ _ _)
      (by simp only [p3, p2, p1, chain_lookup _ _ _ _ _ nw, hc])
      (by simp [Size.eval, envE_C2]) (envE_ccb S κ) (by decide) (by decide) (by elay)
      (Tiles.empty_after _ _ _ _ _)) (fun c4 => ?_)
    refine step_coins' κ S H (run_floodTiles κ S H h0 hs (sz := .mul .kappa "CD")
      (n := κ * CD (dims S κ)) (chain_rep (chain_rep (chain_rep (chain_rep hr2 _ _ _ _) _ _ _ _) _ _ _ _) _ _ _ _)
      (by simp only [p3, p2, p1, chain_lookup _ _ _ _ _ nw, hc])
      (by simp [Size.eval, envE_CD]) (envE_cci S κ) (by decide) (by decide) (by elay)
      (Tiles.empty_after _ _ _ _ _)) (fun c5 => ?_)
    refine step_coins' κ S H (run_floodTiles κ S H h0 hs (sz := "C2")
      (n := C2 (dims S κ))
      (chain_rep (chain_rep (chain_rep (chain_rep (chain_rep hr2 _ _ _ _) _ _ _ _) _ _ _ _) _ _ _ _) _ _ _ _)
      (by simp only [p3, p2, p1, chain_lookup _ _ _ _ _ nw, hc])
      (envE_C2 S κ) (envE_cc0 S κ) (by decide) (by decide) (by elay)
      (Tiles.empty_after _ _ _ _ _)) (fun c6 => ?_)
    refine step_coins' κ S H (run_cbd κ S H (bo := .ct) (oo := ccm (dims S κ) κ) (n := 1)
      (chain_rep (chain_rep (chain_rep (chain_rep (chain_rep (chain_rep hr2 _ _ _ _) _ _ _ _) _ _ _ _) _ _ _ _) _ _ _ _) _ _ _ _)
      (pv 1 1 "eta" _ rfl he) (by ring)
      (by rw [idxM κ _ _ _ hN, envE_ccm]) (by elay) hK) (fun c7 => ?_)
    simp only [Node.runAll_nil, LawfulFailure.pure_eq, pure_bind]
    rfl

end Run

end AdvancedCryptography.ExpLUT.Arch.EncRun

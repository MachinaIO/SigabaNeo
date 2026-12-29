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

theorem sampStmt : SampStmt κ m S H := by
  intro s1 σ hrep hone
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
    have hb := chain_rep hrep0
    have pv : ∀ (n : Size) (v : ℕ) (B : String) (w : ℕ), n.eval κ (envG S κ) = v →
        envG S κ B = w → pvOf κ (envG S κ) [n, "N", "K", .var B] = [v, (dims S κ).N, (dims S κ).K, w] :=
      fun n v B w h1 h2 => by simp [pvOf, Size.eval, h1, h2, hN, hK]
    have he := envE_eta S κ
    have hf := envE_fl S κ
    show (Node.runAll (explutCircuit S) κ H [_, _, _, _, _, _, _, _, _] (envG S κ) s1 >>= k) = _
    refine step_coins' κ S H (run_cbd κ S H (p := (σ, s1)) (bo := .sv) (oo := 0) (n := 1) hrep
      (pv 1 1 "eta" _ rfl he) (by ring) (idxZ κ _ _) (by elay) hK) (fun c0 => ?_)
    refine step_pure' κ S H (rcopy (b0 := .one) (bo := .sv) (o0 := 0) (oo := 1) (n := 1) S H
      (hb _ _ _ _) (by simp [Size.eval, hN]) (idxZ κ _ _) (by elay)
      (by simp [Index.eval, Size.eval, hN]) (by elay) hK) ?_
    refine step_coins' κ S H (run_cbd κ S H (bo := .ct) (oo := 0) (n := BC (dims S κ))
      (chain_rep (chain_rep hrep0 _ _ _ _) _ _ _ _)
      (pv "BC" _ "eta" _ (envE_BC S κ) he) (by ring) (idxZ κ _ _) (by elay) hK) (fun c1 => ?_)
    refine step_coins' κ S H (run_cbd κ S H (bo := .ct) (oo := ch (dims S κ))
      (n := J2 (dims S κ) * C2 (dims S κ))
      (chain_rep (chain_rep (chain_rep hrep0 _ _ _ _) _ _ _ _) _ _ _ _)
      (pv (.mul "J2" "C2") _ "eta" _ (by simp [Size.eval, envE_J2, envE_C2]) he) (by ring)
      (by rw [idxM κ _ _ _ hN, envE_ch]) (by elay) hK) (fun c2 => ?_)
    refine step_coins' κ S H (run_flood κ S H (bo := .ct) (oo := cca (dims S κ))
      (n := (dims S κ).b * CD (dims S κ))
      (chain_rep (chain_rep (chain_rep (chain_rep hrep0 _ _ _ _) _ _ _ _) _ _ _ _) _ _ _ _)
      (pv (.mul "b" "CD") _ "fl" _ (by simp [Size.eval, envE_b, envE_CD]) hf) (by ring)
      (by rw [idxM κ _ _ _ hN, envE_cca]) (by elay) hK) (fun c3 => ?_)
    refine step_coins' κ S H (run_flood κ S H (bo := .ct) (oo := ccb (dims S κ))
      (n := κ * C2 (dims S κ))
      (chain_rep (chain_rep (chain_rep (chain_rep (chain_rep hrep0 _ _ _ _) _ _ _ _) _ _ _ _) _ _ _ _)
        _ _ _ _)
      (pv (.mul .kappa "C2") _ "fl" _ (by simp [Size.eval, envE_C2]) hf) (by ring)
      (by rw [idxM κ _ _ _ hN, envE_ccb]) (by elay) hK) (fun c4 => ?_)
    refine step_coins' κ S H (run_flood κ S H (bo := .ct) (oo := cci (dims S κ) κ)
      (n := κ * CD (dims S κ))
      (chain_rep (chain_rep (chain_rep (chain_rep (chain_rep (chain_rep hrep0 _ _ _ _) _ _ _ _)
        _ _ _ _) _ _ _ _) _ _ _ _) _ _ _ _)
      (pv (.mul .kappa "CD") _ "fl" _ (by simp [Size.eval, envE_CD]) hf) (by ring)
      (by rw [idxM κ _ _ _ hN, envE_cci]) (by elay) hK) (fun c5 => ?_)
    refine step_coins' κ S H (run_flood κ S H (bo := .ct) (oo := cc0 (dims S κ) κ)
      (n := C2 (dims S κ))
      (chain_rep (chain_rep (chain_rep (chain_rep (chain_rep (chain_rep (chain_rep hrep0 _ _ _ _)
        _ _ _ _) _ _ _ _) _ _ _ _) _ _ _ _) _ _ _ _) _ _ _ _)
      (pv "C2" _ "fl" _ (envE_C2 S κ) hf) (by ring)
      (by rw [idxM κ _ _ _ hN, envE_cc0]) (by elay) hK) (fun c6 => ?_)
    refine step_coins' κ S H (run_cbd κ S H (bo := .ct) (oo := ccm (dims S κ) κ) (n := 1)
      (chain_rep (chain_rep (chain_rep (chain_rep (chain_rep (chain_rep (chain_rep (chain_rep
        hrep0 _ _ _ _) _ _ _ _) _ _ _ _) _ _ _ _) _ _ _ _) _ _ _ _) _ _ _ _) _ _ _ _)
      (pv 1 1 "eta" _ rfl he) (by ring)
      (by rw [idxM κ _ _ _ hN, envE_ccm]) (by elay) hK) (fun c7 => ?_)
    simp only [Node.runAll_nil, LawfulFailure.pure_eq, pure_bind]
    rfl

end Run

end AdvancedCryptography.ExpLUT.Arch.EncRun

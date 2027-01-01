import PE.ExpLUT.RunEncBody

/-!
# Running `enc`: `c₀`, `c_m` and the output
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 10000

namespace AdvancedCryptography.ExpLUT.Arch.EncRun

open SigabaNeo.Circuit.Ops SigabaNeo.Circuit.RingOps SigabaNeo.Circuit.Run

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (κ S : ℕ) (H : Handler m) (hH0 : H.coins 0 = pure [])

omit [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m] in
theorem idxT (env : String → ℕ) (D : Dims) : ({ base := 0, terms := [] } : Index).eval κ env = 0 * D.N := by
  simp [Index.eval, Size.eval]

omit [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m] in
theorem idxB (env : String → ℕ) (D : Dims) (x : String) (o : ℕ) (hx : env x = o) (hN : env "N" = D.N) :
    ({ base := (.mul x "N"), terms := [] } : Index).eval κ env = o * D.N := by
  simp [Index.eval, Size.eval, hx, hN]

theorem upd_congr' {α : Type*} {f : ℕ → α} {o n : ℕ} {g g' : ℕ → α} (h : ∀ r < n, g r = g' r) :
    upd f o n g = upd f o n g' := by
  funext x
  simp only [upd]
  split_ifs with hx
  · exact h _ (by omega)
  · rfl

/-- The value of `acc`. -/
def accOf (D : Dims) (μ : Bool) : Rg D :=
  if μ then algebraMap (ZMod D.q) (Rg D) (2 ^ (D.K - 1)) else 0

omit [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m] in
theorem meaning_EncBit (D : Dims) (μ : Bool) (cs : List Bool) :
    EncBit.meaning [D.N, D.K] [[if μ then 1 else 0]] cs = [rlist D.N D.K 1 fun _ => accOf D μ] := by
  cases μ
  · show [rcoefs D.N D.K 0] = _
    rw [rlist_one]; rfl
  · show [rcoefs D.N D.K (algebraMap (ZMod (modQ D.K)) (RR D.N D.K) (2 ^ (D.K - 1)))] = _
    rw [rlist_one]; rfl

theorem tl_tail_eq (D : Dims) (mp : ℕ → Rg D) (μ : Bool) (sx : Rg D) (ct : ℕ → Rg D) :
    tail D κ mp μ sx ct =
      upd (upd ct (cc0 D κ) (C2 D) fun c =>
          (vecMatF D mp 2 (C2 D) (svF D sx) (oA0 D κ) c - scaleGF D (oneF D) (svF D sx) c) +
            ct (cc0 D κ + c)) (ccm D κ) 1 fun _ =>
        (vecMatF D mp 2 1 (svF D sx) (od D κ) 0 +
          (upd ct (cc0 D κ) (C2 D) fun c =>
            (vecMatF D mp 2 (C2 D) (svF D sx) (oA0 D κ) c - scaleGF D (oneF D) (svF D sx) c) +
              ct (cc0 D κ + c)) (ccm D κ)) + accOf D μ := rfl

local notation "DD" => dims S κ

include hH0 in
theorem tailStmt : TailStmt κ m S H := by
  intro s0 s mp sx ct μ hmu ⟨σ, hrep, hmp, hsv, hone, hct, hlk⟩
  have hK := envE_K S κ
  have hN := envE_N S κ
  -- the value of `acc`
  refine ex_out (Q := fun s' => Inv DD κ s0 s' mp sx (tail DD κ mp μ sx ct))
    (out_VecMat (mm := 2) (n := C2 DD) (b0 := .sv) (b1 := .mpk) (bo := .x1) (o0 := 0)
      (o1 := oA0 DD κ) (oo := 0) hH0
      (svF DD sx) (fun r => mp (oA0 DD κ + r)) hrep
      (by simp [pvOf, Size.eval, envE_C2, envE_N, envE_K]) hK (idxT κ _ _) (by elay)
      (idxB κ _ _ _ _ (envE_oA0 S κ) hN) (by elay) (idxT κ _ _) (by elay)
      (fun r _ => by rw [hsv, Nat.zero_add]) (fun r _ => by rw [hmp])) fun s1 hrep1 hlk1 => ?_
  refine ex_out (out_ScaleG (mm := 1) (b0 := .one) (b1 := .sv) (bo := .g2) (o0 := 0) (o1 := 0)
      (oo := 0) hH0 (oneF DD) (svF DD sx) hrep1
      (by simp [pvOf, Size.eval, envE_N, envE_K]) hK (idxT κ _ _) (by elay)
      (idxT κ _ _) (by elay) (idxT κ _ _) (by elay)
      (fun r _ => by simp [hone]) (fun r _ => by simp [hsv])) fun s2 hrep2 hlk2 => ?_
  refine ex_out (out_RSub (n := C2 DD) (b0 := .x1) (b1 := .g2) (bo := .x1) (o0 := 0) (o1 := 0)
      (oo := 0) hH0 (vecMatF DD mp 2 (C2 DD) (svF DD sx) (oA0 DD κ)) (scaleGF DD (oneF DD) (svF DD sx)) hrep2
      (by simp [pvOf, Size.eval, envE_C2, envE_N, envE_K]) hK (idxT κ _ _) (by elay)
      (idxT κ _ _) (by elay) (idxT κ _ _) (by elay)
      (fun r hr => by
        simp only [Function.update_of_ne (show RB.x1 ≠ RB.g2 by decide), Function.update_self]
        exact upd_in _ _ hr)
      (fun r hr => by
        simp only [Function.update_self]
        exact upd_in _ _ (by elay))) fun s3 hrep3 hlk3 => ?_
  refine ex_out (out_RAdd (n := C2 DD) (b0 := .x1) (b1 := .ct) (bo := .ct) (o0 := 0)
      (o1 := cc0 DD κ) (oo := cc0 DD κ) hH0
      (fun c => vecMatF DD mp 2 (C2 DD) (svF DD sx) (oA0 DD κ) c - scaleGF DD (oneF DD) (svF DD sx) c)
      (fun c => ct (cc0 DD κ + c)) hrep3
      (by simp [pvOf, Size.eval, envE_C2, envE_N, envE_K]) hK (idxT κ _ _) (by elay)
      (idxB κ _ _ _ _ (envE_cc0 S κ) hN) (by elay) (idxB κ _ _ _ _ (envE_cc0 S κ) hN) (by elay)
      (fun r hr => by simp only [Function.update_self]; exact upd_in _ _ hr)
      (fun r _ => by simp [hct])) fun s4 hrep4 hlk4 => ?_
  obtain ⟨C, hC⟩ : ∃ C : ℕ → Rg DD, C = upd ct (cc0 DD κ) (C2 DD) fun c =>
      (vecMatF DD mp 2 (C2 DD) (svF DD sx) (oA0 DD κ) c - scaleGF DD (oneF DD) (svF DD sx) c) +
        ct (cc0 DD κ + c) := ⟨_, rfl⟩
  refine ex_out (out_VecMat (mm := 2) (n := 1) (b0 := .sv) (b1 := .mpk) (bo := .r1) (o0 := 0)
      (o1 := od DD κ) (oo := 0) hH0
      (svF DD sx) (fun r => mp (od DD κ + r)) hrep4
      (by simp [pvOf, Size.eval, envE_N, envE_K]) hK (idxT κ _ _) (by elay)
      (idxB κ _ _ _ _ (envE_od S κ) hN) (by elay) (idxT κ _ _) (by elay)
      (fun r _ => by simp [hsv]) (fun r _ => by simp [hmp])) fun s5 hrep5 hlk5 => ?_
  refine ex_out (out_RAdd (n := 1) (b0 := .r1) (b1 := .ct) (bo := .r1) (o0 := 0)
      (o1 := ccm DD κ) (oo := 0) hH0
      (fun c => vecMatF DD mp 2 1 (svF DD sx) (od DD κ) c) (fun c => C (ccm DD κ + c)) hrep5
      (by simp [pvOf, Size.eval, envE_N, envE_K]) hK (idxT κ _ _) (by elay)
      (idxB κ _ _ _ _ (envE_ccm S κ) hN) (by elay) (idxT κ _ _) (by elay)
      (fun r hr => by simp only [Function.update_self]; exact upd_in _ _ hr)
      (fun r _ => by rw [hC]; simp only [Function.update_self, Function.update_of_ne (show RB.ct ≠ RB.r1 by decide), Function.update_of_ne (show RB.ct ≠ RB.g2 by decide), Function.update_of_ne (show RB.ct ≠ RB.x1 by decide), hct])) fun s6 hrep6 hlk6 => ?_
  -- `EncBit`
  have hmu6 : s6.lookup "mu" = some #[if μ then 1 else 0] := by
    have hx : ∀ b : RB, b.name ≠ "mu" := by intro b; cases b <;> decide
    rw [hlk6 _ hx, hlk5 _ hx, hlk4 _ hx, hlk3 _ hx, hlk2 _ hx, hlk1 _ hx, hlk _ hx, hmu]
  have hpvE : pvOf κ (envG S κ) ["N", "K"] = [(dims S κ).N, (dims S κ).K] := by simp [pvOf, Size.eval, hN, hK]
  have hEnc := rcall1x (D := dims S κ) (κ := κ) (op := ⟨EncBit, EncBit.tm⟩) (ps := ["N", "K"]) (bo := .acc) (nm := "mu")
    (i0 := { base := 0, terms := [] }) (io := { base := 0, terms := [] }) (p0 := pt "mu" 1 1)
    (oo := 0) (n := 1) (g := fun _ => accOf DD μ) S H hH0 hrep6 hmu6 rfl rfl
    (by rw [hpvE]; cases μ <;> rfl)
    (by rw [hpvE]; cases μ <;> first | exact (by decide : ∀ x ∈ List.take 1 [0], x < 2 ^ 1) | exact (by decide : ∀ x ∈ List.take 1 [1], x < 2 ^ 1))
    (fun _ => rfl) (by rw [hpvE]; rfl)
    (fun cs => by
      rw [hpvE]
      exact meaning_EncBit _ μ cs)
    (idxT κ _ _) (by elay) hK
  refine ex_out (out_of_put hrep6 hEnc) fun s7 hrep7 hlk7 => ?_
  -- the last `RAdd`
  refine ex_out (out_RAdd (n := 1) (b0 := .r1) (b1 := .acc) (bo := .ct) (o0 := 0)
      (o1 := 0) (oo := ccm DD κ) hH0 (fun r => vecMatF DD mp 2 1 (svF DD sx) (od DD κ) r + C (ccm DD κ + r)) (fun _ => (accOf DD μ)) hrep7
      (by simp [pvOf, Size.eval, envE_N, envE_K]) hK (idxT κ _ _) (by elay)
      (idxT κ _ _) (by elay) (idxB κ _ _ _ _ (envE_ccm S κ) hN) (by elay)
      (fun r hr => by
        simp only [Function.update_of_ne (show RB.r1 ≠ RB.acc by decide), Function.update_self]
        exact upd_in _ _ hr)
      (fun r hr => by
        simp only [Function.update_self]
        exact upd_in _ _ hr)) fun s8 hrep8 hlk8 => ?_
  refine ex_nil ⟨_, hrep8, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · simp [hmp]
  · simp [hsv]
  · simp [hone]
  · simp only [Function.update_self, Function.update_of_ne (show RB.ct ≠ RB.acc by decide),
      Function.update_of_ne (show RB.ct ≠ RB.r1 by decide),
      Function.update_of_ne (show RB.ct ≠ RB.g2 by decide),
      Function.update_of_ne (show RB.ct ≠ RB.x1 by decide), hct]
    rw [tl_tail_eq, ← hC]
    refine upd_congr' fun r hr => ?_
    obtain rfl : r = 0 := by omega
    simp only [Nat.add_zero]
  · rw [hlk8 x hx, hlk7 x hx, hlk6 x hx, hlk5 x hx, hlk4 x hx, hlk3 x hx, hlk2 x hx, hlk1 x hx,
      hlk x hx]

include hH0 in
theorem endStmt : EndStmt κ m S H := by
  intro s0 s mp sx ct hw0 he0 ⟨σ, hrep, _, _, _, hct, hlk⟩
  have hN := envE_N S κ
  have hK := envE_K S κ
  have hRB : envG S κ "Lct" = envG S κ "Cc" * (dims S κ).N * (dims S κ).K := by
    rw [envE_Lct, envE_Cc, Nat.mul_assoc]
  have hw : s.lookup "wC" = some (Array.replicate (envG S κ "Lct") 0) :=
    (hlk _ (by intro b; cases b <;> decide)).trans hw0
  have he : s.lookup "eout" = some (Array.replicate (2 * envG S κ "Lct" + 1) 0) :=
    (hlk _ (by intro b; cases b <;> decide)).trans he0
  obtain ⟨L, hL⟩ : ∃ L, L = rlist (dims S κ).N (dims S κ).K (Cc (dims S κ) κ) ct := ⟨_, rfl⟩
  have ha : s.lookup "ct" = some L.toArray := by
    have := hrep .ct
    rw [hct] at this
    rw [hL]; exact this
  have hLlen : L.length = envG S κ "Cc" * (dims S κ).N := by rw [hL, length_rlist, envE_Cc]
  have hLlt : ∀ x ∈ L.toArray.toList, x < 2 ^ (dims S κ).K := by
    rw [List.toList_toArray, hL]; exact rlist_D_lt _ _
  simp only [encEnd, Node.runAll_cons, Node.runAll_nil, bind_assoc]
  rw [run_unpackCt S κ H hH0 hN hK ha hw (by simpa using hLlen) hLlt
    (by rw [Array.size_replicate, hRB])]
  simp only [LawfulFailure.pure_eq, pure_bind]
  have hX : (bitsToNats (unchunk (dims S κ).K L.toArray.toList)).length =
      envG S κ "Cc" * (dims S κ).N * (dims S κ).K := by simp [hLlen]
  rw [fit_of_length hX, wr_all _ _ (by rw [hX, Array.size_replicate, hRB])]
  have hW : ((s.put "wC" (bitsToNats (unchunk (dims S κ).K L.toArray.toList)).toArray).lookup "wC") =
      some (bitsToNats (unchunk (dims S κ).K L.toArray.toList)).toArray :=
    lookup_put_self' _ _ _ (by rw [hw]; rfl)
  have hE : ((s.put "wC" (bitsToNats (unchunk (dims S κ).K L.toArray.toList)).toArray).lookup "eout") =
      some (Array.replicate (2 * envG S κ "Lct" + 1) 0) := by
    rw [lookup_put_ne' _ _ _ _ (by decide)]; exact he
  rw [run_frameCt S κ H hH0 hW hE (by simp [hX, hRB])
    (fun x hx => lt_of_mem_bitsToNats (by simpa using hx)) (by simp)]
  simp only [LawfulFailure.pure_eq, pure_bind, List.toList_toArray]
  rw [fit_of_length (by rw [length_bitsToNats, length_unchunk, hLlen, hRB]),
    natsToBits_bitsToNats, wr_all _ _ (by simp [hLlen, hRB])]
  have hsome : ((s.put "wC" (bitsToNats (unchunk (dims S κ).K L)).toArray).lookup "eout").isSome := by
    rw [lookup_put_ne' _ _ _ _ (by decide), he]; rfl
  simp only [List.mapM_cons, List.mapM_nil, Store.get, lookup_put_self' _ _ _ hsome,
    LawfulFailure.pure_eq, pure_bind]
  rw [hL, rlist_eq]
  rfl

end AdvancedCryptography.ExpLUT.Arch.EncRun

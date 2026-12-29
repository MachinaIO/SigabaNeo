import PE.ExpLUT.RunEncBody

/-!
# Running `enc`: the third loop (the attribute ciphertexts)
-/

set_option linter.overlappingInstances false

namespace AdvancedCryptography.ExpLUT.Arch.EncRun

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable (κ S : ℕ) (H : Handler m) (hH0 : H.coins 0 = pure [])

/-- Evaluate a size or an index inside the loop. -/
macro "ev3" : tactic => `(tactic| (simp [Index.eval, Size.eval, pvOf, bindVar, envE_N, envE_K,
  envE_S, envE_C2, envE_G4, envE_CD, envE_AD, envE_oa, envE_oAin, envE_ccb, envE_cci]; try ring))

private theorem c2_le_cd (D : Dims) : C2 D ≤ CD D := by
  have h : 2 * D.K ≤ 8 * D.K := Nat.mul_le_mul_right _ (by decide)
  exact (h.trans (Nat.le_mul_of_pos_right _ D.K_pos)).trans (Nat.le_mul_of_pos_right _ D.K_pos)

theorem not_rb_xb : ∀ b : RB, b.name ≠ "xb" := by intro b; cases b <;> decide

variable {κ S H}

include hH0 in
/-- `MonoMul` from the byte buffer `xb`. -/
theorem out_Mono {D : Dims} {env : String → ℕ} {ps : List Size} {s : Store} {σ : RB → ℕ → Rg D}
    {XB : Array ℕ} {i0 : Index} {v w : ℕ} (hrep : Rep D κ s σ) (ha : s.lookup "xb" = some XB)
    (hps : pvOf κ env ps = [D.N, D.K, 8, w]) (hK : env "K" = D.K)
    (htake : (XB.toList.drop (i0.eval κ env)).take 1 = [v]) (hv : v < 2 ^ 8) :
    Out D κ S H (.call ⟨MonoMul, MonoMul.tm⟩ ps [{ buf := "xb", idx := i0 }]
        [{ buf := RB.r1.name, idx := { base := 0, terms := [] } }]) env s
      (Function.update σ .r1 (upd (σ .r1) 0 1 fun _ => monoX D.N ^ (w * v))) := by
  have hc : (pt "x" 1 "E").count.eval 0 (MonoMul.env (pvOf κ env ps)) = 1 := by rw [hps]; rfl
  have hw : (pt "x" 1 "E").width.eval 0 (MonoMul.env (pvOf κ env ps)) = 8 := by rw [hps]; rfl
  refine out_of_put hrep (rcall1x (p0 := pt "x" 1 "E") (oo := 0) (n := 1) S H hH0 hrep ha rfl rfl
    ?_ ?_ (fun _ => rfl) (by rw [hps]; rfl) ?_ (by simp [Index.eval, Size.eval]) (by simp [RB.len]) hK)
  · rw [hc]
    have h1 := congrArg List.length htake
    simp only [List.length_take, List.length_drop, List.length_singleton, Array.length_toList] at h1
    omega
  · rw [hc, hw, htake]; simpa using hv
  · intro cs
    rw [hc, htake, hps]
    show [rcoefs D.N D.K (monoX D.N ^ (w * v))] = _
    rw [rlist_one]; rfl

theorem idx0L3 (env : String → ℕ) (D : Dims) :
    ({ base := 0, terms := [] } : Index).eval κ env = 0 * D.N := by
  simp [Index.eval, Size.eval]

/-- The bounds of the layout, linear in the products of sizes. -/
macro "unbd" : tactic => `(tactic| simp only [RB.len, P, od, oAaut, oAin, oA0, Cc, ccm, cc0,
  cci] at *)

/-- The bounds of the layout. -/
macro "bd" : tactic => `(tactic| ((try unbd); omega))

/-- **A node, then the rest of a sequence**, with the new contents as a fresh function. -/
theorem ex_out' {D : Dims} {n : Node} {ns : List Node} {env : String → ℕ} {s : Store}
    {σ : RB → ℕ → Rg D} {bo : RB} {g : ℕ → Rg D} {Q : Store → Prop}
    (h : Out D κ S H n env s (Function.update σ bo g))
    (k : ∀ s' (τ : RB → ℕ → Rg D), Rep D κ s' τ → τ bo = g → (∀ b, b ≠ bo → τ b = σ b) →
      (∀ x, (∀ b : RB, b.name ≠ x) → s'.lookup x = s.lookup x) →
      ∃ s'', (Node.runAll (explutCircuit S) κ H ns env s' : m Store) = pure s'' ∧ Q s'') :
    ∃ s'', (Node.runAll (explutCircuit S) κ H (n :: ns) env s : m Store) = pure s'' ∧ Q s'' :=
  ex_out h fun s' hr hl => k s' _ hr (Function.update_self ..)
    (fun _ hb => Function.update_of_ne hb _ _) hl

/-- `f` read from `o`. -/
def shF {α : Type*} (f : ℕ → α) (o : ℕ) : ℕ → α := fun c => f (o + c)

/-- The difference of two buffers. -/
def subF {D : Dims} (f g : ℕ → Rg D) : ℕ → Rg D := fun c => f c - g c

/-- A constant buffer. -/
def cstF {α : Type*} (a : α) : ℕ → α := fun _ => a

/-- The bottom row of `C^in_t` written into the ciphertext buffer (the first half of `step3`). -/
def ctA3 (D : Dims) (w : ℕ) (mp : ℕ → Rg D) (xv : ℕ → ℕ) (sx : Rg D) (t : ℕ) (ct : ℕ → Rg D) :
    ℕ → Rg D :=
  upd ct (ccb D + t * C2 D) (C2 D) fun c =>
    (scaleGF D (fun _ => monoX D.N ^ (w * xv t)) (svF D sx) c -
      vecMatF D mp 1 (C2 D) (svF D sx) (oa D + t * C2 D) c) + ct (ccb D + t * C2 D + c)

/-- The digit encoding input `C_m` of `step3`. -/
def cm3 (D : Dims) (w : ℕ) (mp : ℕ → Rg D) (xv : ℕ → ℕ) (sx : Rg D) (t : ℕ) (ct : ℕ → Rg D) :
    ℕ → Rg D := fun r =>
  if r < C2 D then mp (oa D + t * C2 D + r) else ctA3 D w mp xv sx t ct (ccb D + t * C2 D + (r - C2 D))

theorem l3_step3_eq (D : Dims) (κ w : ℕ) (mp : ℕ → Rg D) (xv : ℕ → ℕ) (sx : Rg D) (t : ℕ)
    (ct : ℕ → Rg D) : step3 D κ w mp xv sx t ct =
      upd (ctA3 D w mp xv sx t ct) (cci D κ + t * CD D) (CD D) fun c =>
        (vecMatF D mp 2 (CD D) (svF D sx) (oAin D κ + t * AD D) c -
          scaleGF D (ginvF D (cm3 D w mp xv sx t ct)) (svF D sx) c) +
        ctA3 D w mp xv sx t ct (cci D κ + t * CD D + c) := rfl

theorem ctA3_eq (D : Dims) (w : ℕ) (mp : ℕ → Rg D) (xv : ℕ → ℕ) (sx : Rg D) (t : ℕ)
    (ct : ℕ → Rg D) :
    upd ct (ccb D + t * C2 D) (C2 D) (fun r => subF (scaleGF D (cstF (monoX D.N ^ (w * xv t)))
      (svF D sx)) (vecMatF D mp 1 (C2 D) (svF D sx) (oa D + t * C2 D)) r +
        shF ct (ccb D + t * C2 D) r) = ctA3 D w mp xv sx t ct := rfl

theorem step3_out (D : Dims) (κ w : ℕ) (mp : ℕ → Rg D) (xv : ℕ → ℕ) (sx : Rg D) (t : ℕ)
    (ct : ℕ → Rg D) :
    upd (ctA3 D w mp xv sx t ct) (cci D κ + t * CD D) (CD D) (fun r =>
      subF (vecMatF D mp 2 (CD D) (svF D sx) (oAin D κ + t * AD D))
        (scaleGF D (ginvF D (cm3 D w mp xv sx t ct)) (svF D sx)) r +
      shF (ctA3 D w mp xv sx t ct) (cci D κ + t * CD D) r) = step3 D κ w mp xv sx t ct := by
  rw [l3_step3_eq]; rfl

/-- `Ready` for the block plan at every column of the third loop. -/
theorem ready3 (S κ k c : ℕ) : Blocks.Ready (Blocks.altPlan S κ) (dims S κ)
    (bindVar (bindVar (envG S κ) "t" k) "col" c) :=
  ((envE_ready S κ).of_bind "t" k (by decide)).of_bind "col" c (by decide)

set_option maxRecDepth 100000 in
/-- The inner transform uses named sizes in the circuit and a proof-only logical shift. -/
theorem readyInner3 (S κ k c : ℕ) :
    Blocks.Ready (Blocks.recPlan S κ) (Blocks.recD S κ)
      (Blocks.recEnv (bindVar (bindVar (envG S κ) "t" k) "col" c) (Blocks.recPlan S κ)) := by
  have hK : envG S κ "gK" = envG S κ "K" :=
    (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "gK") rfl).trans rfl
  have hN : envG S κ "gN" = envG S κ "fa" :=
    (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "gN") rfl).trans rfl
  have hb : envG S κ "gfb" = 2 ^ Nat.clog 2 (envG S κ "flg") :=
    (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "gfb") rfl).trans rfl
  have hm : envG S κ "gfm" = envG S κ "fb" * 2 ^ (envG S κ "b" + 2) :=
    (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "gfm") rfl).trans rfl
  have ha : envG S κ "gfa" = 2 * envG S κ "gfm" :=
    (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "gfa") rfl).trans rfl
  have hp : envG S κ "gfp" = 2 * envG S κ "gfa" :=
    (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "gfp") rfl).trans rfl
  have ht : envG S κ "gft" = 2 * envG S κ "gfb" :=
    (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "gft") rfl).trans rfl
  have hl : envG S κ "gflg" = Nat.clog 2 (envG S κ "flg") + 1 :=
    (sizeEnv_of_lookup (envOK_explutCircuit S) κ (x := "gflg") rfl).trans rfl
  rw [env_flg] at hb hl
  have hfm : envG S κ "gfm" = (Blocks.recPlan S κ).m := by
    rw [hm, env_fb, envD_b]
    change 2 ^ Nat.clog 2 (κ + 1) * 2 ^ (addr S + 2) = _
    have := Blocks.recClog_le (Nat.clog 2 (κ + 1))
    simp only [Blocks.Plan.m, Blocks.Plan.B, Blocks.recPlan, ← pow_add]
    congr 1
    omega
  have hfa : envG S κ "gfa" = (Blocks.recPlan S κ).M := by rw [ha, hfm]; rfl
  refine Blocks.recReady S κ _ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp only [bindVar] <;> simp
  · exact hK.trans (envE_K S κ)
  · exact hN.trans (envE_ready S κ).aux
  · exact hb
  · exact hfm
  · exact hfa
  · rw [hp, hfa]; rfl
  · rw [ht, hb]; rfl
  · exact hl

set_option maxHeartbeats 800000 in
include hH0 in
/-- **One round of the third loop.** -/
theorem round3 {s0 s : Store} {mp : ℕ → Rg (dims S κ)} {sx : Rg (dims S κ)}
    {ct : ℕ → Rg (dims S κ)} {XB : Array ℕ} {xv : ℕ → ℕ} {k : ℕ} (hk : k < κ)
    (hxb : s0.lookup "xb" = some XB) (hXB : (XB.toList.drop k).take 1 = [xv k])
    (hxv : xv k < 2 ^ 8) (hshort : cnorm sx ≤ 16) (hI : Inv (dims S κ) κ s0 s mp sx ct) :
    ∃ s', (Node.run (explutCircuit S) κ H (.seq encL3) (bindVar (envG S κ) "t" k) s : m Store) =
        pure s' ∧ Inv (dims S κ) κ s0 s' mp sx (step3 (dims S κ) κ S mp xv sx k ct) := by
  obtain ⟨σ, hrep, hmp, hsv, hone, hct, hlk⟩ := hI
  have hK : bindVar (envG S κ) "t" k "K" = (dims S κ).K := by ev3
  have hkC2 : k * C2 (dims S κ) + C2 (dims S κ) ≤ κ * C2 (dims S κ) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk
  have hkCD : k * CD (dims S κ) + CD (dims S κ) ≤ κ * CD (dims S κ) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk
  have hkAD : k * AD (dims S κ) + AD (dims S κ) ≤ κ * AD (dims S κ) := by
    rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hk
  have hAD : AD (dims S κ) = 2 * CD (dims S κ) := by simp only [AD, CD]; ring
  have hG4 : G4 (dims S κ) = C2 (dims S κ) * (2 * (dims S κ).K) := by simp only [G4, C2]; ring
  have hCD : CD (dims S κ) = G4 (dims S κ) * (2 * (dims S κ).K) := by simp only [G4, CD]; ring
  refine ex_seq (ex_out' (out_Mono hH0 (w := S) (v := xv k)
    (i0 := { base := 0, terms := [("t", 1)] }) hrep ((hlk _ not_rb_xb).trans hxb) (by ev3) hK
    (by rw [show ({ base := 0, terms := [("t", 1)] } : Index).eval κ (bindVar (envG S κ) "t" k) = k
      by ev3]; exact hXB) hxv) fun s1 τ1 hrep1 hg1 ho1 hlk1 => ?_)
  have hmp := (ho1 .mpk (by decide)).trans hmp
  have hsv := (ho1 .sv (by decide)).trans hsv
  have hone := (ho1 .one (by decide)).trans hone
  have hct := (ho1 .ct (by decide)).trans hct
  have hr1v : τ1 .r1 0 = monoX (dims S κ).N ^ (S * xv k) := by
    rw [hg1]; exact upd_mid (r := 0) (by omega)
  refine RowSeed.ex_seed (p := 0) (o := 0) (q := 0) (x := sx)
    (y := monoX (dims S κ).N ^ (S * xv k)) (c := monoX (dims S κ).N ^ (S * xv k)) hH0
    (cstF (monoX (dims S κ).N ^ (S * xv k))) (svF (dims S κ) sx) hrep1 hK (by ev3)
    (by intros; simp [Index.eval, Size.eval]) (by intros; simp [Index.eval, Size.eval])
    (by simp [Index.eval, Size.eval]) (by simp [RB.len]) (by simp [RB.len]) (by simp [RB.len])
    (by decide) (by decide) (by decide) (by rw [hsv]; simp [svF]) hr1v hr1v hshort
    (by simp [Doubling.value, cstF, svF, gad, mul_comm]) (by simp [Doubling.value, cstF, svF, gad])
    fun s2 τ2 hrep2 hg2 ho2 hlk2 => ?_
  have hmp := (ho2 .mpk (by decide) (by decide)).trans hmp
  have hsv := (ho2 .sv (by decide) (by decide)).trans hsv
  have hone := (ho2 .one (by decide) (by decide)).trans hone
  have hct := (ho2 .ct (by decide) (by decide)).trans hct
  refine Schoolbook.ex_columns' (Schoolbook.out_columns false (n := C2 (dims S κ))
    (o := oa (dims S κ) + k * C2 (dims S κ)) (bx := .sv) (bo := .big) hH0
    (svF (dims S κ) sx) mp hshort hrep2 (by ev3) (by ev3) hK
    (by intro c a b; unfold Schoolbook.ijEnv; ev3) (by intro h; cases h)
    (by change oa _ + k * C2 _ + C2 _ ≤ _; bd)
    (c2_le_cd _)
    (by simp [RB.len]) (by decide) (by decide) (by decide) (by decide)
    (by rw [hsv]) (by simp [svF]) hmp)
    fun s3 τ3 hrep3 hg3 ho3 hlk3 => ?_
  have hmp := (ho3 .mpk (by decide) (by decide)).trans hmp
  have hsv := (ho3 .sv (by decide) (by decide)).trans hsv
  have hone := (ho3 .one (by decide) (by decide)).trans hone
  have hct := (ho3 .ct (by decide) (by decide)).trans hct
  -- Site 53: g2 ← g2 - big, coefficient by coefficient, in place.
  refine ex_out' (out_subInto (sz := "C2") (n := C2 (dims S κ)) (a := .g2) (b := .big)
    hH0 (by decide)
    (scaleGF (dims S κ) (cstF (monoX (dims S κ).N ^ (S * xv k))) (svF (dims S κ) sx))
    (vecMatF (dims S κ) mp 1 (C2 (dims S κ)) (svF (dims S κ) sx) (oa (dims S κ) + k * C2 (dims S κ)))
    hrep3 (by ev3) (by ev3) hK (by simp [RB.len]) (big_ge_C2 _ _)
    (fun r hr => by rw [ho3 _ (by decide) (by decide), hg2, Nat.zero_add])
    (fun r hr => by rw [hg3]; exact upd_mid hr))
    fun s4 τ4 hrep4 hg4 ho4 hlk4 => ?_
  have hmp := (ho4 .mpk (by decide)).trans hmp
  have hsv := (ho4 .sv (by decide)).trans hsv
  have hone := (ho4 .one (by decide)).trans hone
  have hct := (ho4 .ct (by decide)).trans hct
  -- Site 54: ct ← g2 + ct, coefficient by coefficient, in place.
  refine ex_out' (out_addColumns (sz := "C2") (n := C2 (dims S κ)) (b := .g2)
    (o := ccb (dims S κ) + k * C2 (dims S κ)) hH0
    (subF (scaleGF (dims S κ) (cstF (monoX (dims S κ).N ^ (S * xv k))) (svF (dims S κ) sx))
      (vecMatF (dims S κ) mp 1 (C2 (dims S κ)) (svF (dims S κ) sx) (oa (dims S κ) + k * C2 (dims S κ))))
    (shF ct (ccb (dims S κ) + k * C2 (dims S κ))) hrep4 (by ev3) (by ev3) hK
    (by intro c u; simp [Index.eval, Size.eval, bindVar, envE_N, envE_ccb, envE_C2]; ring)
    (by simp [RB.len]) (by bd) (by decide)
    (fun r hr => by rw [hg4]; exact upd_mid hr) (fun r _ => by rw [hct]; rfl))
    fun s5 τ5 hrep5 hg5 ho5 hlk5 => ?_
  have hmp := (ho5 .mpk (by decide)).trans hmp
  have hsv := (ho5 .sv (by decide)).trans hsv
  have hone := (ho5 .one (by decide)).trans hone
  have hct : τ5 .ct = (ctA3 (dims S κ) S mp xv sx k ct) := by rw [hg5, hct]; exact ctA3_eq _ _ _ _ _ _ _
  refine ex_out' (out_copy (c := .mul "C2" "N") (n := C2 (dims S κ)) (b0 := .mpk) (bo := .Cm)
    (o0 := oa (dims S κ) + k * C2 (dims S κ)) (oo := 0)
    (shF mp (oa (dims S κ) + k * C2 (dims S κ))) hrep5 (by ev3) hK (by ev3) (by bd)
    (idx0L3 _ _) (by simp only [RB.len, M4, C2]; omega) (fun r _ => by rw [hmp]; rfl))
    fun s6 τ6 hrep6 hg6 ho6 hlk6 => ?_
  have hmp := (ho6 .mpk (by decide)).trans hmp
  have hsv := (ho6 .sv (by decide)).trans hsv
  have hone := (ho6 .one (by decide)).trans hone
  have hct := (ho6 .ct (by decide)).trans hct
  refine ex_out' (out_copy (c := .mul "C2" "N") (n := C2 (dims S κ)) (b0 := .ct) (bo := .Cm)
    (o0 := ccb (dims S κ) + k * C2 (dims S κ)) (oo := C2 (dims S κ))
    (shF (ctA3 (dims S κ) S mp xv sx k ct) (ccb (dims S κ) + k * C2 (dims S κ))) hrep6 (by ev3) hK (by ev3) (by bd)
    (by ev3) (by simp only [RB.len, M4, C2]; omega) (fun r _ => by rw [hct]; rfl))
    fun s7 τ7 hrep7 hg7 ho7 hlk7 => ?_
  have hmp := (ho7 .mpk (by decide)).trans hmp
  have hsv := (ho7 .sv (by decide)).trans hsv
  have hone := (ho7 .one (by decide)).trans hone
  have hct := (ho7 .ct (by decide)).trans hct
  refine Schoolbook.ex_columns' (DigitPlane.run (x := .Cm) hH0 (cm3 (dims S κ) S mp xv sx k ct)
    hrep7 (by ev3) hK (by ev3) (by simp only [RB.len, M4, C2]; omega) (by decide) (by decide)
    (fun r hr => by
      rw [hg7, hg6]
      simp only [upd, cm3, shF, Nat.zero_add, Nat.sub_zero]
      by_cases h : r < C2 (dims S κ)
      · rw [ite_eq_right (by omega), ite_eq_left ⟨Nat.zero_le _, by omega⟩, ite_eq_left h]
      · rw [ite_eq_left ⟨by omega, by omega⟩, ite_eq_right h]))
    fun s8 τ8 hrep8 hg8 ho8 hlk8 => ?_
  have hmp := (ho8 .mpk (by decide) (by decide)).trans hmp
  have hsv := (ho8 .sv (by decide) (by decide)).trans hsv
  have hone := (ho8 .one (by decide) (by decide)).trans hone
  have hct := (ho8 .ct (by decide) (by decide)).trans hct
  -- Sites 72/73: the CD products s · A^in, one block convolution per column.
  refine Schoolbook.ex_columns' (Blocks.recOut_blockCols (n := CD (dims S κ))
    (o := oAin (dims S κ) κ + k * AD (dims S κ))
    (bx := .sv) (bo := .big) hH0 (Blocks.logUnits_good _) (ready3 S κ k)
    (readyInner3 S κ k) (Blocks.recE2_M S κ) (Blocks.recPlan_hz S κ) (Blocks.recPlan_hc S κ)
    (svF (dims S κ) sx) mp hshort hrep8
    (by ev3) (by ev3) hK (by intro c; ev3) (by intro c u; ev3)
    (by bd) (by bd) (by simp [RB.len]) (by decide) (by decide) (by decide) (by decide) (by rw [hsv]) (by simp [svF]) hmp)
    fun s9 τ9 hrep9 hg9 ho9 hlk9 => ?_
  have hmp := (ho9 .mpk (by decide) (by decide)).trans hmp
  have hsv := (ho9 .sv (by decide) (by decide)).trans hsv
  have hone := (ho9 .one (by decide) (by decide)).trans hone
  have hct := (ho9 .ct (by decide) (by decide)).trans hct
  refine Schoolbook.ex_columns' (RowSeed.out_rows hH0 (ginvF (dims S κ) (cm3 (dims S κ) S mp xv sx k ct))
    (svF (dims S κ) sx) (Schoolbook.digits_short _) hrep9 (by ev3) hK (by ev3) (by ev3)
    (fun r hr => by
      rw [ho9 _ (by decide) (by decide), hg8]
      exact upd_mid (by rw [← hG4]; exact hr)) (by rw [hsv]) (by simp [svF]))
    fun s10 τ10 hrep10 hg10 ho10 hlk10 => ?_
  have hmp := (ho10 .mpk (by decide) (by decide)).trans hmp
  have hsv := (ho10 .sv (by decide) (by decide)).trans hsv
  have hone := (ho10 .one (by decide) (by decide)).trans hone
  have hct := (ho10 .ct (by decide) (by decide)).trans hct
  refine ex_out' (out_subColumns hH0 (vecMatF (dims S κ) mp 2 (CD (dims S κ)) (svF (dims S κ) sx) (oAin (dims S κ) κ + k * AD (dims S κ))) (scaleGF (dims S κ) (ginvF (dims S κ) (cm3 (dims S κ) S mp xv sx k ct)) (svF (dims S κ) sx)) hrep10
    (by ev3) (by ev3) hK
    (fun r hr => by rw [ho10 _ (by decide) (by decide), hg9]; exact upd_mid hr)
    (fun r _ => by rw [hg10, Nat.zero_add]))
    fun s11 τ11 hrep11 hg11 ho11 hlk11 => ?_
  have hmp := (ho11 .mpk (by decide)).trans hmp
  have hsv := (ho11 .sv (by decide)).trans hsv
  have hone := (ho11 .one (by decide)).trans hone
  have hct := (ho11 .ct (by decide)).trans hct
  refine ex_out' (out_addColumns (sz := "CD") (n := CD (dims S κ)) (b := .big)
    (o := cci (dims S κ) κ + k * CD (dims S κ)) hH0
    (subF (vecMatF (dims S κ) mp 2 (CD (dims S κ)) (svF (dims S κ) sx) (oAin (dims S κ) κ + k * AD (dims S κ))) (scaleGF (dims S κ) (ginvF (dims S κ) (cm3 (dims S κ) S mp xv sx k ct)) (svF (dims S κ) sx))) (shF (ctA3 (dims S κ) S mp xv sx k ct) (cci (dims S κ) κ + k * CD (dims S κ))) hrep11
    (by ev3) (by ev3) hK
    (by intro c u; simp [Index.eval, Size.eval, bindVar, envE_N, envE_cci, envE_CD]; ring)
    (by simp [RB.len]) (by bd) (by decide)
    (fun r hr => by rw [hg11]; exact upd_mid hr) (fun r _ => by rw [hct]; rfl))
    fun s12 τ12 hrep12 hg12 ho12 hlk12 => ?_
  have hmp := (ho12 .mpk (by decide)).trans hmp
  have hsv := (ho12 .sv (by decide)).trans hsv
  have hone := (ho12 .one (by decide)).trans hone
  refine ex_nil ⟨τ12, hrep12, hmp, hsv, hone, ?_, fun x hx => ?_⟩
  · rw [hg12, hct]; exact step3_out _ _ _ _ _ _ _ _
  · rw [hlk12 x hx, hlk11 x hx, hlk10 x hx, hlk9 x hx, hlk8 x hx, hlk7 x hx, hlk6 x hx, hlk5 x hx,
      hlk4 x hx, hlk3 x hx, hlk2 x hx, hlk1 x hx, hlk x hx]

include hH0 in
/-- **The third loop.** -/
theorem loop3Stmt : Loop3Stmt κ m S H := by
  intro s0 s mp sx ct XB xv hxb hXB hxv hshort hI
  have := ex_loop (S := S) (H := H) (i := "t") (sz := .kappa) (body := .seq encL3)
    (env := envG S κ) (I := fun k s' => Inv (dims S κ) κ s0 s' mp sx
      ((List.range k).foldl (fun ct t => step3 (dims S κ) κ S mp xv sx t ct) ct)) (s := s)
    (by simpa using hI) (fun k hk s' hs' => by
      obtain ⟨s'', h1, h2⟩ := round3 hH0 (k := k) (show k < κ from hk) hxb (hXB k hk) (hxv k hk) hshort hs'
      exact ⟨s'', h1, by rw [List.range_succ, List.foldl_append]; simpa using h2⟩)
  simpa [Size.eval] using this

end AdvancedCryptography.ExpLUT.Arch.EncRun

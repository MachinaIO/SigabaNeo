import PE.ExpLUT.RunEncBody

/-!
# Running `enc`: `c₀`, `c_m` and the output
-/

set_option linter.overlappingInstances false
set_option maxRecDepth 10000

namespace AdvancedCryptography.ExpLUT.Arch.EncRun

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

open Blocks
set_option maxHeartbeats 2400000
set_option maxRecDepth 100000

include hH0 in
theorem tailStmt : TailStmt κ m S H := by
  intro s0 s mp sx ct μ hmu hshort ⟨σ, hrep, hmp, hsv, hone, hct, hlk⟩
  have hK := envE_K S κ
  have hN := envE_N S κ
  -- Complete the gadget before x1 becomes the scratch of the columns.
  unfold encTail
  apply Doubling.cons
  refine Schoolbook.ex_columns (Doubling.run_one (b := .sv) hH0 (svF DD sx) hrep hN hK
    (by simp [RB.len]) (fun r _ => by simp [hsv])) fun _ s1 hrep1 hlk1 => ?_
  refine Schoolbook.ex_columns (Schoolbook.out_columns true (n := C2 DD) (o := oA0 DD κ)
    (bx := .sv) (bo := .big) hH0 (svF DD sx) mp hshort hrep1 (by simp [Size.eval, envE_C2]) hN hK
    (by intro c a b; simp [Schoolbook.ijEnv, Index.eval, Size.eval, bindVar, envE_oA0, envE_N]; ring)
    (by intro _ c u; simp [Index.eval, Size.eval, bindVar, envE_oA0, envE_N, envE_C2]; ring)
    (by simp only [↓reduceIte]; elay) (big_ge_C2 _ _)
    (by simp [RB.len]) (by decide) (by decide) (by decide) (by decide)
    (by simp [hsv]) (by simp [svF]) (by simp [hmp])) fun _ s2 hrep2 hlk2 => ?_
  refine ex_out (out_subAt (sz := "C2") (n := C2 DD) (a := .big) (b := .g2) (dst := .x1)
      (o := 0) hH0 (vecMatF DD mp 2 (C2 DD) (svF DD sx) (oA0 DD κ)) (scaleGF DD (oneF DD) (svF DD sx)) hrep2
      (by simp [Size.eval, envE_C2]) hN hK
      (by intro c u; simp [zipIndex, Index.eval, Size.eval, bindVar, envE_N, Nat.mul_comm])
      (by simpa using big_ge_C2 _ _) (by elay) (by elay) (by decide)
      (fun r hr => by rw [Function.update_self]; exact upd_mid hr)
      (fun r _ => by simp)) fun s3 hrep3 hlk3 => ?_
  refine ex_out (out_addColumns (sz := "C2") (n := C2 DD) (b := .x1) (o := cc0 DD κ) hH0
      (fun c => vecMatF DD mp 2 (C2 DD) (svF DD sx) (oA0 DD κ) c - scaleGF DD (oneF DD) (svF DD sx) c)
      (fun c => ct (cc0 DD κ + c)) hrep3
      (by simp [Size.eval, envE_C2]) hN hK
      (by intro c u; simp [Index.eval, Size.eval, bindVar, envE_N, envE_cc0]; ring)
      (by elay) (by elay) (by decide)
      (fun r hr => by simp only [Function.update_self]; exact upd_mid hr)
      (fun r _ => by simp [hct])) fun s4 hrep4 hlk4 => ?_
  obtain ⟨C, hC⟩ : ∃ C : ℕ → Rg DD, C = upd ct (cc0 DD κ) (C2 DD) fun c =>
      (vecMatF DD mp 2 (C2 DD) (svF DD sx) (oA0 DD κ) c - scaleGF DD (oneF DD) (svF DD sx) c) +
        ct (cc0 DD κ + c) := ⟨_, rfl⟩
  refine Schoolbook.ex_columns (Schoolbook.out_columns true (n := 1) (o := od DD κ)
    (bx := .sv) (bo := .r1) hH0 (svF DD sx) mp hshort hrep4 rfl hN hK
    (by intro c a b; simp [Schoolbook.ijEnv, Index.eval, Size.eval, bindVar, envE_od, envE_N]; ring)
    (by intro _ c u; simp [Index.eval, Size.eval, bindVar, envE_od, envE_N]; ring)
    (by simp only [↓reduceIte]; elay) (by simp [RB.len])
    (by simp [RB.len]) (by decide) (by decide) (by decide) (by decide)
    (by simp [hsv]) (by simp [svF]) (by simp [hmp])) fun _ s5 hrep5 hlk5 => ?_
  refine ex_out (out_RAdd (n := 1) (b0 := .r1) (b1 := .ct) (bo := .r1) (o0 := 0)
      (o1 := ccm DD κ) (oo := 0) hH0
      (fun c => vecMatF DD mp 2 1 (svF DD sx) (od DD κ) c) (fun c => C (ccm DD κ + c)) hrep5
      (by simp [pvOf, Size.eval, envE_N, envE_K]) hK (idxT κ _ _) (by elay)
      (idxB κ _ _ _ _ (envE_ccm S κ) hN) (by elay) (idxT κ _ _) (by elay)
      (fun r hr => by simp only [Function.update_self]; exact upd_mid hr)
      (fun r _ => by
        rw [hC]
        simp only [Function.update_self, Function.update_of_ne (show RB.ct ≠ RB.r1 by decide),
          Function.update_of_ne (show RB.ct ≠ RB.g2 by decide),
          Function.update_of_ne (show RB.ct ≠ RB.big by decide),
          Function.update_of_ne (show RB.ct ≠ RB.x1 by decide), hct])) fun s6 hrep6 hlk6 => ?_
  -- `EncBit`
  have hmu6 : s6.lookup "mu" = some #[if μ then 1 else 0] := by
    have hx : ∀ b : RB, b.name ≠ "mu" := by intro b; cases b <;> decide
    rw [hlk6 _ hx, hlk5 _ hx, hlk4 _ hx, hlk3 _ hx, hlk2 _ hx, hlk1 _ hx, hlk _ hx, hmu]
  have hpvE : pvOf κ (envG S κ) ["N", "K"] = [(dims S κ).N, (dims S κ).K] := by
    simp [pvOf, Size.eval, hN, hK]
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
  refine ex_out (out_RAdd (n := 1) (b0 := .r1) (b1 := .acc) (bo := .ct) (o0 := 0)
      (o1 := 0) (oo := ccm DD κ) hH0 (fun r => vecMatF DD mp 2 1 (svF DD sx) (od DD κ) r + C (ccm DD κ + r)) (fun _ => (accOf DD μ)) hrep7
      (by simp [pvOf, Size.eval, envE_N, envE_K]) hK (idxT κ _ _) (by elay)
      (idxT κ _ _) (by elay) (idxB κ _ _ _ _ (envE_ccm S κ) hN) (by elay)
      (fun r hr => by
        simp only [Function.update_of_ne (show RB.r1 ≠ RB.acc by decide), Function.update_self]
        exact upd_mid hr)
      (fun r hr => by
        simp only [Function.update_self]
        exact upd_mid hr)) fun s8 hrep8 hlk8 => ?_
  refine ex_nil ⟨_, hrep8, ?_, ?_, ?_, ?_, fun x hx => ?_⟩
  · simp [hmp]
  · simp [hsv]
  · simp [hone]
  · simp only [Function.update_self, Function.update_of_ne (show RB.ct ≠ RB.acc by decide),
      Function.update_of_ne (show RB.ct ≠ RB.r1 by decide),
      Function.update_of_ne (show RB.ct ≠ RB.g2 by decide),
      Function.update_of_ne (show RB.ct ≠ RB.big by decide),
      Function.update_of_ne (show RB.ct ≠ RB.x1 by decide), hct]
    rw [tl_tail_eq, ← hC]
    refine upd_congr' fun r hr => ?_
    obtain rfl : r = 0 := by omega
    simp only [Nat.add_zero]
  · rw [hlk8 x hx, hlk7 x hx, hlk6 x hx, hlk5 x hx, hlk4 x hx, hlk3 x hx, hlk2 x hx, hlk1 x hx,
      hlk x hx]

namespace EncFrame

/-- After j calls the prefix has length 2j and the rest is zero, including
the terminator at offset 2j. -/
def buf (bs : List Bool) (j : ℕ) : Array ℕ :=
  (bitsToNats (FrameTM.fr (bs.take j)) ++ List.replicate (2 * (bs.length - j) + 1) 0).toArray

theorem buf_zero (bs : List Bool) :
    buf bs 0 = Array.replicate (2 * bs.length + 1) 0 := by
  simp [buf, FrameTM.fr, bitsToNats]

theorem buf_done (bs : List Bool) :
    buf bs bs.length = (bitsToNats (frameBits bs)).toArray := by
  simp [buf, FrameTM.frameBits_eq, bitsToNats]

theorem buf_step (bs : List Bool) {j : ℕ} (hj : j < bs.length) :
    wr (buf bs j) (2 * j) [1, bs[j].toNat, 0] = buf bs (j + 1) := by
  let p := bitsToNats (FrameTM.fr (bs.take j))
  have hp : 2 * j = p.length := by
    simp [p, FrameTM.length_fr, Nat.min_eq_left hj.le]
  have grow : bitsToNats (FrameTM.fr (bs.take (j + 1))) = p ++ [1, bs[j].toNat] := by
    rw [List.take_add_one, List.getElem?_eq_getElem hj]
    simp only [p, FrameTM.fr, bitsToNats, Option.toList_some, List.flatMap_append,
      List.map_append]
    rfl
  let k := 2 * (bs.length - (j + 1))
  have htail : 2 * (bs.length - j) + 1 = 3 + k := by unfold k; omega
  unfold buf
  rw [grow, htail, List.replicate_add, ← List.append_assoc, wr_mid p (List.replicate 3 0)
    (List.replicate k 0) [1, bs[j].toNat, 0] _ hp rfl]
  rw [show 2 * (bs.length - (j + 1)) + 1 = 1 + k by omega, List.replicate_add]
  simp [List.append_assoc]

/-- Keep the original store at zero iterations, even if names are duplicated. -/
def state (s : Store) (bs : List Bool) (j : ℕ) : Store :=
  if j = 0 then s else s.put "eout" (buf bs j)

include hH0 in
theorem step {env : String → ℕ} {s : Store} {bs : List Bool}
    (hw : s.lookup "wC" = some (bitsToNats bs).toArray)
    (he : s.lookup "eout" = some (Array.replicate (2 * bs.length + 1) 0))
    {j : ℕ} (hj : j < bs.length) :
    Node.run (explutCircuit S) κ H frameBit (bindVar env "j" j) (state s bs j) =
      pure (state s bs (j + 1)) := by
  have hw' : (state s bs j).lookup "wC" = some (bitsToNats bs).toArray := by
    unfold state
    split
    · exact hw
    · rw [lookup_put_ne' _ _ _ _ (by decide), hw]
  have he' : (state s bs j).lookup "eout" = some (buf bs j) := by
    unfold state
    split
    · subst j; rw [buf_zero, he]
    · exact lookup_put_self' _ _ _ (by rw [he]; rfl)
  let src : Ref := {buf := "wC", idx := {base := 0, terms := [("j", 1)]}}
  let dst : Ref := {buf := "eout", idx := {base := 0, terms := [("j", 2)]}}
  let e := bindVar env "j" j
  have hi : src.idx.eval κ e = j := by simp [src, Index.eval, Size.eval, e, bindVar]
  have ho : dst.idx.eval κ e = 2 * j := by simp [dst, Index.eval, Size.eval, e, bindVar]
  have hr : ((bitsToNats bs).toArray.toList.drop (src.idx.eval κ e)).take 1 =
      [bs[j].toNat] := by
    rw [hi, List.toList_toArray, List.drop_eq_getElem_cons (by simpa using hj)]
    simp [bitsToNats]
  have out : 2 * j + 3 ≤ (buf bs j).size := by
    simp [buf, FrameTM.length_fr, Nat.min_eq_left hj.le]
    omega
  have h := run_call_1_1 (explutCircuit S) κ H (op := ⟨Frame, Frame.tm⟩) (ps := [1])
    (r0 := src) (r := dst) (s := state s bs j) (env := e) (p0 := pt "x" "n" 1)
    (Y := fun _ => [1, bs[j].toNat, 0]) (a0 := (bitsToNats bs).toArray) (a := buf bs j)
    (b := ⟨"eout", .add (.mul 2 "Lct") 1, 1⟩) rfl rfl hw'
    (by change src.idx.eval κ e + 1 ≤ _; simpa [hi] using hj)
    (by
      change ∀ x ∈ ((bitsToNats bs).toArray.toList.drop (src.idx.eval κ e)).take 1, x < 2
      rw [hr]; cases bs[j] <;> simp)
    rfl
    (fun cs => by
      change Frame.meaning [1] [((bitsToNats bs).toArray.toList.drop (src.idx.eval κ e)).take 1] cs = _
      rw [hr]; cases bs[j] <;> rfl)
    he' (buffer?_eout S) (fun _ => by rw [ho]; exact out)
    (fun _ => by
      change ∀ y ∈ [1, bs[j].toNat, 0], y < 2
      cases bs[j] <;> decide)
  change Node.run _ _ _ _ _ _ = H.coins 0 >>= fun _ =>
    pure ((state s bs j).put "eout" (wr (buf bs j) (dst.idx.eval κ e) [1, bs[j].toNat, 0])) at h
  rw [ho, buf_step bs hj, hH0] at h
  simp only [LawfulFailure.pure_eq, pure_bind] at h
  unfold frameBit
  rw [h]
  simp only [state, Nat.succ_ne_zero, ite_false, LawfulFailure.pure_eq]
  split <;> simp only [put_put']

include hH0 in
theorem run {env : String → ℕ} {s : Store} {bs : List Bool}
    (hw : s.lookup "wC" = some (bitsToNats bs).toArray)
    (he : s.lookup "eout" = some (Array.replicate (2 * bs.length + 1) 0))
    (hl : bs.length = env "Lct") :
    Node.run (explutCircuit S) κ H frameLoop env s =
      pure (if bs.length = 0 then s else s.put "eout" (bitsToNats (frameBits bs)).toArray) := by
  have hlen : ("Lct" : Size).eval κ env = bs.length := hl.symm
  have hstep : ∀ j < ("Lct" : Size).eval κ env, ∀ t : Store, t = state s bs j →
      ∃ u, Node.run (explutCircuit S) κ H frameBit (bindVar env "j" j) t =
        pure u ∧ u = state s bs (j + 1) := by
    intro j hj t ht
    subst t
    rw [hlen] at hj
    exact ⟨_, step κ S H hH0 hw he hj, rfl⟩
  obtain ⟨t, ht, heq⟩ := ex_loop (I := fun j t => t = state s bs j) (s := s) (by rfl) hstep
  rw [heq, hlen, state, buf_done] at ht
  exact ht

include hH0 in
/-- At the actual Enc dimensions the loop gives exactly the original store. -/
theorem run_eq {s : Store} {bs : List Bool}
    (hw : s.lookup "wC" = some (bitsToNats bs).toArray)
    (he : s.lookup "eout" = some (Array.replicate (2 * envG S κ "Lct" + 1) 0))
    (hl : bs.length = envG S κ "Lct") :
    Node.run (explutCircuit S) κ H frameLoop (envG S κ) s =
      Node.run (explutCircuit S) κ H (.call ⟨Frame, Frame.tm⟩ ["Lct"] [{buf := "wC"}]
        [{buf := "eout"}]) (envG S κ) s := by
  have hp : 0 < bs.length := by
    rw [hl, envE_Lct]
    exact Nat.mul_pos (Nat.succ_pos _) (Nat.mul_pos (dims S κ).N_pos (dims S κ).K_pos)
  rw [run κ S H hH0 hw (by rw [hl]; exact he) hl, ite_eq_right hp.ne',
    run_frameCt S κ H hH0 hw he (by simp [hl])
      (fun x hx => lt_of_mem_bitsToNats (by simpa using hx)) (by simp),
    List.toList_toArray, fit_of_length (by simp [hl]), natsToBits_bitsToNats,
    wr_all _ _ (by simp [hl])]

end EncFrame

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
  have hLlen : L.length = envG S κ "Cc" * (dims S κ).N := by rw [hL, length_rlistE, envE_Cc]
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
  rw [EncFrame.run_eq κ S H hH0 hW hE (by simp [hLlen, hRB]),
    run_frameCt S κ H hH0 hW hE (by simp [hX, hRB])
    (fun x hx => lt_of_mem_bitsToNats (by simpa using hx)) (by simp)]
  simp only [LawfulFailure.pure_eq, pure_bind]
  rw [fit_of_length (by rw [length_bitsToNats, length_unchunk, hLlen, hRB]),
    natsToBits_bitsToNats, wr_all _ _ (by simp [hLlen, hRB])]
  have hsome : ((s.put "wC" (bitsToNats (unchunk (dims S κ).K L)).toArray).lookup "eout").isSome := by
    rw [lookup_put_ne' _ _ _ _ (by decide), he]; rfl
  simp only [List.mapM_cons, List.mapM_nil, Store.get, lookup_put_self' _ _ _ hsome,
    LawfulFailure.pure_eq, pure_bind]
  rw [hL, rlist_eq]
  rfl

end AdvancedCryptography.ExpLUT.Arch.EncRun

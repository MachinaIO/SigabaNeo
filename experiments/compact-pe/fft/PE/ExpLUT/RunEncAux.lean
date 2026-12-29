import PE.ExpLUT.RunEncTail

/-!
# Faster auxiliary work in binary ExpLUT encryption

Use the compact transform for the short digit times secret row seeds.
The product is in ring 52 of x1. Relocate it to ring zero
and pair it with the original digit in ring one for coefficient-wise
doubling. All scratch fits the existing x1 allocation.
-/

noncomputable section
set_option linter.overlappingInstances false
set_option maxRecDepth 100000
set_option maxHeartbeats 2200000

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.EncAux

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Blocks RowSeed
open AdvancedCryptography.PE.BranchingProgram

section Core
variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable {D : Dims} {κ S : ℕ} {H : Handler m} {env : Env} {s : Store} {σ : RB → ℕ → Rg D}
variable (hH0 : H.coins 0 = pure [])

include hH0 in
theorem seed_correct {src : RB} {j : ℕ} {x y : Rg D} {p : Plan}
    (r : Ready p D env) (hj : env "j" = j) (hl : j < G4 D)
    (hlen : 1 ≤ src.len D κ) (hne : src ≠ .x1) (hr : Rep D κ s σ)
    (hx : σ .VA j = x) (hy : σ src 0 = y) (hs : cnorm x ≤ 16) :
    ∃ w, Out D κ S H (seedBlock src) env s (Function.update σ .x1 w) ∧
      w 0 = x * y ∧ w 1 = x := by
  have hlim := r.reserve
  rw [altLimit D κ] at hlim
  have hspace := Nat.le_of_mul_le_mul_right hlim D.N_pos
  have n : ("N" : Size).eval κ env = 1 * D.N := by simp [Size.eval, r.n]
  have di : digitIdx.eval κ env = j * D.N := by
    simp [digitIdx, Index.eval, Size.eval, hj, r.n, Nat.mul_comm]
  have slot (b : ℕ) : (ix b).eval κ env = b * D.N := by
    simp [ix, Index.eval, Size.eval, r.n]
  obtain ⟨s1, e1, r1, l1⟩ := out_copy (S := S) (H := H) (n := 1)
    (b0 := .VA) (bo := .x1) (o0 := j) (oo := 56) (fun _ => x)
    hr n r.k di hl (slot _) (by omega)
    (fun z hz => by rw [show z = 0 by omega, Nat.add_zero, hx])
  obtain ⟨s2, e2, r2, l2⟩ := out_copy (S := S) (H := H) (n := 1)
    (b0 := src) (bo := .x1) (o0 := 0) (oo := 57) (i0 := ⟨0, []⟩) (fun _ => y)
    r1 n r.k (by simp [Index.eval, Size.eval]) hlen (slot _) (by omega)
    (fun z hz => by rw [show z = 0 by omega, Function.update_of_ne hne, Nat.add_zero, hy])
  simp only [Function.update_self, Function.update_idem] at r2
  let w := upd (upd (σ .x1) 56 1 (fun _ => x)) 57 1 (fun _ => y)
  let f := Schoolbook.flat D w
  have rp : Rep D κ s2 (Function.update σ .x1 (Schoolbook.pack D f)) := by
    rw [show f = Schoolbook.flat D w from rfl, Schoolbook.pack_flat]
    exact r2
  have first : Has f (56 * D.N) D.N (Schoolbook.coeff x) := by
    intro t ht
    unfold f
    rw [Schoolbook.flat_at _ _ ht]
    simp [w, upd]
  have second : Has f (57 * D.N) D.N (Schoolbook.coeff y) := by
    intro t ht
    unfold f
    rw [Schoolbook.flat_at _ _ ht]
    simp [w, upd]
  obtain ⟨s3,g,e3,r3,hg,_,l3⟩ :=
    altSchedule_run (S := S) hH0 (logUnits_good D) r f x y first second hs s2 σ rp
  have prod : Schoolbook.pack D g 52 = x * y := altPack_of_has hg
  obtain ⟨s4,e4,r4,l4⟩ := out_copy (S := S) (H := H) (n := 1)
    (b0 := .x1) (bo := .x1) (o0 := 52) (oo := 0) (io := ⟨0, []⟩) (fun _ => x * y)
    r3 n r.k (slot _) (by omega) (by simp [Index.eval, Size.eval]) (by omega)
    (fun z hz => by rw [show z = 0 by omega, Function.update_self, Nat.add_zero, prod])
  obtain ⟨s5,e5,r5,l5⟩ := out_copy (S := S) (H := H) (n := 1)
    (b0 := .VA) (bo := .x1) (o0 := j) (oo := 1) (io := ⟨"N", []⟩) (fun _ => x)
    r4 n r.k di hl (by simp [Index.eval, Size.eval, r.n]) (by omega)
    (fun z hz => by simp [show z = 0 by omega, hx])
  simp only [Function.update_self, Function.update_idem] at r5
  refine ⟨_, ⟨s5, ?_, r5, fun z hz => ?_⟩, by simp [upd], by simp [upd]⟩
  · simp only [RB.name] at e1 e2 e4 e5
    simp only [RB.name, seedBlock, copyHigh, Node.run_seq, Node.runAll_append, Node.runAll_cons,
      Node.runAll_nil, e1, e2, e3, e4, e5, LawfulFailure.pure_eq, pure_bind]
  · rw [l5 z hz,l4 z hz,l3 z hz,l2 z hz,l1 z hz]

include hH0 in
/-- **The digit tensor product with one ordinary product per row.** The row `j` of
`ScaleG(u, v)` is the gadget expansion of `(u_j v_0, u_j)` when `v_1 = 1`. -/
theorem gadget_correct {p : Plan} (ready : Ready p D env) (src : RB) (u v : ℕ → Rg D)
    (hlen : 1 ≤ src.len D κ) (hx : src ≠ .x1) (hb : src ≠ .big2)
    (hu16 : ∀ j, cnorm (u j) ≤ 16) (hr : Rep D κ s σ)
    (hN : env "N" = D.N) (hK : env "K" = D.K)
    (hc : env "C2" = C2 D) (hg : env "G4" = G4 D)
    (hu : ∀ j < G4 D, σ .VA (0 + j) = u j) (hv0 : σ src 0 = v 0) (hv1 : v 1 = 1) :
    ∃ w, Out D κ S H (gadget src) env s
      (Function.update (Function.update σ .x1 w) .big2 (scaleGF D u v)) := by
  let f := scaleGF D u v
  let I := fun n t => ∃ w, Rep D κ t (stateAt σ .big2 f n w) ∧
    ∀ a, (∀ b : RB, b.name ≠ a) → t.lookup a = s.lookup a
  have hi : I (0 * C2 D) s := by
    have he : upd (σ .big2) 0 (0 * C2 D) f = σ .big2 := by funext r; simp [upd]
    exact ⟨σ .x1, by simpa only [stateAt, he, Function.update_eq_self] using hr, fun _ _ => rfl⟩
  have hG : ("G4" : Size).eval κ env = G4 D := hg
  suffices hrow : ∀ j < ("G4" : Size).eval κ env, ∀ t, I (j * C2 D) t →
      ∃ t', Node.run (explutCircuit S) κ H (gadgetRow src) (bindVar env "j" j) t = pure t' ∧
        I ((j + 1) * C2 D) t' by
    obtain ⟨t, ht, w, hrep, hl⟩ := ex_loop (I := fun j => I (j * C2 D)) hi hrow
    rw [hG, ScaleRows.volume] at hrep
    have he : (Function.update σ .x1 w) RB.big2 = σ .big2 := by simp
    simp only [stateAt, ← he] at hrep
    exact ⟨w, t, ht, rep_full (b := .big2) hrep, hl⟩
  intro j hj t ht
  rw [hG] at hj
  obtain ⟨w, ht, hlk⟩ := ht
  have hbound : j * C2 D + C2 D ≤ CD D := by
    rw [← Nat.succ_mul, ← ScaleRows.volume]
    exact Nat.mul_le_mul_right _ hj
  have hC2 : C2 D = 2 * D.K := rfl
  let e := bindVar env "j" j
  have hk : e "K" = D.K := by simp [e, bindVar, hK]
  have hn : e "N" = D.N := by simp [e, bindVar, hN]
  have hVA : stateAt σ .big2 f (j * C2 D) w .VA j = u j := by
    simpa [stateAt] using hu j hj
  unfold gadgetRow
  apply ex_seq
  obtain ⟨w1, ⟨t1, he1, hr1, hl1⟩, hw0, hw1⟩ := seed_correct (S := S) hH0
    (ready.of_bind "j" j (by decide)) (by simp [bindVar]) hj hlen hx ht
    hVA (by rw [stateAt, Function.update_of_ne hb, Function.update_of_ne hx, hv0]) (hu16 j)
  rw [Node.runAll_cons, he1, LawfulFailure.pure_eq, pure_bind]
  have hr1' : Rep D κ t1 (stateAt σ .big2 f (j * C2 D) w1) := by
    unfold stateAt at hr1 ⊢
    rw [Function.update_comm (show RB.big2 ≠ RB.x1 by decide), Function.update_idem] at hr1
    exact hr1
  obtain ⟨t2, h2, w2, hr2, hl2⟩ := run_expandTo (S := S) (env := e) (d := rowIndex)
    (fun _ => u j) v f (j * C2 D) (by decide) (by simp only [RB.len]; omega)
    (fun r hr i hi => by
      have hlt : r * D.K + i < C2 D := by
        have := Nat.mul_le_mul_right D.K (show r ≤ 1 by omega)
        omega
      show scaleGF D u v _ = _
      rw [Doubling.entry _ v r i hr hi, ScaleRows.row_eq u v j _ hlt, Nat.add_assoc])
    hn hk
    (fun r i => by simp [rowIndex, Index.eval, Size.eval, e, bindVar, hN, hK, hc]; ring)
    (fun r hr i t τ a h ha => out_dblWords hH0 h (by simp [e, bindVar, hN]) (by simp [e, bindVar, hK])
      (by simp [bindVar]) hr ha) hr1'
    (fun r hr => by
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      · rw [hw0]; simp [Doubling.value, gad]
      · rw [hw1]; simp [Doubling.value, gad, hv1])
  refine ⟨t2, by rw [Node.runAll_cons, h2, LawfulFailure.pure_eq, pure_bind, Node.runAll_nil,
    LawfulFailure.pure_eq], w2, ?_, fun a ha => (hl2 a ha).trans ((hl1 a ha).trans (hlk a ha))⟩
  rw [Nat.succ_mul, hC2]
  rw [hC2] at hr2
  exact hr2

include hH0 in
/-- **The seed of the third loop.** One schoolbook product and a copy, then the doublings. -/
theorem ex_seed_words {bx byy bc : RB} {ix iy ic : Index} {p o q : ℕ} {x y c : Rg D}
    {ns : List Node} {Q : Store → Prop} (u v : ℕ → Rg D) (hr : Rep D κ s σ)
    (hk : env "K" = D.K) (hn : env "N" = D.N)
    (hix : ∀ i j, ix.eval κ (Schoolbook.ijEnv env i j) = p * D.N)
    (hiy : ∀ i j, iy.eval κ (Schoolbook.ijEnv env i j) = o * D.N)
    (hic : ic.eval κ env = q * D.N)
    (hl : p + 1 ≤ bx.len D κ) (hb : o + 1 ≤ byy.len D κ) (hq : q + 1 ≤ bc.len D κ)
    (hx : bx ≠ .x1) (hy : byy ≠ .x1) (hc : bc ≠ .x1)
    (hxx : σ bx p = x) (hyy : σ byy o = y) (hcc : σ bc q = c) (hshort : cnorm x ≤ 16)
    (h0 : x * y = Doubling.value u v 0 0) (h1 : c = Doubling.value u v 1 0)
    (k : ∀ s' (τ : RB → ℕ → Rg D), Rep D κ s' τ → τ .g2 = scaleGF D u v →
      (∀ b, b ≠ .g2 → b ≠ .x1 → τ b = σ b) →
      (∀ a, (∀ b : RB, b.name ≠ a) → s'.lookup a = s.lookup a) →
      ∃ s'', (Node.runAll (explutCircuit S) κ H ns env s' : m Store) = pure s'' ∧ Q s'') :
    ∃ s'', (Node.runAll (explutCircuit S) κ H (Schoolbook.clear :: Schoolbook.grid bx byy ix iy ::
      Schoolbook.foldAt .x1 ⟨0, []⟩ :: copyHigh bc ic :: expandTo .g2 cacheIndex dblWords :: ns) env s : m Store) =
        pure s'' ∧ Q s'' := by
  refine ex_conv hH0 hr hk hn hix hiy hic hl hb hq hx hy hc hxx hyy hcc hshort ?_
  intro w t1 hr1 hw0 hw1 hl1
  have he : upd (σ .g2) 0 0 (scaleGF D u v) = σ .g2 := by funext r; simp [upd]
  have hr1' : Rep D κ t1 (stateAt σ .g2 (scaleGF D u v) 0 w) := by
    unfold stateAt
    rw [he, show σ .g2 = (Function.update σ .x1 w) .g2 by simp, Function.update_eq_self]
    exact hr1
  obtain ⟨t2, h2, w2, hr2, hl2⟩ := run_expandTo (S := S) (d := cacheIndex) u v
    (scaleGF D u v) 0 (by decide) (by simp only [RB.len, C2]; omega)
    (fun r hr i hi => by rw [Nat.zero_add, Doubling.entry u v r i hr hi]) hn hk
    (fun r i => by simp [cacheIndex, Index.eval, Size.eval, bindVar, hn, hk]; ring)
    (fun r hr i t τ a h ha => out_dblWords hH0 h (by simp [bindVar, hn]) (by simp [bindVar, hk])
      (by simp [bindVar]) hr ha) hr1'
    (fun r hr => by
      rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
      · rw [hw0, h0]
      · rw [hw1, h1])
  rw [Node.runAll_cons, h2, LawfulFailure.pure_eq, pure_bind]
  have hrep : Rep D κ t2 (Function.update (Function.update σ .x1 w2) .g2 (scaleGF D u v)) := by
    have hh : (Function.update σ .x1 w2) RB.g2 = σ .g2 := by simp
    simp only [stateAt, Nat.zero_add, ← hh] at hr2
    exact rep_full (b := .g2) hr2
  exact k t2 _ hrep (Function.update_self ..)
    (fun _ hb hx => by rw [Function.update_of_ne hb, Function.update_of_ne hx])
    (fun a h => (hl2 a h).trans (hl1 a h))

/-! ### A single secret automorphism

For the inverse use b groups of 2^(t+d) scatter rounds. Their sum is
(2^b - 1) 2^t. Only the first three rings of big2 are needed here.
This uses only additions in the size language and no reverse indices.
-/

open AutScatter

theorem fold_power (D : Dims) (t neg : ℕ) (ht : t < D.b) (x : Rg D) :
    sigmaE D.N D.K D.W ((2 ^ (if neg = 1 then D.b else 1) - 1) * 2 ^ t) x =
      sigmaE D.N D.K D.W (expOf D.W (2 ^ t) neg) x := by
  by_cases hn : neg = 1
  · have h : 2 ^ t < D.W := Nat.pow_lt_pow_right (by decide) ht
    have he : (D.W - 1) * 2 ^ t = D.W - 2 ^ t + D.W * (2 ^ t - 1) := by
      rw [Nat.sub_mul, one_mul, Nat.mul_sub, Nat.mul_one]
      have := Nat.le_mul_of_pos_right D.W (Nat.two_pow_pos t)
      omega
    simp only [hn, ↓reduceIte, expOf, sigmaE]
    change aut D.N (gGen D.N D.W ^ ((D.W - 1) * 2 ^ t)) x = _
    rw [he, ← aut_mod_two_n, ← aut_mod_two_n (gGen D.N D.W ^ (D.W - 2 ^ t))]
    have eq : ((gGen D.N D.W ^ (D.W - 2 ^ t + D.W * (2 ^ t - 1)) : ℕ) : ZMod (2 * D.N)) =
        ((gGen D.N D.W ^ (D.W - 2 ^ t) : ℕ) : ZMod (2 * D.N)) := by
      have hord : orderOf (gGen D.N D.W : ZMod (2 * D.N)) = D.W :=
        orderOf_gGen (b := D.b) (n := D.N) D.h2 D.N_pos
      push_cast
      have ho := pow_orderOf_eq_one (gGen D.N D.W : ZMod (2 * D.N))
      rw [hord] at ho
      rw [pow_add, pow_mul, ho, one_pow, mul_one]
    rw [(ZMod.natCast_eq_natCast_iff' _ _ _).mp eq]
  · simp [hn, expOf]

include hH0 in
theorem iter_size {sz : Size} {sc bd : RB} {x : Rg D} {c W M j : ℕ}
    (hr : Rep D κ s σ)
    (hk : env "K" = D.K) (hn : env "N" = D.N) (hW : env "W" = W) (hM : env "NW" = M)
    (hcol : env "col" = c) (hNM : M * W = D.N) (hj : sz.eval κ env = j)
    (h3 : 3 ≤ sc.len D κ) (hc : c < bd.len D κ) (hne : sc ≠ bd) (hx : σ bd c = x) :
    ∃ w, Out D κ S H (.loop "it" sz (round sc bd)) env s
      (Function.update (Function.update σ sc w) bd
        (upd (σ bd) c 1 (fun _ => aut D.N ((1 + 2 * M) ^ j) x))) := by
  let I := fun i t => ∃ w, Rep D κ t (Function.update (Function.update σ sc w) bd
      (upd (σ bd) c 1 (fun _ => aut D.N ((1 + 2 * M) ^ i) x))) ∧
    ∀ a, (∀ b : RB, b.name ≠ a) → t.lookup a = s.lookup a
  have init : I 0 s := by
    refine ⟨σ sc, rep_congr hr fun b r _ => ?_, fun _ _ => rfl⟩
    by_cases hb : b = bd
    · subst hb
      simp only [Function.update_self, pow_zero, aut_one, upd]
      split_ifs with h
      · rw [← hx]; congr 1; omega
      · rfl
    · by_cases hs : b = sc
      · subst hs; simp [hb]
      · simp [hb]
  have step : ∀ i < sz.eval κ env, ∀ t, I i t →
      ∃ t', (Node.run (explutCircuit S) κ H (round sc bd) (bindVar env "it" i) t : m Store) =
        pure t' ∧ I (i + 1) t' := by
    intro i _ t ⟨w, hrt, hl⟩
    obtain ⟨w', t', e, hr', hl'⟩ := out_round (S := S) (H := H) (env := bindVar env "it" i)
      (x := aut D.N ((1 + 2 * M) ^ i) x) hH0 hrt (by simp [bindVar, hk]) (by simp [bindVar, hn])
      (by simp [bindVar, hW]) (by simp [bindVar, hM]) (by simp [bindVar, hcol]) hNM h3 hc hne
      (by simp [upd])
    rw [Function.update_self, upd_upd_one, update_four hne, aut_aut (odd_g M), ← pow_succ'] at hr'
    exact ⟨t', e, w', hr', fun a ha => (hl' a ha).trans (hl a ha)⟩
  obtain ⟨t, e, hI⟩ := ex_loop init step
  rw [show sz.eval κ env = j from hj] at hI
  obtain ⟨w, hrt, hl⟩ := hI
  exact ⟨w, t, e, hrt, hl⟩

include hH0 in
theorem secret_correct {σ : RB → ℕ → Rg (dims S κ)} {k neg : ℕ} (hk : k < (dims S κ).b)
    (hr : Rep (dims S κ) κ s σ) {sx : Rg (dims S κ)} (hv : σ .sv = svF (dims S κ) sx) :
    ∃ w, Out (dims S κ) κ S H (secretAut neg) (bindVar (envG S κ) "t" k) s
      (Function.update (Function.update σ .big2 w) .sw (upd (σ .sw) 0 1
        fun r => sigmaE (dims S κ).N (dims S κ).K (2 ^ (dims S κ).b)
          (expOf (2 ^ (dims S κ).b) (2 ^ k) neg) (svF (dims S κ) sx r))) := by
  let D := dims S κ
  let E := bindVar (bindVar (envG S κ) "t" k) "col" 0
  let M := envG S κ "NW"
  have hN : E "N" = D.N := by simp [E, D, bindVar, envE_N]
  have hK : E "K" = D.K := by simp [E, D, bindVar, envE_K]
  have hM : M * D.W = D.N := envE_NW S κ
  have hi : zipIndex.eval κ E = 0 * D.N := by simp [zipIndex, Index.eval, E, bindVar]
  obtain ⟨s1, e1, r1, l1⟩ := out_copy (S := S) (H := H) (n := 1) (c := "N")
    (b0 := .sv) (bo := .sw) (o0 := 0) (oo := 0) (fun _ => sx)
    hr (by simp [Size.eval,hN,D]) hK hi (by simp [RB.len]) hi (by simp [RB.len])
    (fun i h => by rw [show i = 0 by omega, hv]; rfl)
  let val := fun d => aut D.N ((1 + 2*M)^((2^d - 1) * 2^k)) sx
  let I := fun d t => ∃ w, Rep D κ t (Function.update (Function.update σ .big2 w)
    .sw (upd (σ .sw) 0 1 (fun _ => val d))) ∧
    ∀ a, (∀ b : RB, b.name ≠ a) → t.lookup a = s.lookup a
  have init : I 0 s1 :=
    ⟨σ .big2, by simpa [val, aut_one] using r1, l1⟩
  have step : ∀ d < (depth neg).eval κ E, ∀ t, I d t →
      ∃ t', Node.run (explutCircuit S) κ H
        (.loop "it" (.pow2 (.add "t" "d")) (round .big2 .sw)) (bindVar E "d" d) t =
          pure t' ∧ I (d+1) t' := by
    intro d _ t ⟨w,ht,hl⟩
    have hspace : 3 ≤ RB.big2.len D κ := by
      simp only [RB.len, CD]
      have := D.hK
      exact (show 3 ≤ 8*D.K by omega).trans ((Nat.le_mul_of_pos_right _ D.K_pos).trans (Nat.le_mul_of_pos_right _ D.K_pos))
    obtain ⟨w', t', e, hr', hl'⟩ := iter_size (S := S) (env := bindVar E "d" d)
      (sz := .pow2 (.add "t" "d")) (sc := .big2) (bd := .sw) (c := 0) (j := 2^(k+d))
      (x := val d) hH0 ht (by simp [bindVar,hK,D]) (by simp [bindVar,hN,D])
      (by simp [bindVar,E,envE_W,D,Dims.W]) (by simp [bindVar,E,M])
      (by simp [bindVar,E]) hM (by simp [Size.eval,E,bindVar]) hspace
      (by simp [RB.len]) (by decide) (by simp [upd])
    have hv' : aut D.N ((1 + 2*M)^(2^(k+d))) (val d) = val (d+1) := by
      have he : 2^(k+d) + (2^d - 1)*2^k = (2^(d+1) - 1)*2^k := by
        rw [pow_add, Nat.mul_comm (2^k), ← Nat.add_mul]
        congr 1
        rw [pow_succ]
        have := Nat.two_pow_pos d
        omega
      unfold val
      rw [aut_aut ((odd_g M).pow), ← pow_add, he]
    rw [Function.update_self, upd_upd_one, update_four (by decide), hv'] at hr'
    exact ⟨t',e,w',hr',fun a ha => (hl' a ha).trans (hl a ha)⟩
  obtain ⟨t,et,w,rt,lt⟩ := ex_loop init step
  have last : val ((depth neg).eval κ E) =
      sigmaE D.N D.K D.W (expOf D.W (2^k) neg) sx := by
    rw [← fold_power D k neg hk sx, sigmaE, gGen_eq (Nat.two_pow_pos _) hM]
    have hd : (depth neg).eval κ E = if neg = 1 then D.b else 1 := by
      unfold depth
      split <;> simp [Size.eval,E,bindVar,envE_b,D]
    rw [hd]
  rw [last] at rt
  refine ⟨w,t,?_,?_,lt⟩
  · rw [secretAut, Node.run_loop]
    change (List.range 1).foldlM _ s = _
    rw [show List.range 1 = [0] by rfl, List.foldlM_cons]
    simp only [Node.run_seq, Node.runAll_cons, Node.runAll_nil, List.foldlM_nil,
      LawfulFailure.pure_eq, bind_pure]
    change (Node.run _ _ _ _ E s >>= fun u => Node.run _ _ _ (powerRounds neg) E u) = _
    rw [e1, LawfulFailure.pure_eq, pure_bind]
    simpa only [powerRounds, LawfulFailure.pure_eq] using et
  · have heq : upd (σ .sw) 0 1
        (fun r => sigmaE D.N D.K D.W (expOf D.W (2^k) neg) (svF D sx r)) =
        upd (σ .sw) 0 1 (fun _ => sigmaE D.N D.K D.W (expOf D.W (2^k) neg) sx) := by
      apply upd_congr'
      intro i hi
      rw [show i = 0 by omega]
      rfl
    rw [← heq] at rt
    exact rt

end Core
end AdvancedCryptography.ExpLUT.Arch.EncRun.EncAux

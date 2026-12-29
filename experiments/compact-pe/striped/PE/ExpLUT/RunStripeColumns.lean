import PE.ExpLUT.RunStripeProduct

/-! # One complete column of the third encryption loop -/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
  {S : ℕ} {H : Handler m}

def ColumnOut (D : Dims) (κ S : ℕ) (a : Plan) (H : Handler m)
    (n : Node) (env : Env) (s : Store) (σ : RB → ℕ → Rg D) : Prop :=
  ∃ t, (Node.run (explutCircuit S) κ H n env s : m Store) = pure t ∧ Rep D κ t σ ∧
    Available D a t ∧ Outside s t

/-- Each column stages the short ring `bx[0]` at `x1[56]` and the public ring at `x1[57]`. It runs
the block schedule, copies `x1[52]` to `bo[col]` and adds the paired public ring. -/
def columns (u : Units) (sz : Size) (bx bo : RB) (i j : Index) : Node :=
  .loop "col" sz (.seq (([.copy ⟨RB.x1.name, ix 56⟩ ⟨bx.name, ⟨0, []⟩⟩ "N",
      .copy ⟨RB.x1.name, ix 57⟩ ⟨RB.mpk.name, i⟩ "N"] ++ fullSchedule u) ++
    [.copy ⟨bo.name, ⟨0, [("col", "N")]⟩⟩ ⟨RB.x1.name, ix 52⟩ "N",
     Schoolbook.CoeffZip.ringNode false bo .mpk bo ⟨0, [("col", "N")]⟩ j ⟨0, [("col", "N")]⟩]))

set_option maxHeartbeats 1600000 in
theorem out_columns {D : Dims} {κ : ℕ} {u : Units} {p : Plan} {env : String → ℕ}
    {s : Store} {σ : RB → ℕ → Rg D} {sz : Size} {n o : ℕ} {bx bo : RB} {i j : Index}
    (hH0 : H.coins 0 = pure []) (hu : altUnitsGood D u)
    {a : Plan} (hb' : BuffersOK S) (law : ProductLaw D p a)
    (hready : ∀ c, Geometry D κ p a (bindVar env "col" c))
    (hav : Available D a s) (hone : σ .one 0 = 1) (hbo : RB.one ≠ bo)
    (x mp : ℕ → Rg D) (hsx : cnorm (x 0) ≤ 16) (hr : Rep D κ s σ)
    (hn : sz.eval κ env = n) (hN : env "N" = D.N) (hK : env "K" = D.K)
    (hi : ∀ c, i.eval κ (bindVar env "col" c) = (o + c) * D.N)
    (hj : ∀ c u, j.eval κ (bindVar (bindVar env "col" c) "zi" u) = (o + (n + c)) * D.N)
    (hb : o + 2 * n ≤ RB.mpk.len D κ) (ho : n ≤ bo.len D κ)
    (hl : 1 ≤ bx.len D κ) (hxb : bx ≠ bo) (hmb : RB.mpk ≠ bo)
    (hxs : bx ≠ .x1) (hos : bo ≠ .x1)
    (hx : σ bx 0 = x 0) (h1 : x 1 = 1) (hm : σ .mpk = mp) :
    ∃ w, ColumnOut D κ S a H (columns u sz bx bo i j) env s
      (Function.update (Function.update σ .x1 w) bo (upd (σ bo) 0 n (vecMatF D mp 2 n x o))) := by
  let g := vecMatF D mp 2 n x o
  let state := fun c w => Function.update (Function.update σ .x1 w) bo (upd (σ bo) 0 c g)
  let I := fun c t => ∃ w, Rep D κ t (state c w) ∧
    Available D a t ∧ Outside s t
  have init : I 0 s := by
    have e : state 0 (σ .x1) = σ := by
      funext b r
      by_cases h : b = bo
      · subst b; simp [state, upd]
      · simp [state, h]
    exact ⟨σ .x1, by rw [e]; exact hr, hav, fun _ _ _ => rfl⟩
  unfold columns
  generalize he : Node.seq _ = body
  suffices step : ∀ c < sz.eval κ env, ∀ t, I c t →
      ∃ t', (Node.run (explutCircuit S) κ H body (bindVar env "col" c) t : m Store) =
        pure t' ∧ I (c + 1) t' by
    obtain ⟨s', heq, hs⟩ := ex_loop init step
    rw [hn] at hs
    obtain ⟨w, hw⟩ := hs
    exact ⟨w, s', heq, hw⟩
  subst body
  intro c hc t ⟨w, ht, av, hlk⟩
  rw [hn] at hc
  have r := (hready c).outer
  have hN' := r.n
  have hK' := r.k
  have hlim := r.reserve
  have hx1 : 64 ≤ RB.x1.len D κ := by
    have := altLimit D κ
    rw [this] at hlim
    exact Nat.le_of_mul_le_mul_right hlim D.N_pos
  set E := bindVar env "col" c with hE
  -- stage both inputs
  have c1 := out_copy (S := S) (H := H) (c := "N") (n := 1) (b0 := bx) (bo := .x1) (o0 := 0)
    (oo := 56) (i0 := ⟨0, []⟩) (io := ix 56) (fun _ => x 0) ht
    (by simp [Size.eval, hN']) hK' (by simp [Index.eval, Size.eval]) (by omega)
    (by simp [ix, Index.eval, Size.eval, hN']) (by omega)
    (fun r hr => by
      have : r = 0 := by omega
      subst this
      simp [state, hxb, hxs, hx])
  obtain ⟨s1, e1, r1, l1⟩ := c1
  set σ1 := Function.update (state c w) .x1 (upd (state c w .x1) 56 1 (fun _ => x 0)) with hσ1
  have c2 := out_copy (S := S) (H := H) (c := "N") (n := 1) (b0 := .mpk) (bo := .x1)
    (o0 := o + c) (oo := 57) (i0 := i) (io := ix 57) (fun _ => mp (o + c)) r1
    (by simp [Size.eval, hN']) hK' (hi c) (by omega)
    (by simp [ix, Index.eval, Size.eval, hN']) (by omega)
    (fun r hr => by
      have : r = 0 := by omega
      subst this
      simp [hσ1, state, hmb, hm])
  obtain ⟨s2, e2, r2, l2⟩ := c2
  set σ2 := Function.update σ1 .x1 (upd (σ1 .x1) 57 1 (fun _ => mp (o + c))) with hσ2
  -- the block schedule
  set f := Schoolbook.flat D (σ2 .x1) with hf
  have hr2 : Rep D κ s2 (Function.update σ2 .x1 (Schoolbook.pack D f)) := by
    rw [hf, Schoolbook.pack_flat, Function.update_eq_self]; exact r2
  have hfx : Has f (56 * D.N) D.N (Schoolbook.coeff (x 0)) := by
    intro t ht'
    rw [hf, Schoolbook.flat_at _ _ ht']
    simp [hσ2, hσ1, upd]
  have hfy : Has f (57 * D.N) D.N (Schoolbook.coeff (mp (o + c))) := by
    intro t ht'
    rw [hf, Schoolbook.flat_at _ _ ht']
    simp [hσ2, upd]
  have hona : σ2 .one 0 = 1 := by simp [hσ2,hσ1,state,hbo,hone]
  obtain ⟨s3,g3,e3,r3,h3,av3,l3⟩ :=
    schedule_run (H := H) move_stripe inverse_stripe hb' (hready c) law hH0 hu
      f (x 0) (mp (o+c)) hfx hfy hsx s2 σ2 hr2 ((av.keep l1).keep l2) hona
  rw [← hE] at e3
  unfold storeX at r3
  -- copy out and add the pair
  have hcopy : Schoolbook.pack D g3 52 = x 0 * mp (o + c) := altPack_of_has h3
  set σ3 := Function.update σ2 .x1 (Schoolbook.pack D g3) with hσ3
  have c4 := out_copy (S := S) (H := H) (c := "N") (n := 1) (b0 := .x1) (bo := bo)
    (o0 := 52) (oo := c) (i0 := ix 52) (io := ⟨0, [("col", "N")]⟩) (fun _ => x 0 * mp (o + c)) r3
    (by simp [Size.eval, hN']) hK' (by simp [ix, Index.eval, Size.eval, hN']) (by omega)
    (by simp [hE, Index.eval, Size.eval, bindVar, hN]; ring) (by omega)
    (fun r hr => by
      have : r = 0 := by omega
      subst this
      simp [hσ3, hcopy])
  obtain ⟨s4, e4, r4, l4⟩ := c4
  have hcol : ∀ u, (⟨0, [("col", "N")]⟩ : Index).eval κ (bindVar E "zi" u) = c * D.N := by
    intro u; simp [hE, Index.eval, Size.eval, bindVar, hN, Nat.mul_comm]
  have c5 := Schoolbook.CoeffZip.out_ring (S := S) (H := H) false (a := bo) (b := .mpk) (dst := bo)
    (p := c) (q := o + (n + c)) (r := c) hH0 (x 0 * mp (o + c)) (mp (o + (n + c))) r4
    (by simp [hE, bindVar, hN]) hK' hcol (by omega) (hj c) (by omega) hcol (by omega)
    (by simp [upd])
    (by simp [hσ3, hσ2, hσ1, state, hmb, hm])
  obtain ⟨s5, e5, r5, l5⟩ := c5
  refine ⟨s5, ?_, ?_⟩
  · simp only [Node.run_seq, Node.runAll_append, Node.runAll_cons, Node.runAll_nil, e1, e2, e3,
      e4, e5, LawfulFailure.pure_eq, pure_bind]
  · refine ⟨Schoolbook.pack D g3, ?_,(av3.keep l4).keep l5,fun a ha hs => ?_⟩
    · have hv : x 0 * mp (o + c) + mp (o + (n + c)) = g c := by
        simp [g, vecMatF, Finset.sum_range_succ, h1]
      have hupd : upd (upd (upd (σ bo) 0 c g) c 1 (fun _ => x 0 * mp (o + c))) c 1
          (fun _ => Schoolbook.CoeffZip.combine false (x 0 * mp (o + c)) (mp (o + (n + c)))) =
          upd (σ bo) 0 (c + 1) g := by
        funext r'
        simp only [upd, Schoolbook.CoeffZip.combine, Bool.false_eq_true, ite_false]
        rcases lt_trichotomy r' c with h | rfl | h
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_left ⟨by omega, by omega⟩,
            ite_eq_left ⟨by omega, by omega⟩]
        · rw [ite_eq_left ⟨le_rfl, by omega⟩, ite_eq_left ⟨by omega, by omega⟩, Nat.sub_zero, hv]
        · rw [ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
      have e3 : σ3 bo = upd (σ bo) 0 c g := by
        simp [hσ3, hσ2, hσ1, state, Function.update_of_ne hos]
      convert r5 using 1
      funext b r'
      by_cases hb' : b = bo
      · subst hb'
        rw [Function.update_self, Function.update_self, e3, hupd]
        simp [state]
      · rw [Function.update_of_ne hb', Function.update_of_ne hb']
        by_cases hx1' : b = .x1
        · subst hx1'
          simp [state, hσ3, Function.update_of_ne hos.symm]
        · simp [state, hσ3, hσ2, hσ1, hb', hx1']
    · rw [l5 a ha, l4 a ha, l3 a ha hs, l2 a ha, l1 a ha, hlk a ha hs]


theorem then_columns {D : Dims} {κ : ℕ} {a : Plan} {env : Env}
    {n : Node} {ns : List Node} {Q : Store → Prop} {s : Store} {σ : RB → ℕ → Rg D}
    {bo : RB} {g : ℕ → Rg D}
    (h : ∃ w, ColumnOut D κ S a H n env s (Function.update (Function.update σ .x1 w) bo g))
    (k : ∀ s' (τ : RB → ℕ → Rg D), Rep D κ s' τ → τ bo = g →
      (∀ b, b ≠ bo → b ≠ .x1 → τ b = σ b) → Available D a s' → Outside s s' →
      ∃ s'', (Node.runAll (explutCircuit S) κ H ns env s' : m Store) = pure s'' ∧ Q s'') :
    ∃ s'', (Node.runAll (explutCircuit S) κ H (n :: ns) env s : m Store) = pure s'' ∧ Q s'' := by
  obtain ⟨w,t,rt,hr,ha,hl⟩ := h
  obtain ⟨t',r',h'⟩ := k t _ hr (Function.update_self ..)
    (fun _ hb hx => by rw [Function.update_of_ne hb,Function.update_of_ne hx]) ha hl
  exact ⟨t',by rw [Node.runAll_cons,rt,LawfulFailure.pure_eq,pure_bind,r'],h'⟩

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes

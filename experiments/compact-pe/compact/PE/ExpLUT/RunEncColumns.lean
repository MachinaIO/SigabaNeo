import PE.ExpLUT.RunEncSteps

/-! Columnwise evaluation of a two-row product whose last multiplier equals one. -/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim

/-- A row-major two-row product with second multiplier one. Both row
indices include the inner column variable, in coefficient units. -/
def unitCols (sz : Size) (bx bo : RB) (i j : Index) : Node :=
  .loop "col" sz (.seq [
    .call ⟨VecMat, VecMat.tm⟩ [1, 1, "N", "K"]
      [⟨bx.name, ⟨0, []⟩⟩, ⟨RB.mpk.name, i⟩] [⟨bo.name, ⟨0, [("col", "N")]⟩⟩],
    .call ⟨RAdd, RAdd.tm⟩ [1, "N", "K"]
      [⟨bo.name, ⟨0, [("col", "N")]⟩⟩, ⟨RB.mpk.name, j⟩]
      [⟨bo.name, ⟨0, [("col", "N")]⟩⟩]])

private theorem upd_col {α : Type} (f g : ℕ → α) (c : ℕ) (p q : ℕ → α)
    (hq : q 0 = g c) :
    upd (upd (upd f 0 c g) c 1 p) c 1 q = upd f 0 (c + 1) g := by
  funext r
  rcases lt_trichotomy r c with hr|hr|hr
  · rw [upd_lt hr, upd_lt hr]
    simp [upd, hr, show r < c + 1 by omega]
  · subst r
    simp [upd, hq]
  · rw [upd_ge (by omega), upd_ge (by omega), upd_ge (by omega), upd_ge (by omega)]

section UnitCols
variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable {κ S : ℕ} {H : Handler m}

set_option maxHeartbeats 600000 in
/-- Returns precisely the buffer update expected from the wide VecMat.
The store is tracked throughout the loop, including all unrelated buffers. -/
theorem out_unitCols {D : Dims} {env : String → ℕ} {s : Store} {σ : RB → ℕ → Rg D}
    {sz : Size} {n o : ℕ} {bx bo : RB} {i j : Index}
    (hH0 : H.coins 0 = pure []) (x mp : ℕ → Rg D) (hr : Rep D κ s σ)
    (hn : sz.eval κ env = n) (hN : env "N" = D.N) (hK : env "K" = D.K)
    (hi : ∀ c, i.eval κ (bindVar env "col" c) = (o + c) * D.N)
    (hj : ∀ c, j.eval κ (bindVar env "col" c) = (o + (n + c)) * D.N)
    (hb : o + 2 * n ≤ RB.mpk.len D κ) (ho : n ≤ bo.len D κ)
    (hl : 1 ≤ bx.len D κ) (hxb : bx ≠ bo) (hmb : RB.mpk ≠ bo)
    (hx : σ bx 0 = x 0) (h1 : x 1 = 1) (hm : σ .mpk = mp) :
    Out D κ S H (unitCols sz bx bo i j) env s
      (Function.update σ bo (upd (σ bo) 0 n (vecMatF D mp 2 n x o))) := by
  let g := vecMatF D mp 2 n x o
  let state := fun c => Function.update σ bo (upd (σ bo) 0 c g)
  let I := fun c t => Rep D κ t (state c) ∧
    ∀ a, (∀ b : RB, b.name ≠ a) → t.lookup a = s.lookup a
  have init : I 0 s := by
    have e : state 0 = σ := by
      funext b r
      by_cases h : b = bo
      · subst b; simp [state, upd]
      · simp [state, h]
    exact ⟨e.symm ▸ hr, fun _ _ => rfl⟩
  unfold unitCols
  generalize he : Node.seq _ = body
  suffices step : ∀ c < sz.eval κ env, ∀ t, I c t →
      ∃ t', (Node.run (explutCircuit S) κ H body (bindVar env "col" c) t : m Store) =
        pure t' ∧ I (c + 1) t' by
    obtain ⟨s', heq, hs⟩ := ex_loop init step
    rw [hn] at hs
    exact ⟨s', heq, hs⟩
  subst body
  intro c hc t ht
  rw [hn] at hc
  have hk : bindVar env "col" c "K" = D.K := by simp [bindVar, hK]
  have hcN : (⟨0, [("col", "N")]⟩ : Index).eval κ (bindVar env "col" c) = c * D.N := by
    simp [Index.eval, Size.eval, bindVar, hN, Nat.mul_comm]
  refine ex_seq (ex_out (out_VecMat (mm := 1) (n := 1) (b0 := bx) (b1 := .mpk) (bo := bo)
    (o0 := 0) (o1 := o + c) (oo := c) hH0 x (fun _ => mp (o + c)) ht.1
    (by simp [pvOf, Size.eval, bindVar, hN, hK]) hk (by simp [Index.eval, Size.eval]) (by omega)
    (hi c) (by omega) hcN (by omega)
    (fun r hr => by have : r = 0 := by omega
                    simp [state, hxb, this, hx])
    (fun r hr => by have : r = 0 := by omega
                    simp [state, hmb, this, hm])) fun t1 hr1 hl1 => ?_)
  refine ex_out (out_RAdd (n := 1) (b0 := bo) (b1 := .mpk) (bo := bo)
    (o0 := c) (o1 := o + (n + c)) (oo := c) hH0
    (fun _ => x 0 * mp (o + c)) (fun _ => mp (o + (n + c))) hr1
    (by simp [pvOf, Size.eval, bindVar, hN, hK]) hk hcN (by omega) (hj c) (by omega)
    hcN (by omega)
    (fun r hr => by rw [Function.update_self, upd_mid hr]; simp)
    (fun r hr => by have : r = 0 := by omega
                    simp [state, hmb, this, hm])) fun t2 hr2 hl2 => ?_
  refine ex_nil ⟨?_, fun a ha => (hl2 a ha).trans ((hl1 a ha).trans (ht.2 a ha))⟩
  have hv : x 0 * mp (o + c) + mp (o + (n + c)) = g c := by
    simp [g, vecMatF, Finset.sum_range_succ, h1]
  simp only [state, Function.update_self, Function.update_idem] at hr2
  rw [upd_col _ _ _ _ _ hv] at hr2
  exact hr2

end UnitCols

end AdvancedCryptography.ExpLUT.Arch.EncRun

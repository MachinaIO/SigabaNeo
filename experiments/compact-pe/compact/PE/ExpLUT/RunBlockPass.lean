import PE.ExpLUT.RunBlockLayout

/-!
# Execution of the load and transform passes of the block schedule

Generic single and double instruction loops over `x1`, and their instances:
`wipe_run`, `load_run`, `feed_run`, `pull_run`, `horner_run` (one Horner step
`[feed, pull]`) and `pass_run` (a whole forward or inverse transform pass).
`front_run` composes the persistent zero, both loads and both forward passes.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Finset Schoolbook

namespace PassRun
variable {D : Dims} {κ : ℕ} {u : Units}

theorem idx_lt {a b c d : ℕ} (ha : a < b) (hc : c < d) : a * d + c < b * d := by
  have : (a + 1) * d ≤ b * d := Nat.mul_le_mul_right _ ha
  rw [Nat.succ_mul] at this
  omega

theorem idx_eq {P k j i t : ℕ} (hi : i < P) (ht : t < P) (h : k * P + i = j * P + t) :
    k = j ∧ i = t := by
  rcases lt_trichotomy k j with hkj | hkj | hkj
  · have := idx_lt hkj hi; omega
  · subst hkj; omega
  · have := idx_lt hkj ht; omega

/-- One instruction per iteration, distinct destinations, and no read of an earlier write. -/
theorem loop_one {e : Env} {x : String} {sz : Size} {n : ℕ} {a : Action} {I J Rr : Index}
    {s1 s2 d : ℕ → ℕ} {f : Mem D}
    (hx : x ≠ "K") (hK : e "K" = D.K) (hn : sz.eval κ e = n)
    (h1 : ∀ t < n, I.eval κ (bindVar e x t) = s1 t) (b1 : ∀ t < n, s1 t < limit D)
    (h2 : ∀ t < n, J.eval κ (bindVar e x t) = s2 t) (b2 : ∀ t < n, s2 t < limit D)
    (h3 : ∀ t < n, Rr.eval κ (bindVar e x t) = d t) (b3 : ∀ t < n, d t < limit D)
    (hinj : ∀ s < n, ∀ t < n, d s = d t → s = t)
    (hread : ∀ s < n, ∀ t < n, s < t → d s ≠ s1 t ∧ d s ≠ s2 t)
    (hmul : a = .mul → ∀ t < n, zabs (f (s1 t)) ≤ D.K) :
    ∃ g, Steps D κ u e [repeatNode x sz [instr u a I J Rr]] f g ∧
      (∀ t < n, g (d t) = calcAt D a (f (s1 t)) (f (s2 t))) ∧
      (∀ z, (∀ t < n, d t ≠ z) → g z = f z) := by
  have step : ∀ j < n, ∀ v : Mem D,
      ((∀ t < j, v (d t) = calcAt D a (f (s1 t)) (f (s2 t))) ∧
        (∀ z, (∀ t < j, d t ≠ z) → v z = f z)) →
      ∃ w, Steps D κ u (bindVar e x j) [instr u a I J Rr] v w ∧
        ((∀ t < j + 1, w (d t) = calcAt D a (f (s1 t)) (f (s2 t))) ∧
        (∀ z, (∀ t < j + 1, d t ≠ z) → w z = f z)) := by
    intro j hj v ⟨hv1, hv2⟩
    have r1 : v (s1 j) = f (s1 j) := hv2 _ fun t ht => (hread t (by omega) j hj ht).1
    have r2 : v (s2 j) = f (s2 j) := hv2 _ fun t ht => (hread t (by omega) j hj ht).2
    have hKj : bindVar e x j "K" = D.K := by simp [bindVar, Ne.symm hx, hK]
    refine ⟨_, Steps.cell hKj (h1 j hj) (b1 j hj) (h2 j hj) (b2 j hj) (h3 j hj) (b3 j hj)
      (fun ha => r1 ▸ hmul ha j hj), ?_, ?_⟩
    · intro t ht
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
      · rw [Function.update_of_ne (fun h => by have := hinj t (by omega) j hj h; omega)]
        exact hv1 t ht
      · rw [Function.update_self, r1, r2]
    · intro z hz
      rw [Function.update_of_ne (fun h => hz j (by omega) h.symm)]
      exact hv2 z fun t ht => hz t (by omega)
  obtain ⟨g, hs, hI⟩ := Steps.loop_inv (u := u) (i := x) (ns := [instr u a I J Rr])
    (I := fun j v => (∀ t < j, v (d t) = calcAt D a (f (s1 t)) (f (s2 t))) ∧
      (∀ z, (∀ t < j, d t ≠ z) → v z = f z)) hn
    ⟨fun t ht => absurd ht (Nat.not_lt_zero _), fun _ _ => rfl⟩ step
  exact ⟨g, hs, hI.1, hI.2⟩

/-- Two instructions per iteration whose reads avoid a region holding every write. -/
theorem loop_two {e : Env} {x : String} {sz : Size} {n : ℕ} {a a' : Action}
    {I1 J1 R1 I2 J2 R2 : Index} {s1 s2 s3 s4 d1 d2 : ℕ → ℕ} {f : Mem D} (W : ℕ → Prop)
    (hx : x ≠ "K") (hK : e "K" = D.K) (hn : sz.eval κ e = n)
    (e1 : ∀ t < n, I1.eval κ (bindVar e x t) = s1 t) (b1 : ∀ t < n, s1 t < limit D)
    (e2 : ∀ t < n, J1.eval κ (bindVar e x t) = s2 t) (b2 : ∀ t < n, s2 t < limit D)
    (e3 : ∀ t < n, R1.eval κ (bindVar e x t) = d1 t) (b3 : ∀ t < n, d1 t < limit D)
    (e4 : ∀ t < n, I2.eval κ (bindVar e x t) = s3 t) (b4 : ∀ t < n, s3 t < limit D)
    (e5 : ∀ t < n, J2.eval κ (bindVar e x t) = s4 t) (b5 : ∀ t < n, s4 t < limit D)
    (e6 : ∀ t < n, R2.eval κ (bindVar e x t) = d2 t) (b6 : ∀ t < n, d2 t < limit D)
    (hinj1 : ∀ s < n, ∀ t < n, d1 s = d1 t → s = t)
    (hinj2 : ∀ s < n, ∀ t < n, d2 s = d2 t → s = t)
    (hdis : ∀ s < n, ∀ t < n, d1 s ≠ d2 t)
    (w1 : ∀ t < n, W (d1 t)) (w2 : ∀ t < n, W (d2 t))
    (r1 : ∀ t < n, ¬ W (s1 t)) (r2 : ∀ t < n, ¬ W (s2 t))
    (r3 : ∀ t < n, ¬ W (s3 t)) (r4 : ∀ t < n, ¬ W (s4 t))
    (hmul : a = .mul → ∀ t < n, zabs (f (s1 t)) ≤ D.K)
    (hmul' : a' = .mul → ∀ t < n, zabs (f (s3 t)) ≤ D.K) :
    ∃ g, Steps D κ u e [repeatNode x sz [instr u a I1 J1 R1, instr u a' I2 J2 R2]] f g ∧
      (∀ t < n, g (d1 t) = calcAt D a (f (s1 t)) (f (s2 t))) ∧
      (∀ t < n, g (d2 t) = calcAt D a' (f (s3 t)) (f (s4 t))) ∧
      (∀ z, (∀ t < n, d1 t ≠ z ∧ d2 t ≠ z) → g z = f z) := by
  have ne : ∀ {y z : ℕ}, W y → ¬ W z → y ≠ z := fun hy hz h => hz (h ▸ hy)
  let Inv : ℕ → Mem D → Prop := fun j v =>
    (∀ t < j, v (d1 t) = calcAt D a (f (s1 t)) (f (s2 t))) ∧
    (∀ t < j, v (d2 t) = calcAt D a' (f (s3 t)) (f (s4 t))) ∧
    (∀ z, (∀ t < j, d1 t ≠ z ∧ d2 t ≠ z) → v z = f z)
  have step : ∀ j < n, ∀ v : Mem D, Inv j v → ∃ w,
      Steps D κ u (bindVar e x j) [instr u a I1 J1 R1, instr u a' I2 J2 R2] v w ∧
        Inv (j + 1) w := by
    intro j hj v ⟨hv1, hv2, hv3⟩
    have keep : ∀ z, ¬ W z → v z = f z := fun z hz =>
      hv3 z fun t ht => ⟨ne (w1 t (by omega)) hz, ne (w2 t (by omega)) hz⟩
    have hKj : bindVar e x j "K" = D.K := by simp [bindVar, Ne.symm hx, hK]
    have c1 := Steps.cell (u := u) (a := a) (f := v) hKj (e1 j hj) (b1 j hj) (e2 j hj) (b2 j hj)
      (e3 j hj) (b3 j hj) (fun ha => (keep _ (r1 j hj)) ▸ hmul ha j hj)
    have k3 : Function.update v (d1 j) (calcAt D a (v (s1 j)) (v (s2 j))) (s3 j) = f (s3 j) := by
      rw [Function.update_of_ne (Ne.symm (ne (w1 j hj) (r3 j hj)))]
      exact keep _ (r3 j hj)
    have k4 : Function.update v (d1 j) (calcAt D a (v (s1 j)) (v (s2 j))) (s4 j) = f (s4 j) := by
      rw [Function.update_of_ne (Ne.symm (ne (w1 j hj) (r4 j hj)))]
      exact keep _ (r4 j hj)
    have c2 := Steps.cell (u := u) (a := a') (f := Function.update v (d1 j) (calcAt D a (v (s1 j)) (v (s2 j)))) hKj (e4 j hj) (b4 j hj) (e5 j hj)
      (b5 j hj) (e6 j hj) (b6 j hj) (fun ha => k3 ▸ hmul' ha j hj)
    refine ⟨_, Steps.cons c1 c2, ?_, ?_, ?_⟩
    · intro t ht
      rw [Function.update_of_ne (hdis t (by omega) j hj)]
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
      · rw [Function.update_of_ne (fun h => by have := hinj1 t (by omega) j hj h; omega)]
        exact hv1 t ht
      · rw [Function.update_self, keep _ (r1 t hj), keep _ (r2 t hj)]
    · intro t ht
      rcases Nat.lt_succ_iff_lt_or_eq.1 ht with ht | rfl
      · rw [Function.update_of_ne (fun h => by have := hinj2 t (by omega) j hj h; omega),
          Function.update_of_ne (Ne.symm (hdis j hj t (by omega)))]
        exact hv2 t ht
      · rw [Function.update_self, k3, k4]
    · intro z hz
      rw [Function.update_of_ne (fun h => (hz j (by omega)).2 h.symm),
        Function.update_of_ne (fun h => (hz j (by omega)).1 h.symm)]
      exact hv3 z fun t ht => hz t (by omega)
  obtain ⟨g, hs, hI⟩ := Steps.loop_inv (u := u) (i := x)
    (ns := [instr u a I1 J1 R1, instr u a' I2 J2 R2]) (I := Inv) hn
    ⟨fun t ht => absurd ht (Nat.not_lt_zero _), fun t ht => absurd ht (Nat.not_lt_zero _),
      fun _ _ => rfl⟩ step
  exact ⟨g, hs, hI.1, hI.2.1, hI.2.2⟩

end PassRun

open PassRun

variable {D : Dims} {κ : ℕ} {u : Units} {e : Env} {p : Plan}

theorem Ready.facts (r : Ready p D e) :
    0 < D.N ∧ 64 * D.N ≤ limit D ∧ p.P ≤ 4 * D.N ∧ p.T * p.P = 8 * D.N ∧ p.m ≤ p.P ∧
      p.B ≤ p.T ∧ p.B * p.m = D.N ∧ 0 < p.m := by
  refine ⟨r.size ▸ Nat.mul_pos p.B_pos p.m_pos, r.reserve, r.width, r.area, ?_, ?_,
    r.size.symm, p.m_pos⟩
  · unfold Plan.P Plan.M; omega
  · unfold Plan.T; omega

/-- `wipe` writes zero to a contiguous range and nothing else. -/
theorem wipe_run {f : Mem D} {b len : ℕ} {sz : Size} (hK : e "K" = D.K) (hN : e "N" = D.N)
    (hlen : sz.eval κ e = len) (hb : b * D.N + len ≤ limit D) :
    ∃ g, Steps D κ u e [wipe u b sz] f g ∧ Has g (b * D.N) len 0 ∧
      Inside f g (b * D.N) len := by
  have hev : ∀ t < len, (ix b [("fi", 1)]).eval κ (bindVar e "fi" t) = b * D.N + t := by
    intro t _; simp [ix, Index.eval, Size.eval, bindVar, hN]
  obtain ⟨g, hs, h1, h2⟩ := loop_one (u := u) (f := f) (a := .sub) (x := "fi")
    (s1 := fun t => b * D.N + t) (s2 := fun t => b * D.N + t) (d := fun t => b * D.N + t)
    (by decide) hK hlen hev (fun t ht => by omega) hev (fun t ht => by omega) hev
    (fun t ht => by omega) (fun s _ t _ h => by omega) (fun s _ t _ h => by omega)
    (fun h => by cases h)
  refine ⟨g, hs, fun i hi => by simpa [calcAt] using h1 i hi, fun z hz => h2 z ?_⟩
  intro t ht h; omega

/-- `load` stages the blocks of a ring at slot zero. -/
theorem load_run {f : Mem D} {src : ℕ} {x : Mem D} (r : Ready p D e) (hz : f (60 * D.N) = 0)
    (hsrc : src = 56 ∨ src = 57) (hx : Has f (src * D.N) D.N x) :
    ∃ g, Steps D κ u e (load u src) f g ∧ GridHas p g 0 (chunk p x) ∧
      Inside f g 0 (8 * D.N) := by
  obtain ⟨hN0, hlim, hPN, hTP, hmP, hBT, hBm, hm0⟩ := r.facts
  obtain ⟨f1, s1, z1, i1⟩ := wipe_run (κ := κ) (u := u) (f := f) (b := 0) (sz := .mul 8 "N")
    (len := 8 * D.N) r.k r.n (by simp [Size.eval, r.n]) (by omega)
  simp only [zero_mul] at z1 i1
  have hS : 56 * D.N ≤ src * D.N ∧ src * D.N + D.N ≤ 58 * D.N := by
    rcases hsrc with rfl | rfl <;> omega
  let Inv : ℕ → Mem D → Prop := fun j v => Inside f1 v 0 (8 * D.N) ∧
    ∀ k < p.T, ∀ i < p.P, v (k * p.P + i) = if k < j ∧ i < p.m then x (k * p.m + i) else 0
  have init : Inv 0 f1 := by
    refine ⟨Inside.refl _ _ _, fun k hk i hi => ?_⟩
    have := z1 (k * p.P + i) (by have := idx_lt hk hi; omega)
    simpa using this
  have step : ∀ j < p.B, ∀ v : Mem D, Inv j v → ∃ w, Steps D κ u (bindVar e "fj" j)
      [repeatNode "fi" "fm" [instr u .add (ix src [("fj","fm"),("fi",1)]) (ix 60)
        (ix 0 [("fj","fp"),("fi",1)])]] v w ∧ Inv (j + 1) w := by
    intro j hj v ⟨hv1, hv2⟩
    have r1 := r.of_bind "fj" j (by simp)
    have hjm : ∀ t < p.m, j * p.m + t < D.N := fun t ht => hBm ▸ idx_lt hj ht
    have hjP : ∀ t < p.P, j * p.P + t < 8 * D.N := fun t ht => hTP ▸ idx_lt (by omega) ht
    have far : ∀ z, 8 * D.N ≤ z → v z = f z := fun z hz =>
      (hv1 z (Or.inr (by omega))).trans (i1 z (Or.inr (by omega)))
    obtain ⟨w, sw, hw1, hw2⟩ := loop_one (u := u) (f := v) (a := .add) (x := "fi") (n := p.m)
      (I := ix src [("fj","fm"),("fi",1)]) (J := ix 60) (Rr := ix 0 [("fj","fp"),("fi",1)])
      (sz := "fm") (s1 := fun t => src * D.N + (j * p.m + t)) (s2 := fun _ => 60 * D.N)
      (d := fun t => j * p.P + t) (by decide) r1.k (by simp [Size.eval, r1.m])
      (fun t _ => by simp [ix, Index.eval, Size.eval, bindVar, r.n, r.m]; ring)
      (fun t ht => by have := hjm t ht; omega)
      (fun t _ => by simp [ix, Index.eval, Size.eval, bindVar, r.n])
      (fun t _ => by omega)
      (fun t _ => by simp [ix, Index.eval, Size.eval, bindVar, r.period]; ring)
      (fun t ht => by have := hjP t (by omega); omega)
      (fun s _ t _ h => by omega)
      (fun s hs t ht _ => by have := hjP s (by omega); have := hjm t ht; omega)
      (fun h => by cases h)
    refine ⟨w, sw, ?_, ?_⟩
    · refine hv1.trans fun z hz => hw2 z fun t ht h => ?_
      have := hjP t (by omega); omega
    · intro k hk i hi
      by_cases hc : k = j ∧ i < p.m
      · obtain ⟨rfl, hc⟩ := hc
        rw [hw1 i hc, far _ (by have := hjm i hc; omega), far _ (by omega), hz,
          hx _ (hjm i hc)]
        simp [calcAt, hc]
      · rw [hw2 _ fun t ht h => hc (by
            obtain ⟨h1, h2⟩ := idx_eq (by omega) hi h; exact ⟨h1.symm, h2 ▸ ht⟩), hv2 k hk i hi]
        split_ifs <;> first | rfl | (exfalso; omega)
  obtain ⟨g, sg, hg1, hg2⟩ := Steps.loop_inv (u := u) (e := e) (i := "fj") (sz := "fb")
    (I := Inv) (by simp [Size.eval, r.b]) init step
  refine ⟨g, Steps.cons s1 sg, fun k hk i hi => ?_, i1.trans hg1⟩
  rw [zero_add, hg2 k hk i hi]
  rfl


/-- The two copies of the sum of the destination slot and one input slot in the scratch. -/
theorem feed_run {f : Mem D} {inv : Bool} {src dst k j : ℕ} (r : Ready p D e)
    (hfk : e "fk" = k) (hk : k < p.T) (hfj : e "fj" = j) (hj : j < p.T)
    (hs : src * D.N + 8 * D.N ≤ 36 * D.N) (hd : dst * D.N + 8 * D.N ≤ 36 * D.N) :
    ∃ g, Steps D κ u e [feed u inv src dst] f g ∧
      (∀ t < p.P, g (36 * D.N + (if inv then 0 else k * p.step) + t) =
          f (dst * D.N + k * p.P + t) + f (src * D.N + j * p.P + t) ∧
        g (36 * D.N + p.P + (if inv then 0 else k * p.step) + t) =
          f (dst * D.N + k * p.P + t) + f (src * D.N + j * p.P + t)) ∧
      Inside f g (36 * D.N) (12 * D.N) := by
  obtain ⟨hN0, hlim, hPN, hTP, hmP, hBT, hBm, hm0⟩ := r.facts
  have hks : k * p.step < p.P := p.shift_lt hk
  have hoP : (if inv then 0 else k * p.step) < p.P := by
    cases inv <;> simp [hks, p.P_pos]
  have hkP : ∀ t < p.P, k * p.P + t < 8 * D.N := fun t ht => hTP ▸ idx_lt hk ht
  have hjP : ∀ t < p.P, j * p.P + t < 8 * D.N := fun t ht => hTP ▸ idx_lt hj ht
  obtain ⟨g, hsg, h1, h2, h3⟩ := loop_two (u := u) (f := f) (a := .add) (a' := .add)
    (x := "fi") (sz := "fp") (n := p.P)
    (I1 := atSlot dst "fk") (J1 := atSlot src "fj")
    (R1 := ix 36 (if inv then [("fi",1)] else [("fk","fs"),("fi",1)]))
    (I2 := atSlot dst "fk") (J2 := atSlot src "fj")
    (R2 := extra 36 "fp" (if inv then [("fi",1)] else [("fk","fs"),("fi",1)]))
    (s1 := fun t => dst * D.N + k * p.P + t) (s2 := fun t => src * D.N + j * p.P + t)
    (d1 := fun t => 36 * D.N + (if inv then 0 else k * p.step) + t)
    (s3 := fun t => dst * D.N + k * p.P + t) (s4 := fun t => src * D.N + j * p.P + t)
    (d2 := fun t => 36 * D.N + p.P + (if inv then 0 else k * p.step) + t)
    (fun z => 36 * D.N ≤ z ∧ z < 48 * D.N) (by decide) r.k (by simp [Size.eval, r.period])
    (fun t _ => by simp [atSlot, ix, Index.eval, Size.eval, bindVar, r.n, r.period, hfk]; ring)
    (fun t ht => by have := hkP t ht; omega)
    (fun t _ => by simp [atSlot, ix, Index.eval, Size.eval, bindVar, r.n, r.period, hfj]; ring)
    (fun t ht => by have := hjP t ht; omega)
    (fun t _ => by
      cases inv <;> simp [ix, Index.eval, Size.eval, bindVar, r.n, r.shift, hfk]
      ring)
    (fun t ht => by omega)
    (fun t _ => by simp [atSlot, ix, Index.eval, Size.eval, bindVar, r.n, r.period, hfk]; ring)
    (fun t ht => by have := hkP t ht; omega)
    (fun t _ => by simp [atSlot, ix, Index.eval, Size.eval, bindVar, r.n, r.period, hfj]; ring)
    (fun t ht => by have := hjP t ht; omega)
    (fun t _ => by
      cases inv <;> simp [extra, Index.eval, Size.eval, bindVar, r.n, r.shift, r.period, hfk]
      ring)
    (fun t ht => by omega)
    (fun s _ t _ h => by omega) (fun s _ t _ h => by omega) (fun s hs t _ h => by omega)
    (fun t _ => ⟨by omega, by omega⟩) (fun t _ => ⟨by omega, by omega⟩)
    (fun t ht h => by have := hkP t ht; omega) (fun t ht h => by have := hjP t ht; omega)
    (fun t ht h => by have := hkP t ht; omega) (fun t ht h => by have := hjP t ht; omega)
    (fun h => by cases h) (fun h => by cases h)
  refine ⟨g, hsg, fun t ht => ⟨h1 t ht, h2 t ht⟩, fun z hz => h3 z fun t ht => ⟨?_, ?_⟩⟩
  · intro h; omega
  · intro h; omega

/-- `pull` copies one rotated window of the scratch into the destination slot. -/
theorem pull_run {f : Mem D} {inv : Bool} {dst k : ℕ} (r : Ready p D e)
    (hfk : e "fk" = k) (hk : k < p.T) (hd : dst * D.N + 8 * D.N ≤ 36 * D.N)
    (hz : f (60 * D.N) = 0) :
    ∃ g, Steps D κ u e [pull u inv dst] f g ∧
      Has g (dst * D.N + k * p.P) p.P
        (fun t => f (36 * D.N + (if inv then k * p.step else p.P) + t)) ∧
      Inside f g (dst * D.N + k * p.P) p.P := by
  obtain ⟨hN0, hlim, hPN, hTP, hmP, hBT, hBm, hm0⟩ := r.facts
  have hks : k * p.step < p.P := p.shift_lt hk
  have hoP : (if inv then k * p.step else p.P) ≤ p.P := by
    cases inv <;> simp [hks.le]
  have hkP : ∀ t < p.P, k * p.P + t < 8 * D.N := fun t ht => hTP ▸ idx_lt hk ht
  obtain ⟨g, hsg, h1, h2⟩ := loop_one (u := u) (f := f) (a := .add) (x := "fi") (sz := "fp")
    (n := p.P)
    (I := if inv then ix 36 [("fk","fs"),("fi",1)] else extra 36 "fp" [("fi",1)])
    (J := ix 60) (Rr := atSlot dst "fk")
    (s1 := fun t => 36 * D.N + (if inv then k * p.step else p.P) + t)
    (s2 := fun _ => 60 * D.N) (d := fun t => dst * D.N + k * p.P + t)
    (by decide) r.k (by simp [Size.eval, r.period])
    (fun t _ => by
      cases inv <;> simp [ix, extra, Index.eval, Size.eval, bindVar, r.n, r.shift, r.period,
        hfk]
      ring)
    (fun t ht => by omega)
    (fun t _ => by simp [ix, Index.eval, Size.eval, bindVar, r.n])
    (fun t _ => by omega)
    (fun t _ => by simp [atSlot, ix, Index.eval, Size.eval, bindVar, r.n, r.period, hfk]; ring)
    (fun t ht => by have := hkP t ht; omega)
    (fun s _ t _ h => by omega)
    (fun s hs t _ _ => by have := hkP s hs; omega)
    (fun h => by cases h)
  refine ⟨g, hsg, fun t ht => ?_, fun z hz => h2 z fun t ht h => by omega⟩
  rw [h1 t ht, hz]
  simp [calcAt]

theorem slot_facts {src dst N : ℕ} (hs : src ∈ ({0, 8, 16, 24} : Finset ℕ))
    (hd : dst ∈ ({0, 8, 16, 24} : Finset ℕ)) (hne : src ≠ dst) :
    src * N + 8 * N ≤ 32 * N ∧ dst * N + 8 * N ≤ 32 * N ∧
      (src * N + 8 * N ≤ dst * N ∨ dst * N + 8 * N ≤ src * N) := by
  simp only [Finset.mem_insert, Finset.mem_singleton] at hs hd
  rcases hs with rfl | rfl | rfl | rfl <;> rcases hd with rfl | rfl | rfl | rfl <;> omega

/-- One Horner step of a transform: the destination slot becomes the rotation of its sum
with the input slot. Only that slot and the scratch `[36N, 48N)` change. -/
theorem horner_run {f : Mem D} {inv : Bool} {src dst k j : ℕ} {a x : Mem D}
    (r : Ready p D e) (hfk : e "fk" = k) (hk : k < p.T) (hfj : e "fj" = j) (hj : j < p.T)
    (hs : src ∈ ({0, 8, 16, 24} : Finset ℕ)) (hd : dst ∈ ({0, 8, 16, 24} : Finset ℕ))
    (hne : src ≠ dst) (hz : f (60 * D.N) = 0)
    (ha : Has f (dst * D.N + k * p.P) p.P a) (hx : Has f (src * D.N + j * p.P) p.P x) :
    ∃ g, Steps D κ u e [feed u inv src dst, pull u inv dst] f g ∧
      Has g (dst * D.N + k * p.P) p.P (rotate p inv k fun i => a i + x i) ∧
      Region f g (dst * D.N + k * p.P) p.P (36 * D.N) (12 * D.N) := by
  obtain ⟨hS, hD, -⟩ := slot_facts (N := D.N) hs hd hne
  obtain ⟨hN0, hlim, hPN, hTP, hmP, hBT, hBm, hm0⟩ := r.facts
  have hks : k * p.step < p.P := p.shift_lt hk
  obtain ⟨f1, sf, hf, if1⟩ := feed_run (κ := κ) (u := u) (f := f) (inv := inv) (src := src) (dst := dst) r hfk hk hfj hj
    (by omega) (by omega)
  have hz1 : f1 (60 * D.N) = 0 := (if1 _ (Or.inr (by omega))).trans hz
  obtain ⟨f2, sp, hp, ip⟩ := pull_run (κ := κ) (u := u) (f := f1) (inv := inv) (dst := dst) r hfk hk
    (by omega) hz1
  refine ⟨f2, Steps.cons sf sp, fun t ht => ?_, fun z h1 h2 => (ip z h1).trans (if1 z h2)⟩
  rw [hp t ht]
  cases inv
  · simp only [rotate, right, Bool.false_eq_true, ↓reduceIte]
    split_ifs with h
    · have := (hf (t + p.P - k * p.step) (by omega)).1
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      rw [show 36 * D.N + p.P + t = 36 * D.N + k * p.step + (t + p.P - k * p.step) by omega,
        this, ha _ (by omega), hx _ (by omega)]
    · have := (hf (t - k * p.step) (by omega)).2
      simp only [Bool.false_eq_true, ↓reduceIte] at this
      rw [show 36 * D.N + p.P + t = 36 * D.N + p.P + k * p.step + (t - k * p.step) by omega,
        this, ha _ (by omega), hx _ (by omega)]
  · simp only [rotate, left, ↓reduceIte]
    split_ifs with h
    · have := (hf (t + k * p.step) h).1
      simp only [↓reduceIte] at this
      rw [show 36 * D.N + k * p.step + t = 36 * D.N + 0 + (t + k * p.step) by omega,
        this, ha _ h, hx _ h]
    · have := (hf (t + k * p.step - p.P) (by omega)).2
      simp only [↓reduceIte] at this
      rw [show 36 * D.N + k * p.step + t = 36 * D.N + p.P + 0 + (t + k * p.step - p.P) by omega,
        this, ha _ (by omega), hx _ (by omega)]

/-- A whole transform pass from the grid at `src*N` to the grid at `dst*N`. -/
theorem pass_run {f : Mem D} {inv : Bool} {src dst : ℕ} {x : ℕ → Mem D} (r : Ready p D e)
    (hz : f (60 * D.N) = 0) (hs : src ∈ ({0, 8, 16, 24} : Finset ℕ))
    (hd : dst ∈ ({0, 8, 16, 24} : Finset ℕ)) (hne : src ≠ dst)
    (hx : GridHas p f (src * D.N) x) :
    ∃ g, Steps D κ u e [pass u inv src dst] f g ∧ GridHas p g (dst * D.N) (trans p inv x) ∧
      Region f g (dst * D.N) (8 * D.N) (36 * D.N) (12 * D.N) := by
  obtain ⟨hS, hD, hSD⟩ := slot_facts (N := D.N) hs hd hne
  obtain ⟨hN0, hlim, hPN, hTP, hmP, hBT, hBm, hm0⟩ := r.facts
  let Inv : ℕ → Mem D → Prop := fun k v =>
    Region f v (dst * D.N) (8 * D.N) (36 * D.N) (12 * D.N) ∧
      ∀ k' < k, Has v (dst * D.N + k' * p.P) p.P (trans p inv x k')
  have step : ∀ k < p.T, ∀ v : Mem D, Inv k v → ∃ w, Steps D κ u (bindVar e "fk" k)
      [repeatNode "fi" "fp" [instr u .sub (atSlot dst "fk") (atSlot dst "fk") (atSlot dst "fk")],
       repeatNode "fj" "ft" [feed u inv src dst, pull u inv dst]] v w ∧ Inv (k + 1) w := by
    intro k hk v ⟨hR, hH⟩
    have r1 := r.of_bind "fk" k (by simp)
    have hfk1 : bindVar e "fk" k "fk" = k := by simp [bindVar]
    have hkP : ∀ t < p.P, k * p.P + t < 8 * D.N := fun t ht => hTP ▸ idx_lt hk ht
    have hkP' : k * p.P + p.P ≤ 8 * D.N := by
      have := hkP (p.P - 1) (by have := p.P_pos; omega); have := p.P_pos; omega
    obtain ⟨v1, sv1, hv1, hv1'⟩ := loop_one (u := u) (f := v) (a := .sub) (x := "fi")
      (sz := "fp") (n := p.P) (I := atSlot dst "fk") (J := atSlot dst "fk")
      (Rr := atSlot dst "fk")
      (s1 := fun t => dst * D.N + k * p.P + t) (s2 := fun t => dst * D.N + k * p.P + t)
      (d := fun t => dst * D.N + k * p.P + t) (by decide) r1.k
      (by simp [Size.eval, r1.period])
      (fun t _ => by simp [atSlot, ix, Index.eval, Size.eval, bindVar, r.n, r.period]; ring)
      (fun t ht => by have := hkP t ht; omega)
      (fun t _ => by simp [atSlot, ix, Index.eval, Size.eval, bindVar, r.n, r.period]; ring)
      (fun t ht => by have := hkP t ht; omega)
      (fun t _ => by simp [atSlot, ix, Index.eval, Size.eval, bindVar, r.n, r.period]; ring)
      (fun t ht => by have := hkP t ht; omega)
      (fun s _ t _ h => by omega) (fun s _ t _ h => by omega) (fun h => by cases h)
    let J : ℕ → Mem D → Prop := fun j w =>
      Has w (dst * D.N + k * p.P) p.P (horner p inv x k j) ∧
        Region v1 w (dst * D.N + k * p.P) p.P (36 * D.N) (12 * D.N)
    have init : J 0 v1 := by
      refine ⟨fun i hi => ?_, fun _ _ _ => rfl⟩
      rw [hv1 i hi]
      simp [calcAt, horner]
    have hj_step : ∀ j < p.T, ∀ w : Mem D, J j w → ∃ w', Steps D κ u
        (bindVar (bindVar e "fk" k) "fj" j) [feed u inv src dst, pull u inv dst] w w' ∧
        J (j + 1) w' := by
      intro j hj w ⟨hw1, hw2⟩
      have r2 := r1.of_bind "fj" j (by simp)
      have hjP : ∀ t < p.P, j * p.P + t < 8 * D.N := fun t ht => hTP ▸ idx_lt hj ht
      have back : ∀ z, (z < dst * D.N ∨ dst * D.N + 8 * D.N ≤ z) →
          (z < 36 * D.N ∨ 48 * D.N ≤ z) → w z = f z := by
        intro z h1 h2
        rw [hw2 z (by omega) (by omega), hv1' z fun t ht h => by have := hkP t ht; omega]
        exact hR z h1 (by omega)
      have hz' : w (60 * D.N) = 0 := (back _ (by omega) (by omega)).trans hz
      have hxw : Has w (src * D.N + j * p.P) p.P (x j) := by
        intro i hi
        rw [back _ (by have := hjP i hi; omega) (by have := hjP i hi; omega)]
        exact hx j hj i hi
      obtain ⟨w', sw, hw1', hw2'⟩ := horner_run (κ := κ) (u := u) (inv := inv) r2
        (by simp [bindVar]) hk (by simp [bindVar]) hj hs hd hne hz' hw1 hxw
      exact ⟨w', sw, hw1', fun z h1 h2 => (hw2' z h1 h2).trans (hw2 z h1 h2)⟩
    obtain ⟨w, sw, hw1, hw2⟩ := Steps.loop_inv (u := u) (e := bindVar e "fk" k) (i := "fj")
      (sz := "ft") (I := J) (by simp [Size.eval, r1.count]) init hj_step
    refine ⟨w, Steps.cons sv1 sw, fun z h1 h2 => ?_, fun k' hk' => ?_⟩
    · rw [hw2 z (by omega) h2,
        hv1' z fun t ht h => by have := hkP t ht; omega]
      exact hR z h1 h2
    · rcases Nat.lt_succ_iff_lt_or_eq.1 hk' with hk' | rfl
      · intro i hi
        have hlt := idx_lt hk' hi
        rw [hw2 _ (by omega) (by omega), hv1' _ fun t ht h => by omega]
        exact hH k' hk' i hi
      · exact hw1
  obtain ⟨g, sg, hg1, hg2⟩ := Steps.loop_inv (u := u) (e := e) (i := "fk") (sz := "ft")
    (I := Inv) (by simp [Size.eval, r.count])
    ⟨fun _ _ _ => rfl, fun k' hk' => absurd hk' (Nat.not_lt_zero _)⟩ step
  exact ⟨g, sg, fun k hk => hg2 k hk, hg1⟩

/-- The front of the block schedule: persistent zero, both loads and both forward passes. -/
def frontNodes (u : Units) : List Node :=
  [instr u .sub (ix 60) (ix 60) (ix 60)] ++
  load u 56 ++ [pass u false 0 8] ++ load u 57 ++ [pass u false 0 16]

theorem schedule_eq_front (u : Units) :
    schedule u = frontNodes u ++ [pointwise u, pass u true 24 8, wipe u 52 (.mul 3 "N"),
      scatter u, reduce3 u, normalize u] := by
  simp [schedule, frontNodes]

/-- Both inputs staged at `56N` and `57N` are transformed into the grids at `8N` and `16N`.
The zero at `60N` is established, and nothing else at or above `48N` changes. -/
theorem front_run {f : Mem D} {x y : Mem D} (r : Ready p D e)
    (hx : Has f (56 * D.N) D.N x) (hy : Has f (57 * D.N) D.N y) :
    ∃ g, Steps D κ u e (frontNodes u) f g ∧
      GridHas p g (8 * D.N) (trans p false (chunk p x)) ∧
      GridHas p g (16 * D.N) (trans p false (chunk p y)) ∧
      g (60 * D.N) = 0 ∧ ∀ z, 48 * D.N ≤ z → z ≠ 60 * D.N → g z = f z := by
  obtain ⟨hN0, hlim, hPN, hTP, hmP, hBT, hBm, hm0⟩ := r.facts
  have h60 : (ix 60).eval κ e = 60 * D.N := by simp [ix, Index.eval, Size.eval, r.n]
  have s0 := Steps.cell (u := u) (a := .sub) (f := f) r.k h60 (by omega) h60 (by omega) h60
    (by omega) (fun h => by cases h)
  set f0 := Function.update f (60 * D.N) (calcAt D .sub (f (60 * D.N)) (f (60 * D.N)))
    with hf0
  have z0 : f0 (60 * D.N) = 0 := by simp [hf0, calcAt]
  have k0 : ∀ z, z ≠ 60 * D.N → f0 z = f z := fun z hz => Function.update_of_ne hz _ _
  obtain ⟨f1, s1, g1, i1⟩ := load_run (κ := κ) (u := u) (f := f0) (src := 56) (x := x) r z0
    (Or.inl rfl) fun i hi => by rw [k0 _ (by omega)]; exact hx i hi
  have z1 : f1 (60 * D.N) = 0 := (i1 _ (Or.inr (by omega))).trans z0
  obtain ⟨f2, s2, g2, i2⟩ := pass_run (κ := κ) (u := u) (f := f1) (inv := false) (src := 0)
    (dst := 8) r z1 (by decide) (by decide) (by decide) (by simpa using g1)
  have k2 : ∀ z, 48 * D.N ≤ z → f2 z = f1 z := fun z hz => i2 z (by omega) (by omega)
  obtain ⟨f3, s3, g3, i3⟩ := load_run (κ := κ) (u := u) (f := f2) (src := 57) (x := y) r
    (by rw [k2 _ (by omega)]; exact z1) (Or.inr rfl) fun i hi => by
      rw [k2 _ (by omega), i1 _ (Or.inr (by omega)), k0 _ (by omega)]; exact hy i hi
  have z3 : f3 (60 * D.N) = 0 := by
    rw [i3 _ (Or.inr (by omega)), k2 _ (by omega)]; exact z1
  obtain ⟨f4, s4, g4, i4⟩ := pass_run (κ := κ) (u := u) (f := f3) (inv := false) (src := 0)
    (dst := 16) r z3 (by decide) (by decide) (by decide) (by simpa using g3)
  have hTP' : ∀ k < p.T, k * p.P + p.P ≤ 8 * D.N := fun k hk => by
    have := idx_lt hk (Nat.sub_lt p.P_pos Nat.one_pos); have := p.P_pos; omega
  refine ⟨f4, s0.append (s1.append (Steps.cons s2 (s3.append s4))), fun k hk i hi => ?_, g4,
    ?_, fun z hz hz' => ?_⟩
  · have := hTP' k hk
    rw [i4 _ (by omega) (by omega), i3 _ (Or.inr (by omega))]
    exact g2 k hk i hi
  · rw [i4 _ (by omega) (by omega), i3 _ (Or.inr (by omega)), k2 _ (by omega)]; exact z1
  · rw [i4 _ (by omega) (by omega), i3 _ (Or.inr (by omega)), k2 _ hz,
      i1 _ (Or.inr (by omega)), k0 _ hz']

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks

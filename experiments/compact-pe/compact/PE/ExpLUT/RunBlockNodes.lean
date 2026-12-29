import PE.ExpLUT.RunBlockLayout

/-!
# Execution of the grid, pointwise, scatter, reduce3 and normalize nodes

Each theorem lowers one node of `RunBlockLayout.schedule` to the `Steps`
relation of `RunBlockSteps`, with an exact postcondition on the output segment
and an exact frame condition on every other coefficient of x1.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Finset Schoolbook

section Frames
variable {R : Type*}

theorem Inside.update_in {f w : Vec R} {a n z : ℕ} (h : Inside f w a n)
    (hz : a ≤ z ∧ z < a + n) (c : R) : Inside f (Function.update w z c) a n :=
  fun i hi => by rw [Function.update_of_ne (by omega)]; exact h i hi

theorem Region.update_in {f w : Vec R} {b n c m z : ℕ} (h : Region f w b n c m)
    (hz : (b ≤ z ∧ z < b + n) ∨ (c ≤ z ∧ z < c + m)) (v : R) :
    Region f (Function.update w z v) b n c m :=
  fun i h1 h2 => by rw [Function.update_of_ne (by omega)]; exact h i h1 h2

end Frames

section Sums
variable {R : Type*} [CommRing R]

/-- Partial sums of the outer product: rows `a < i` and the first `j` terms of row `i`. -/
def gridAcc (p : Plan) (x y : Vec R) (i j t : ℕ) : R :=
  (∑ a ∈ range i, ∑ b ∈ range p.P, if a + b = t then x a * y b else 0) +
    ∑ b ∈ range j, if i + b = t then x i * y b else 0

theorem gridAcc_succ (p : Plan) (x y : Vec R) (i j t : ℕ) :
    gridAcc p x y i (j+1) t = gridAcc p x y i j t + if i + j = t then x i * y j else 0 := by
  simp only [gridAcc, sum_range_succ, add_assoc]

theorem gridAcc_row (p : Plan) (x y : Vec R) (i t : ℕ) :
    gridAcc p x y i p.P t = gridAcc p x y (i+1) 0 t := by
  simp [gridAcc, sum_range_succ]

theorem gridAcc_zero (p : Plan) (x y : Vec R) (t : ℕ) : gridAcc p x y 0 0 t = 0 := by
  simp [gridAcc]

theorem gridAcc_done (p : Plan) (x y : Vec R) (t : ℕ) :
    gridAcc p x y p.P 0 t = raw p x y t := by
  simp [gridAcc, raw]

/-- Partial sums of `spread`: blocks `s < k` and the first `i` terms of block `k`. -/
def spreadAcc (p : Plan) (v : ℕ → Vec R) (k i t : ℕ) : R :=
  (∑ s ∈ range k, ∑ t' ∈ range p.M, if s * p.m + t' = t then diff p (v s) t' else 0) +
    ∑ t' ∈ range i, if k * p.m + t' = t then diff p (v k) t' else 0

theorem spreadAcc_succ (p : Plan) (v : ℕ → Vec R) (k i t : ℕ) :
    spreadAcc p v k (i+1) t =
      spreadAcc p v k i t + if k * p.m + i = t then diff p (v k) i else 0 := by
  simp only [spreadAcc, sum_range_succ, add_assoc]

theorem spreadAcc_row (p : Plan) (v : ℕ → Vec R) (k t : ℕ) :
    spreadAcc p v k p.M t = spreadAcc p v (k+1) 0 t := by
  simp [spreadAcc, sum_range_succ]

theorem spreadAcc_zero (p : Plan) (v : ℕ → Vec R) (t : ℕ) : spreadAcc p v 0 0 t = 0 := by
  simp [spreadAcc]

theorem spreadAcc_done (p : Plan) (v : ℕ → Vec R) (t : ℕ) :
    spreadAcc p v p.T 0 t = spread p v t := by
  simp [spreadAcc, spread]

end Sums

variable {D : Dims} {κ : ℕ} {u : Units} {e : Env} {p : Plan}

theorem Ready.slot_le (r : Ready p D e) {k : ℕ} (hk : k < p.T) :
    k * p.P + p.P ≤ 8 * D.N := by
  have h1 : (k+1) * p.P ≤ p.T * p.P := Nat.mul_le_mul_right _ hk
  rw [r.area, add_mul, one_mul] at h1
  exact h1

/-- `wipe` writes zeros to a contiguous segment and nothing else. -/
theorem steps_wipe_zero (b : ℕ) (sz : Size) (hk : e "K" = D.K) (hn : e "N" = D.N)
    (hlim : b * D.N + sz.eval κ e ≤ limit D) (f : Mem D) :
    ∃ g, Steps D κ u e [wipe u b sz] f g ∧ Has g (b * D.N) (sz.eval κ e) 0 ∧
      Inside f g (b * D.N) (sz.eval κ e) := by
  obtain ⟨g, hs, hI⟩ := Steps.loop_inv (D := D) (κ := κ) (u := u) (e := e) (i := "fi")
    (sz := sz) (n := sz.eval κ e)
    (ns := [instr u .sub (ix b [("fi",1)]) (ix b [("fi",1)]) (ix b [("fi",1)])])
    (I := fun j w => Has w (b * D.N) j 0 ∧ Inside f w (b * D.N) (sz.eval κ e))
    (f := f) rfl ⟨fun i hi => absurd hi (Nat.not_lt_zero _), Inside.refl _ _ _⟩
    (fun j hj w ⟨hw, hw'⟩ => by
      have hb : (ix b [("fi",1)]).eval κ (bindVar e "fi" j) = b * D.N + j := by
        simp [Index.eval, ix, Size.eval, bindVar, hn]
      refine ⟨_, Steps.cell (by simp [bindVar, hk]) hb (by omega) hb (by omega) hb (by omega)
        (by simp), ?_, ?_⟩
      · intro i hi
        simp only [calcAt, sub_self]
        by_cases h : i = j
        · subst h; simp
        · rw [Function.update_of_ne (by omega)]; exact hw i (by omega)
      · exact hw'.update_in ⟨by omega, by omega⟩ _)
  exact ⟨g, hs, hI.1, hI.2⟩

/-- One `grid` node: the length `2P` outer-product accumulation of block `k`. -/
theorem steps_grid (r : Ready p D e) {k : ℕ} (hk : e "fk" = k) (hkT : k < p.T)
    {x y : Vec (ZMod D.q)} {f : Mem D}
    (hx : Has f (8 * D.N + k * p.P) p.P x) (hy : Has f (16 * D.N + k * p.P) p.P y)
    (hz : Has f (36 * D.N) (2 * p.P) 0) (hs : ∀ i < p.P, zabs (x i) ≤ D.K) :
    ∃ g, Steps D κ u e [grid u] f g ∧ Has g (36 * D.N) (2 * p.P) (raw p x y) ∧
      Region f g (32 * D.N) 1 (36 * D.N) (2 * p.P) := by
  have hN := D.N_pos
  have hlim := r.reserve
  have hwid := r.width
  have hkP := r.slot_le hkT
  obtain ⟨g, hs', hI⟩ := Steps.loop_inv (D := D) (κ := κ) (u := u) (e := e) (i := "fi")
    (sz := "fp") (n := p.P)
    (ns := [repeatNode "fj" "fp"
      [instr u .mul (atSlot 8 "fk") (ix 16 [("fk","fp"),("fj",1)]) (ix 32),
       instr u .add (ix 36 [("fi",1),("fj",1)]) (ix 32) (ix 36 [("fi",1),("fj",1)])]])
    (I := fun i w => (∀ t < 2 * p.P, w (36 * D.N + t) = gridAcc p x y i 0 t) ∧
      Region f w (32 * D.N) 1 (36 * D.N) (2 * p.P))
    (f := f) r.period ⟨fun t ht => by rw [hz t ht, gridAcc_zero]; rfl, fun _ _ _ => rfl⟩
    (fun i hi w ⟨hw1, hw2⟩ => by
      obtain ⟨g, hs, hJ⟩ := Steps.loop_inv (D := D) (κ := κ) (u := u)
        (e := bindVar e "fi" i) (i := "fj") (sz := "fp") (n := p.P)
        (ns := [instr u .mul (atSlot 8 "fk") (ix 16 [("fk","fp"),("fj",1)]) (ix 32),
          instr u .add (ix 36 [("fi",1),("fj",1)]) (ix 32) (ix 36 [("fi",1),("fj",1)])])
        (I := fun j w => (∀ t < 2 * p.P, w (36 * D.N + t) = gridAcc p x y i j t) ∧
          Region f w (32 * D.N) 1 (36 * D.N) (2 * p.P))
        (f := w) (by simp [Size.eval, bindVar, r.period]) ⟨hw1, hw2⟩
        (fun j hj v ⟨hv1, hv2⟩ => by
          have e1 : (atSlot 8 "fk").eval κ (bindVar (bindVar e "fi" i) "fj" j) =
              8 * D.N + k * p.P + i := by
            simp [Index.eval, atSlot, ix, Size.eval, bindVar, r.n, r.period, hk] <;> ring
          have e2 : (ix 16 [("fk","fp"),("fj",1)]).eval κ (bindVar (bindVar e "fi" i) "fj" j) =
              16 * D.N + k * p.P + j := by
            simp [Index.eval, ix, Size.eval, bindVar, r.n, r.period, hk] <;> ring
          have e3 : (ix 32).eval κ (bindVar (bindVar e "fi" i) "fj" j) = 32 * D.N := by
            simp [Index.eval, ix, Size.eval, bindVar, r.n]
          have e4 : (ix 36 [("fi",1),("fj",1)]).eval κ (bindVar (bindVar e "fi" i) "fj" j) =
              36 * D.N + i + j := by
            simp [Index.eval, ix, Size.eval, bindVar, r.n] <;> ring
          have vx : v (8 * D.N + k * p.P + i) = x i :=
            (hv2 _ (by omega) (by omega)).trans (hx i hi)
          have vy : v (16 * D.N + k * p.P + j) = y j :=
            (hv2 _ (by omega) (by omega)).trans (hy j hj)
          have h32 : 36 * D.N + i + j ≠ 32 * D.N := by omega
          refine ⟨_, Steps.cons
            (Steps.cell (by simp [bindVar, r.k]) e1 (by omega) e2 (by omega) e3 (by omega)
              (fun _ => by rw [vx]; exact hs i hi))
            (Steps.cell (by simp [bindVar, r.k]) e4 (by omega) e3 (by omega) e4 (by omega)
              (by simp)), ?_, ?_⟩
          · intro t ht
            rw [gridAcc_succ]
            by_cases htij : i + j = t
            · subst htij
              have hpos : 36 * D.N + (i + j) = 36 * D.N + i + j := by omega
              rw [if_pos rfl, hpos, Function.update_self, Function.update_of_ne h32,
                Function.update_self]
              simp only [calcAt]
              rw [vx, vy, ← hpos, hv1 _ ht]
            · rw [if_neg htij, add_zero, Function.update_of_ne (by omega),
                Function.update_of_ne (by omega), hv1 t ht]
          · exact (hv2.update_in (Or.inl ⟨le_rfl, by omega⟩) _).update_in
              (Or.inr ⟨by omega, by omega⟩) _)
      exact ⟨g, hs, fun t ht => (hJ.1 t ht).trans (gridAcc_row ..), hJ.2⟩)
  exact ⟨g, hs', fun t ht => (hI.1 t ht).trans (gridAcc_done ..), hI.2⟩

/-- The whole `pointwise` node: cyclic convolution of each pair of slots. -/
theorem steps_pointwise (r : Ready p D e) {x y : ℕ → Mem D} {f : Mem D}
    (hx : GridHas p f (8 * D.N) x) (hy : GridHas p f (16 * D.N) y)
    (hs : ∀ k < p.T, ∀ i < p.P, zabs (x k i) ≤ D.K) :
    ∃ g, Steps D κ u e [pointwise u] f g ∧
      GridHas p g (24 * D.N) (fun k => cyclic p (x k) (y k)) ∧
      Inside f g (24 * D.N) (24 * D.N) := by
  have hN := D.N_pos
  have hlim := r.reserve
  have hwid := r.width
  obtain ⟨g, hst, hI⟩ := Steps.loop_inv (D := D) (κ := κ) (u := u) (e := e) (i := "fk")
    (sz := "ft") (n := p.T)
    (ns := [wipe u 36 (.mul 2 "fp"), grid u, repeatNode "fi" "fp"
      [instr u .add (ix 36 [("fi",1)]) (extra 36 "fp" [("fi",1)]) (atSlot 24 "fk")]])
    (I := fun k w => (∀ k' < k, Has w (24 * D.N + k' * p.P) p.P (cyclic p (x k') (y k'))) ∧
      Inside f w (24 * D.N) (24 * D.N))
    (f := f) r.count ⟨fun _ h => absurd h (Nat.not_lt_zero _), Inside.refl _ _ _⟩
    (fun k hk w ⟨hw1, hw2⟩ => by
      have r' := r.of_bind "fk" k (by simp)
      have hkP := r.slot_le hk
      have hsz : Size.eval κ (bindVar e "fk" k) (.mul 2 "fp") = 2 * p.P := by
        simp [Size.eval, bindVar, r.period]
      obtain ⟨w1, s1, z1, i1⟩ := steps_wipe_zero (κ := κ) (u := u) (e := bindVar e "fk" k)
        36 (.mul 2 "fp") r'.k r'.n (by rw [hsz]; omega) w
      rw [hsz] at z1 i1
      have hx' : Has w1 (8 * D.N + k * p.P) p.P (x k) :=
        ((hx k hk).keep hw2 (by omega)).keep i1 (by omega)
      have hy' : Has w1 (16 * D.N + k * p.P) p.P (y k) :=
        ((hy k hk).keep hw2 (by omega)).keep i1 (by omega)
      obtain ⟨w2, s2, g2, i2⟩ := steps_grid (κ := κ) (u := u) r' (k := k)
        (by simp [bindVar]) hk hx' hy' z1 (hs k hk)
      obtain ⟨w3, s3, hC⟩ := Steps.loop_inv (D := D) (κ := κ) (u := u)
        (e := bindVar e "fk" k) (i := "fi") (sz := "fp") (n := p.P)
        (ns := [instr u .add (ix 36 [("fi",1)]) (extra 36 "fp" [("fi",1)]) (atSlot 24 "fk")])
        (I := fun i v => (∀ i' < i, v (24 * D.N + k * p.P + i') = cyclic p (x k) (y k) i') ∧
          Inside w2 v (24 * D.N + k * p.P) p.P)
        (f := w2) (by simp [Size.eval, bindVar, r.period])
        ⟨fun _ h => absurd h (Nat.not_lt_zero _), Inside.refl _ _ _⟩
        (fun i hi v ⟨hv1, hv2⟩ => by
          have e1 : (ix 36 [("fi",1)]).eval κ (bindVar (bindVar e "fk" k) "fi" i) =
              36 * D.N + i := by
            simp [Index.eval, ix, Size.eval, bindVar, r.n]
          have e2 : (extra 36 "fp" [("fi",1)]).eval κ (bindVar (bindVar e "fk" k) "fi" i) =
              36 * D.N + p.P + i := by
            simp [Index.eval, extra, Size.eval, bindVar, r.n, r.period] <;> ring
          have e3 : (atSlot 24 "fk").eval κ (bindVar (bindVar e "fk" k) "fi" i) =
              24 * D.N + k * p.P + i := by
            simp [Index.eval, atSlot, ix, Size.eval, bindVar, r.n, r.period] <;> ring
          have va : v (36 * D.N + i) = raw p (x k) (y k) i :=
            (hv2 _ (by omega)).trans (g2 i (by omega))
          have vb : v (36 * D.N + p.P + i) = raw p (x k) (y k) (p.P + i) := by
            rw [hv2 _ (by omega), add_assoc]; exact g2 _ (by omega)
          refine ⟨_, Steps.cell (by simp [bindVar, r.k]) e1 (by omega) e2 (by omega) e3
            (by omega) (by simp), ?_, hv2.update_in ⟨by omega, by omega⟩ _⟩
          intro i' hi'
          by_cases h : i' = i
          · subst h
            rw [Function.update_self]
            simp only [calcAt]
            rw [va, vb]; rfl
          · rw [Function.update_of_ne (by omega)]; exact hv1 i' (by omega))
      refine ⟨w3, Steps.cons s1 (Steps.cons s2 s3), ?_, ?_⟩
      · intro k' hk' i' hi'
        by_cases hkk : k' = k
        · subst hkk; exact hC.1 i' hi'
        · have hk'k : k' < k := by omega
          have hk'P : k' * p.P + p.P ≤ k * p.P := by
            have h1 := Nat.mul_le_mul_right p.P (show k' + 1 ≤ k by omega)
            rw [add_mul, one_mul] at h1; exact h1
          rw [hC.2 _ (by omega), i2 _ (by omega) (by omega), i1 _ (by omega)]
          exact hw1 k' hk'k i' hi'
      · intro q hq
        rw [hC.2 q (by omega), i2 q (by omega) (by omega), i1 q (by omega)]
        exact hw2 q hq)
  exact ⟨g, hst, fun k hk => hI.1 k hk, hI.2⟩

/-- The `scatter` node accumulates the folded blocks at offsets `s*m`. -/
theorem steps_scatter (r : Ready p D e) {v : ℕ → Mem D} {f : Mem D}
    (hv : GridHas p f (8 * D.N) v) (hz : Has f (52 * D.N) (3 * D.N) 0) :
    ∃ g, Steps D κ u e [scatter u] f g ∧ Has g (52 * D.N) (3 * D.N) (spread p v) ∧
      Region f g (32 * D.N) 1 (52 * D.N) (3 * D.N) := by
  have hN := D.N_pos
  have hlim := r.reserve
  have hwid := r.width
  have hPM : p.P = 2 * p.M := rfl
  have hMm : p.M = 2 * p.m := rfl
  have hTm : p.T * p.m = 2 * D.N := by rw [r.size, Plan.T]; ring
  have hmN : p.m ≤ D.N := by rw [r.size]; exact Nat.le_mul_of_pos_left _ p.B_pos
  obtain ⟨g, hst, hI⟩ := Steps.loop_inv (D := D) (κ := κ) (u := u) (e := e) (i := "fk")
    (sz := "ft") (n := p.T)
    (ns := [repeatNode "fi" "fa"
      [instr u .sub (atSlot 8 "fk") (extra 8 "fa" [("fk","fp"),("fi",1)]) (ix 32),
       instr u .add (ix 52 [("fk","fm"),("fi",1)]) (ix 32) (ix 52 [("fk","fm"),("fi",1)])]])
    (I := fun k w => (∀ t < 3 * D.N, w (52 * D.N + t) = spreadAcc p v k 0 t) ∧
      Region f w (32 * D.N) 1 (52 * D.N) (3 * D.N))
    (f := f) r.count ⟨fun t ht => by rw [hz t ht, spreadAcc_zero]; rfl, fun _ _ _ => rfl⟩
    (fun k hk w ⟨hw1, hw2⟩ => by
      have hkP := r.slot_le hk
      have hkm : k * p.m + p.m ≤ 2 * D.N := by
        have h1 := Nat.mul_le_mul_right p.m (show k + 1 ≤ p.T by omega)
        rw [add_mul, one_mul, hTm] at h1; exact h1
      obtain ⟨g, hs, hJ⟩ := Steps.loop_inv (D := D) (κ := κ) (u := u)
        (e := bindVar e "fk" k) (i := "fi") (sz := "fa") (n := p.M)
        (ns := [instr u .sub (atSlot 8 "fk") (extra 8 "fa" [("fk","fp"),("fi",1)]) (ix 32),
          instr u .add (ix 52 [("fk","fm"),("fi",1)]) (ix 32) (ix 52 [("fk","fm"),("fi",1)])])
        (I := fun i w => (∀ t < 3 * D.N, w (52 * D.N + t) = spreadAcc p v k i t) ∧
          Region f w (32 * D.N) 1 (52 * D.N) (3 * D.N))
        (f := w) (by simp [Size.eval, bindVar, r.aux]) ⟨hw1, hw2⟩
        (fun i hi w ⟨hv1, hv2⟩ => by
          have e1 : (atSlot 8 "fk").eval κ (bindVar (bindVar e "fk" k) "fi" i) =
              8 * D.N + k * p.P + i := by
            simp [Index.eval, atSlot, ix, Size.eval, bindVar, r.n, r.period] <;> ring
          have e2 : (extra 8 "fa" [("fk","fp"),("fi",1)]).eval κ
              (bindVar (bindVar e "fk" k) "fi" i) = 8 * D.N + p.M + k * p.P + i := by
            simp [Index.eval, extra, Size.eval, bindVar, r.n, r.period, r.aux] <;> ring
          have e3 : (ix 32).eval κ (bindVar (bindVar e "fk" k) "fi" i) = 32 * D.N := by
            simp [Index.eval, ix, Size.eval, bindVar, r.n]
          have e4 : (ix 52 [("fk","fm"),("fi",1)]).eval κ (bindVar (bindVar e "fk" k) "fi" i) =
              52 * D.N + k * p.m + i := by
            simp [Index.eval, ix, Size.eval, bindVar, r.n, r.m] <;> ring
          have va : w (8 * D.N + k * p.P + i) = v k i :=
            (hv2 _ (by omega) (by omega)).trans (hv k hk i (by omega))
          have vb : w (8 * D.N + p.M + k * p.P + i) = v k (p.M + i) := by
            rw [hv2 _ (by omega) (by omega),
              show 8 * D.N + p.M + k * p.P + i = 8 * D.N + k * p.P + (p.M + i) by omega]
            exact hv k hk _ (by omega)
          have h32 : 52 * D.N + k * p.m + i ≠ 32 * D.N := by omega
          refine ⟨_, Steps.cons
            (Steps.cell (by simp [bindVar, r.k]) e1 (by omega) e2 (by omega) e3 (by omega)
              (by simp))
            (Steps.cell (by simp [bindVar, r.k]) e4 (by omega) e3 (by omega) e4 (by omega)
              (by simp)), ?_, ?_⟩
          · intro t ht
            rw [spreadAcc_succ]
            by_cases hti : k * p.m + i = t
            · subst hti
              have hpos : 52 * D.N + (k * p.m + i) = 52 * D.N + k * p.m + i := by omega
              rw [if_pos rfl, hpos, Function.update_self, Function.update_of_ne h32,
                Function.update_self]
              simp only [calcAt]
              rw [va, vb, ← hpos, hv1 _ ht]; rfl
            · rw [if_neg hti, add_zero, Function.update_of_ne (by omega),
                Function.update_of_ne (by omega), hv1 t ht]
          · exact (hv2.update_in (Or.inl ⟨le_rfl, by omega⟩) _).update_in
              (Or.inr ⟨by omega, by omega⟩) _)
      exact ⟨g, hs, fun t ht => (hJ.1 t ht).trans (spreadAcc_row ..), hJ.2⟩)
  exact ⟨g, hst, fun t ht => (hI.1 t ht).trans (spreadAcc_done ..), hI.2⟩

/-- The `reduce3` node folds a length `3N` vector with signs `+,-,+`. -/
theorem steps_reduce3 (r : Ready p D e) {v : Mem D} {f : Mem D}
    (hv : Has f (52 * D.N) (3 * D.N) v) :
    ∃ g, Steps D κ u e [reduce3 u] f g ∧ Has g (52 * D.N) D.N (fold3 D.N v) ∧
      Region f g (32 * D.N) 1 (52 * D.N) D.N := by
  have hN := D.N_pos
  have hlim := r.reserve
  obtain ⟨g, hst, hI⟩ := Steps.loop_inv (D := D) (κ := κ) (u := u) (e := e) (i := "fi")
    (sz := "N") (n := D.N)
    (ns := [instr u .sub (ix 52 [("fi",1)]) (ix 53 [("fi",1)]) (ix 32),
      instr u .add (ix 32) (ix 54 [("fi",1)]) (ix 52 [("fi",1)])])
    (I := fun i w => (∀ t < 3 * D.N, w (52 * D.N + t) = if t < i then fold3 D.N v t else v t) ∧
      Region f w (32 * D.N) 1 (52 * D.N) D.N)
    (f := f) r.n ⟨fun t ht => by rw [hv t ht]; simp, fun _ _ _ => rfl⟩
    (fun i hi w ⟨hw1, hw2⟩ => by
      have e1 : (ix 52 [("fi",1)]).eval κ (bindVar e "fi" i) = 52 * D.N + i := by
        simp [Index.eval, ix, Size.eval, bindVar, r.n]
      have e2 : (ix 53 [("fi",1)]).eval κ (bindVar e "fi" i) = 53 * D.N + i := by
        simp [Index.eval, ix, Size.eval, bindVar, r.n]
      have e3 : (ix 32).eval κ (bindVar e "fi" i) = 32 * D.N := by
        simp [Index.eval, ix, Size.eval, bindVar, r.n]
      have e4 : (ix 54 [("fi",1)]).eval κ (bindVar e "fi" i) = 54 * D.N + i := by
        simp [Index.eval, ix, Size.eval, bindVar, r.n]
      have va : w (52 * D.N + i) = v i := by
        rw [hw1 i (by omega), if_neg (lt_irrefl i)]
      have vb : w (53 * D.N + i) = v (D.N + i) := by
        rw [show 53 * D.N + i = 52 * D.N + (D.N + i) by omega, hw1 _ (by omega),
          if_neg (by omega)]
      have vc : w (54 * D.N + i) = v (2 * D.N + i) := by
        rw [show 54 * D.N + i = 52 * D.N + (2 * D.N + i) by omega, hw1 _ (by omega),
          if_neg (by omega)]
      refine ⟨_, Steps.cons
        (Steps.cell (by simp [bindVar, r.k]) e1 (by omega) e2 (by omega) e3 (by omega)
          (by simp))
        (Steps.cell (by simp [bindVar, r.k]) e3 (by omega) e4 (by omega) e1 (by omega)
          (by simp)), ?_, ?_⟩
      · intro t ht
        by_cases hti : t = i
        · subst hti
          rw [if_pos (Nat.lt_succ_self t), Function.update_self]
          simp only [calcAt]
          rw [Function.update_self, Function.update_of_ne (by omega), va, vb, vc]; rfl
        · rw [Function.update_of_ne (by omega), Function.update_of_ne (by omega), hw1 t ht]
          by_cases hlt : t < i
          · rw [if_pos hlt, if_pos (by omega)]
          · rw [if_neg hlt, if_neg (by omega)]
      · exact (hw2.update_in (Or.inl ⟨le_rfl, by omega⟩) _).update_in
          (Or.inr ⟨by omega, by omega⟩) _)
  refine ⟨g, hst, fun t ht => ?_, hI.2⟩
  rw [hI.1 t (by omega), if_pos ht]

/-- The `normalize` node multiplies `N` coefficients by `(2^(K-1))^(l+1)`. -/
theorem steps_normalize (r : Ready p D e) {v : Mem D} {f : Mem D}
    (hv : Has f (52 * D.N) D.N v) :
    ∃ g, Steps D κ u e [normalize u] f g ∧
      Has g (52 * D.N) D.N (fun i => ((2 : ZMod D.q) ^ (D.K - 1)) ^ (p.l + 1) * v i) ∧
      Inside f g (52 * D.N) D.N := by
  have hN := D.N_pos
  have hlim := r.reserve
  obtain ⟨g, hst, hI⟩ := Steps.loop_inv (D := D) (κ := κ) (u := u) (e := e) (i := "fj")
    (sz := "flg") (n := p.l + 1)
    (ns := [repeatNode "fi" "N" [instr u .half (ix 52 [("fi",1)]) (ix 52 [("fi",1)])
      (ix 52 [("fi",1)])]])
    (I := fun j w => Has w (52 * D.N) D.N (fun i => ((2 : ZMod D.q) ^ (D.K - 1)) ^ j * v i) ∧
      Inside f w (52 * D.N) D.N)
    (f := f) r.power ⟨fun t ht => by rw [hv t ht]; simp, Inside.refl _ _ _⟩
    (fun j hj w ⟨hw1, hw2⟩ => by
      obtain ⟨g, hs, hJ⟩ := Steps.loop_inv (D := D) (κ := κ) (u := u)
        (e := bindVar e "fj" j) (i := "fi") (sz := "N") (n := D.N)
        (ns := [instr u .half (ix 52 [("fi",1)]) (ix 52 [("fi",1)]) (ix 52 [("fi",1)])])
        (I := fun i w' => (∀ t < D.N, w' (52 * D.N + t) = if t < i then
            ((2 : ZMod D.q) ^ (D.K - 1)) ^ (j+1) * v t else
            ((2 : ZMod D.q) ^ (D.K - 1)) ^ j * v t) ∧ Inside f w' (52 * D.N) D.N)
        (f := w) (by simp [Size.eval, bindVar, r.n])
        ⟨fun t ht => by rw [hw1 t ht, if_neg (Nat.not_lt_zero _)], hw2⟩
        (fun i hi w' ⟨hv1, hv2⟩ => by
          have e1 : (ix 52 [("fi",1)]).eval κ (bindVar (bindVar e "fj" j) "fi" i) =
              52 * D.N + i := by
            simp [Index.eval, ix, Size.eval, bindVar, r.n]
          refine ⟨_, Steps.cell (by simp [bindVar, r.k]) e1 (by omega) e1 (by omega) e1
            (by omega) (by simp), ?_, hv2.update_in ⟨by omega, by omega⟩ _⟩
          intro t ht
          by_cases hti : t = i
          · subst hti
            rw [Function.update_self, if_pos (Nat.lt_succ_self t)]
            simp only [calcAt]
            rw [hv1 t ht, if_neg (lt_irrefl t), pow_succ', mul_assoc]
          · rw [Function.update_of_ne (by omega), hv1 t ht]
            by_cases hlt : t < i
            · rw [if_pos hlt, if_pos (by omega)]
            · rw [if_neg hlt, if_neg (by omega)])
      exact ⟨g, hs, fun t ht => by rw [hJ.1 t ht, if_pos ht], hJ.2⟩)
  exact ⟨g, hst, hI.1, hI.2⟩

/-- `reduce3` followed by `normalize`. -/
theorem steps_finish (r : Ready p D e) {v : Mem D} {f : Mem D}
    (hv : Has f (52 * D.N) (3 * D.N) v) :
    ∃ g, Steps D κ u e [reduce3 u, normalize u] f g ∧
      Has g (52 * D.N) D.N
        (fun i => ((2 : ZMod D.q) ^ (D.K - 1)) ^ (p.l + 1) * fold3 D.N v i) ∧
      Region f g (32 * D.N) 1 (52 * D.N) D.N := by
  obtain ⟨g1, s1, h1, i1⟩ := steps_reduce3 (κ := κ) (u := u) r hv
  obtain ⟨g2, s2, h2, i2⟩ := steps_normalize (κ := κ) (u := u) r h1
  exact ⟨g2, Steps.cons s1 s2, h2, fun q hq1 hq2 => (i2 q hq2).trans (i1 q hq1 hq2)⟩

/-- The tail of `schedule`: wipe the output, scatter, `reduce3`, then `normalize`. -/
theorem steps_tail (r : Ready p D e) {v : ℕ → Mem D} {f : Mem D}
    (hv : GridHas p f (8 * D.N) v) :
    ∃ g, Steps D κ u e [wipe u 52 (.mul 3 "N"), scatter u, reduce3 u, normalize u] f g ∧
      Has g (52 * D.N) D.N
        (fun i => ((2 : ZMod D.q) ^ (D.K - 1)) ^ (p.l + 1) * fold3 D.N (spread p v) i) ∧
      Region f g (32 * D.N) 1 (52 * D.N) (3 * D.N) := by
  have hN := D.N_pos
  have hlim := r.reserve
  have hsz : Size.eval κ e (.mul 3 "N") = 3 * D.N := by simp [Size.eval, r.n]
  obtain ⟨g0, s0, z0, i0⟩ := steps_wipe_zero (κ := κ) (u := u) (e := e) 52 (.mul 3 "N")
    r.k r.n (by rw [hsz]; omega) f
  rw [hsz] at z0 i0
  have hv' : GridHas p g0 (8 * D.N) v := fun k hk =>
    (hv k hk).keep i0 (by have := r.slot_le hk; omega)
  obtain ⟨g1, s1, h1, i1⟩ := steps_scatter (κ := κ) (u := u) r hv' z0
  obtain ⟨g2, s2, h2, i2⟩ := steps_finish (κ := κ) (u := u) r h1
  refine ⟨g2, Steps.cons s0 (Steps.cons s1 s2), h2, fun q hq1 hq2 => ?_⟩
  rw [i2 q hq1 (by omega), i1 q hq1 hq2, i0 q hq2]

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks

import PE.ExpLUT.RunEncZip

/-!
# `σ_{g^j}` of a row of rings by an affine scatter and a signed fold

For `g = 1 + 2N/W` and `N = M W`, the coefficient `i = h W + r` (`h < M`, `r < W`) of `x` goes to
`σ_g(x)` at `g i mod 2N`, and `g i = (h W + r + 2 M r) + 2N h`. So accumulating `x_i` at the
scratch position `pos = h W + r (1 + 2M) < 3N` and folding the three scratch rings with the signs
`+, −, +` gives `σ_g(x)` exactly (`fold_scat`). Every index is affine in the loop variables, so
this is a plain circuit pass of `WordAdd`/`WordSub` calls. `2^t` such rounds in place give
`σ_{g^{2^t}}`; `2^t < W` does not depend on `κ`.

`out_autScatter` has the contract of `out_autColumns`, except that the first three rings of a
scratch buffer are clobbered.
-/

noncomputable section
set_option linter.overlappingInstances false

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.AutScatter

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Finset
open Schoolbook

variable {D : Dims}

/-- The scatter position of coefficient `h W + r`: `h W + r + 2 M r`, congruent to
`(1 + 2M)(h W + r)` modulo `2N` when `N = M W`. -/
def pos (W M h r : ℕ) : ℕ := h * W + r * (1 + 2 * M)

/-- One scattered coefficient. -/
def term (x : Rg D) (W M h r p : ℕ) : ZMod D.q :=
  if pos W M h r = p then coeff x (h * W + r) else 0

/-- The scratch contents after `r'` full outer rounds and `h'` inner rounds. -/
def part (x : Rg D) (W M r' h' : ℕ) (p : ℕ) : ZMod D.q :=
  (∑ r ∈ range r', ∑ h ∈ range M, term x W M h r p) + ∑ h ∈ range h', term x W M h r' p

/-- The complete scatter. -/
def scat (x : Rg D) (W M : ℕ) (p : ℕ) : ZMod D.q :=
  ∑ r ∈ range W, ∑ h ∈ range M, term x W M h r p

theorem sum_range_mul {β : Type*} [AddCommMonoid β] (f : ℕ → β) (W : ℕ) :
    ∀ M, ∑ j ∈ range (M * W), f j = ∑ h ∈ range M, ∑ r ∈ range W, f (h * W + r)
  | 0 => by simp
  | M + 1 => by
    rw [Nat.succ_mul, Finset.sum_range_add, sum_range_mul f W M, Finset.sum_range_succ]

theorem mod_two_n {P k N : ℕ} (hP : P < 3 * N) (hk : k < N) :
    (P % (2 * N) = k ↔ P = k ∨ P = k + 2 * N) ∧ (P % (2 * N) = k + N ↔ P = k + N) := by
  rcases lt_or_ge P (2 * N) with h | h
  · rw [Nat.mod_eq_of_lt h]; omega
  · have e : P % (2 * N) = P - 2 * N := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [e]; omega

theorem pointwise (x : Rg D) {W M h r k : ℕ} (hNM : M * W = D.N) (hh : h < M) (hr : r < W)
    (hk : k < D.N) :
    term x W M h r (0 * D.N + k) - term x W M h r (1 * D.N + k) + term x W M h r (2 * D.N + k) =
      (if (1 + 2 * M) * (h * W + r) % (2 * D.N) = k then coeff x (h * W + r) else 0) -
      (if (1 + 2 * M) * (h * W + r) % (2 * D.N) = k + D.N then coeff x (h * W + r) else 0) := by
  have e1 : (1 + 2 * M) * (h * W + r) = pos W M h r + 2 * D.N * h := by
    rw [← hNM]; unfold pos; ring
  have hlt1 : h * W + r < D.N := by
    rw [← hNM]
    have : h * W + W ≤ M * W := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hh
    omega
  have hlt2 : r * (2 * M) < 2 * D.N := by
    rw [← hNM]
    have := Nat.mul_lt_mul_of_pos_right hr (show 0 < 2 * M by
      rcases Nat.eq_zero_or_pos M with h0 | h0
      · subst h0; omega
      · omega)
    nlinarith
  have hP : pos W M h r < 3 * D.N := by
    unfold pos; rw [Nat.mul_add, Nat.mul_one]; omega
  rw [e1, Nat.add_mul_mod_self_left]
  obtain ⟨m1, m2⟩ := mod_two_n hP hk
  unfold term
  simp only [zero_mul, zero_add, one_mul]
  by_cases a1 : pos W M h r = k
  · rw [if_pos a1, if_neg (by omega), if_neg (by omega), if_pos (m1.mpr (Or.inl a1)),
      if_neg (by rw [m2]; omega)]
    ring
  · by_cases a2 : pos W M h r = D.N + k
    · rw [if_neg a1, if_pos a2, if_neg (by omega), if_neg (by rw [m1]; omega),
        if_pos (m2.mpr (by omega))]
      ring
    · by_cases a3 : pos W M h r = 2 * D.N + k
      · rw [if_neg a1, if_neg a2, if_pos a3, if_pos (m1.mpr (Or.inr (by omega))),
          if_neg (by rw [m2]; omega)]
        ring
      · rw [if_neg a1, if_neg a2, if_neg a3, if_neg (by rw [m1]; omega),
          if_neg (by rw [m2]; omega)]
        ring

/-- **Folding the scatter** with the signs `+, −, +` is the automorphism `σ_{1 + 2M}`. -/
theorem fold_scat (x : Rg D) {W M : ℕ} (hNM : M * W = D.N) :
    Schoolbook.pack D (scat x W M) 0 - Schoolbook.pack D (scat x W M) 1 + Schoolbook.pack D (scat x W M) 2 =
      aut D.N (1 + 2 * M) x := by
  apply Negacyclic.ext
  funext k
  have hk := k.isLt
  simp only [Negacyclic.coeffs_add, Negacyclic.coeffs_sub, Pi.add_apply, Pi.sub_apply, Schoolbook.pack,
    Negacyclic.coeffs_ofCoeffs, aut, autCoeffs]
  have hc : ∀ j : Fin D.N, x.coeffs j = coeff x j.val := fun j => by simp [coeff, j.isLt]
  simp only [hc]
  rw [Fin.sum_univ_eq_sum_range (fun j =>
    (if (1 + 2 * M) * j % (2 * D.N) = k.val then coeff x j else 0) -
    (if (1 + 2 * M) * j % (2 * D.N) = k.val + D.N then coeff x j else 0)) D.N]
  have hs := sum_range_mul (fun j =>
    (if (1 + 2 * M) * j % (2 * D.N) = k.val then coeff x j else 0) -
    (if (1 + 2 * M) * j % (2 * D.N) = k.val + D.N then coeff x j else 0)) W M
  rw [hNM] at hs
  rw [hs, Finset.sum_comm]
  unfold scat
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun h hh => ?_
  exact pointwise x hNM (mem_range.mp hh) (mem_range.mp hr) hk


theorem part_zero (x : Rg D) (W M : ℕ) : part x W M 0 0 = fun _ => 0 := by
  funext p; simp [part]

theorem part_next (x : Rg D) (W M r : ℕ) : part x W M r M = part x W M (r + 1) 0 := by
  funext p; simp [part, Finset.sum_range_succ]

theorem part_step (x : Rg D) (W M r h p : ℕ) :
    part x W M r (h + 1) p = part x W M r h p + term x W M h r p := by
  simp [part, Finset.sum_range_succ, add_assoc]

theorem part_last (x : Rg D) (W M : ℕ) : part x W M W 0 = scat x W M := by
  funext p; simp [part, scat]

theorem pack_congr {f g : ℕ → ZMod D.q} {L i : ℕ} (h : ∀ p < L * D.N, f p = g p) (hi : i < L) :
    Schoolbook.pack D f i = Schoolbook.pack D g i := by
  apply Negacyclic.ext
  funext j
  simp only [Schoolbook.pack, Negacyclic.coeffs_ofCoeffs]
  apply h
  have := Nat.mul_le_mul_right D.N (show i + 1 ≤ L by omega)
  rw [Nat.succ_mul] at this
  have := j.isLt
  omega

theorem gGen_eq {N W M : ℕ} (hW : 0 < W) (hNM : M * W = N) : gGen N W = 1 + 2 * M := by
  rw [gGen, ← hNM, ← Nat.mul_assoc, Nat.mul_div_cancel _ hW]

theorem odd_g (M : ℕ) : Odd (1 + 2 * M) := ⟨M, by ring⟩

/-- `N / W` as the size `NW` of the circuit. -/
theorem nw_mul (S κ : ℕ) :
    2 ^ (1 + 2 * Nat.clog 2 (κ + 1) + Nat.clog 2 (Nat.clog 2 (κ + 1) + 1)) * 2 ^ (dims S κ).b =
      (dims S κ).N := by
  rw [← pow_add]
  show _ = 2 ^ ringExp S κ
  congr 1
  unfold ringExp
  show _ = addr S + 1 + _ + _
  simp only [dims]
  omega

/-! ### The nodes -/

/-- Scratch position `h W + r (1 + 2 N/W)`. -/
def sIdx : Index := ⟨0, [("h", "W"), ("r", .add 1 (.mul 2 "NW"))]⟩

/-- Source coefficient `h W + r` of ring `col`. -/
def dIdx : Index := ⟨0, [("col", "N"), ("h", "W"), ("r", 1)]⟩

def clearIdx : Index := ⟨0, [("half", "N")]⟩

/-- Zero three rings of scratch. -/
def clear3 (sc : RB) : Node :=
  .loop "half" 3 (CoeffZip.ringNode true sc sc sc clearIdx clearIdx clearIdx)

/-- Accumulate every coefficient of ring `col` of `bd` at its scratch position. -/
def scatter (sc bd : RB) : Node :=
  .loop "r" "W" (.loop "h" "NW"
    (.call ⟨WordAdd, WordAdd.tm⟩ ["K"] [⟨sc.name, sIdx⟩, ⟨bd.name, dIdx⟩] [⟨sc.name, sIdx⟩]))

/-- Ring `col` of `bd` becomes `scratch₀ − scratch₁ + scratch₂`. -/
def fold1 (sc bd : RB) : Node :=
  CoeffZip.ringNode true sc sc bd ⟨0, []⟩ ⟨"N", []⟩ zipIndex

def fold2 (sc bd : RB) : Node :=
  CoeffZip.ringNode false bd sc bd zipIndex ⟨.mul 2 "N", []⟩ zipIndex

/-- One application of `σ_g`, `g = 1 + 2N/W`, to ring `col` of `bd`. -/
def round (sc bd : RB) : Node := .seq [clear3 sc, scatter sc bd, fold1 sc bd, fold2 sc bd]

/-- `σ_{g^{2^t}}` of each ring of a row: copy, then `2^t` rounds of `σ_g` in place. -/
def autScatter (sz : Size) (src dst sc : RB) (idx : Index) : Node :=
  .loop "col" sz (.seq [.copy ⟨dst.name, zipIndex⟩ ⟨src.name, idx⟩ "N",
    .loop "it" (.pow2 "t") (round sc dst)])

/-! ### Runs -/

variable {m : Type → Type} [Monad m] [Alternative m] [LawfulMonad m] [LawfulFailure m]
variable {κ S : ℕ} {H : Handler m} {env : String → ℕ} {s : Store} {σ : RB → ℕ → Rg D}

theorem run_clear3 {sc : RB} (hH0 : H.coins 0 = pure []) (hr : Rep D κ s σ)
    (hk : env "K" = D.K) (hn : env "N" = D.N) (h3 : 3 ≤ sc.len D κ) :
    ∃ f : ℕ → ZMod D.q, (∀ p < 3 * D.N, f p = 0) ∧
      Out D κ S H (clear3 sc) env s (Function.update σ sc (Schoolbook.pack D f)) := by
  let I := fun k t => ∃ w, Rep D κ t (Function.update σ sc w) ∧
    (∀ r < k, w r = 0) ∧ ∀ a, (∀ b : RB, b.name ≠ a) → t.lookup a = s.lookup a
  have h0 : I 0 s := ⟨σ sc, by simpa using hr, by simp, fun _ _ => rfl⟩
  unfold clear3
  suffices step : ∀ k < (3 : Size).eval κ env, ∀ t, I k t →
      ∃ t', (Node.run (explutCircuit S) κ H
        (CoeffZip.ringNode true sc sc sc clearIdx clearIdx clearIdx)
        (bindVar env "half" k) t : m Store) = pure t' ∧ I (k+1) t' by
    obtain ⟨t,he,w,hr',hz,hl⟩ := ex_loop (I := I) h0 step
    refine ⟨Schoolbook.flat D w, ?_, t, he, by rw [Schoolbook.pack_flat]; exact hr', hl⟩
    intro p h
    have hd := (Nat.div_lt_iff_lt_mul D.N_pos).mpr h
    rw [Schoolbook.flat, hz _ hd]
    simp [Schoolbook.coeff, Negacyclic.coeffs_zero]
  intro k hk' t ht
  change k < 3 at hk'
  obtain ⟨w,hr',hz,hl⟩ := ht
  have hb : k < sc.len D κ := by omega
  have he : ∀ u, clearIdx.eval κ (bindVar (bindVar env "half" k) "zi" u) = k * D.N := by
    intro u; simp [clearIdx, Index.eval, Size.eval, bindVar, hn, Nat.mul_comm]
  obtain ⟨v,hv,hrv,hlv⟩ := CoeffZip.out_ring true (S := S) (a := sc) (b := sc)
    (dst := sc) (env := bindVar env "half" k) (p := k) (q := k) (r := k)
    hH0 (w k) (w k) hr' (by simp [bindVar,hn]) (by simp [bindVar,hk])
    he hb he hb he hb (by simp) (by simp)
  rw [Function.update_self, Function.update_idem] at hrv
  refine ⟨v, hv, _, hrv, ?_, fun n h => (hlv n h).trans (hl n h)⟩
  intro r h
  rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ h) with hlt | rfl
  · simp [upd, not_le.mpr hlt, hz _ hlt]
  · simp [upd, CoeffZip.combine]


theorem pos_lt {W M h r : ℕ} (hNM : M * W = D.N) (hh : h < M) (hr : r < W) :
    h * W + r < D.N ∧ pos W M h r < 3 * D.N := by
  have hlt1 : h * W + r < D.N := by
    rw [← hNM]
    have : h * W + W ≤ M * W := by rw [← Nat.succ_mul]; exact Nat.mul_le_mul_right _ hh
    omega
  have hlt2 : r * (2 * M) < 2 * D.N := by
    rw [← hNM]
    have := Nat.mul_lt_mul_of_pos_right hr (show 0 < 2 * M by omega)
    nlinarith
  refine ⟨hlt1, ?_⟩
  unfold pos; rw [Nat.mul_add, Nat.mul_one]; omega

theorem lt_len {p L : ℕ} (hp : p < 3 * D.N) (h3 : 3 ≤ L) : p < L * D.N :=
  lt_of_lt_of_le hp (Nat.mul_le_mul_right _ h3)

theorem lt_ring {c L u : ℕ} (hc : c < L) (hu : u < D.N) : c * D.N + u < L * D.N := by
  have h := Nat.mul_le_mul_right D.N hc
  rw [Nat.succ_mul] at h
  omega

/-- The scratch holds `u` on its first three rings. -/
def SInv (D : Dims) (κ : ℕ) (s : Store) (σ : RB → ℕ → Rg D) (sc : RB) (u : ℕ → ZMod D.q)
    (t : Store) : Prop :=
  ∃ f : ℕ → ZMod D.q, Rep D κ t (Function.update σ sc (Schoolbook.pack D f)) ∧
    (∀ p < 3 * D.N, f p = u p) ∧ ∀ a, (∀ b : RB, b.name ≠ a) → t.lookup a = s.lookup a

set_option maxHeartbeats 1000000 in
theorem run_cell {sc bd : RB} {x : Rg D} {c W M r h : ℕ} {t : Store}
    (hH0 : H.coins 0 = pure []) (ht : SInv D κ s σ sc (part x W M r h) t)
    (hk : env "K" = D.K) (hn : env "N" = D.N) (hW : env "W" = W) (hM : env "NW" = M)
    (hcol : env "col" = c) (hNM : M * W = D.N)
    (h3 : 3 ≤ sc.len D κ) (hc : c < bd.len D κ) (hne : sc ≠ bd) (hx : σ bd c = x)
    (hh : h < M) (hr : r < W) :
    ∃ t', (Node.run (explutCircuit S) κ H
      (.call ⟨WordAdd, WordAdd.tm⟩ ["K"] [⟨sc.name, sIdx⟩, ⟨bd.name, dIdx⟩] [⟨sc.name, sIdx⟩])
      (bindVar (bindVar env "r" r) "h" h) t : m Store) = pure t' ∧
      SInv D κ s σ sc (part x W M r (h + 1)) t' := by
  obtain ⟨f, hrf, hf, hl⟩ := ht
  obtain ⟨hj, hP⟩ := pos_lt hNM hh hr
  let e := bindVar (bindVar env "r" r) "h" h
  have hk' : e "K" = D.K := by simp [e, bindVar, hk]
  have hps : pvOf κ e ["K"] = [D.K] := by simp [pvOf, Size.eval, hk']
  have hsI : sIdx.eval κ e = pos W M h r := by
    simp [sIdx, Index.eval, Size.eval, e, bindVar, hW, hM, pos]; ring
  have hdI : dIdx.eval κ e = c * D.N + (h * W + r) := by
    simp [dIdx, Index.eval, Size.eval, e, bindVar, hn, hW, hcol]; ring
  have hp := lt_len hP h3
  have hq := lt_ring hc hj
  let z := f (pos W M h r) + Schoolbook.coeff x (h * W + r)
  obtain ⟨t', ht', hrep, hl'⟩ := Schoolbook.out_scalar (S := S) (a := sc) (b := bd) (dst := sc)
    (z := z) (op := ⟨WordAdd, WordAdd.tm⟩) (ps := ["K"])
    (p0 := pt "x" 1 "K") (p1 := pt "y" 1 "K")
    hH0 hrf hk' hsI hp hdI hq hsI hp rfl rfl
    (by rw [hps]; rfl) (by rw [hps]; rfl) (by rw [hps]; rfl) (by rw [hps]; rfl)
    (fun _ => rfl) (by rw [hps]; rfl)
    (by intro cs
        rw [hps, Function.update_self, Schoolbook.flat_pack, Function.update_of_ne hne.symm,
          Schoolbook.flat_at _ _ hj, hx]
        exact Schoolbook.scalar_add (D := D) _ _ cs)
  rw [Function.update_self, Schoolbook.flat_pack, Function.update_idem] at hrep
  refine ⟨t', ht', _, hrep, ?_, fun a ha => (hl' a ha).trans (hl a ha)⟩
  intro p hp'
  rw [part_step]
  by_cases hpe : p = pos W M h r
  · subst hpe
    rw [Function.update_self]
    show f _ + _ = _
    rw [hf _ hp']
    simp [term]
  · rw [Function.update_of_ne hpe, hf _ hp']
    simp [term, Ne.symm hpe]

set_option maxHeartbeats 1000000 in
theorem run_scatter {sc bd : RB} {x : Rg D} {c W M : ℕ}
    (hH0 : H.coins 0 = pure []) (hr : Rep D κ s σ)
    (hk : env "K" = D.K) (hn : env "N" = D.N) (hW : env "W" = W) (hM : env "NW" = M)
    (hcol : env "col" = c) (hNM : M * W = D.N)
    (h3 : 3 ≤ sc.len D κ) (hc : c < bd.len D κ) (hne : sc ≠ bd) (hx : σ bd c = x)
    (hz : ∀ p < 3 * D.N, Schoolbook.flat D (σ sc) p = 0) :
    ∃ f : ℕ → ZMod D.q, (∀ p < 3 * D.N, f p = scat x W M p) ∧
      Out D κ S H (scatter sc bd) env s (Function.update σ sc (Schoolbook.pack D f)) := by
  have init : SInv D κ s σ sc (part x W M 0 0) s :=
    ⟨Schoolbook.flat D (σ sc), by simpa using hr, by intro p hp; rw [part_zero, hz p hp],
      fun _ _ => rfl⟩
  unfold scatter
  suffices step : ∀ r < ("W" : Size).eval κ env, ∀ t, SInv D κ s σ sc (part x W M r 0) t →
      ∃ t', (Node.run (explutCircuit S) κ H (.loop "h" "NW"
        (.call ⟨WordAdd, WordAdd.tm⟩ ["K"] [⟨sc.name, sIdx⟩, ⟨bd.name, dIdx⟩] [⟨sc.name, sIdx⟩]))
        (bindVar env "r" r) t : m Store) = pure t' ∧ SInv D κ s σ sc (part x W M (r + 1) 0) t' by
    obtain ⟨t, he, f, hrf, hf, hl⟩ :=
      ex_loop (I := fun r t => SInv D κ s σ sc (part x W M r 0) t) init step
    refine ⟨f, ?_, t, he, hrf, hl⟩
    intro p hp
    rw [hf p hp, show ("W" : Size).eval κ env = W from hW, part_last]
  intro r hr' t ht
  have hrW : r < W := by rw [show ("W" : Size).eval κ env = W from hW] at hr'; exact hr'
  have hMe : ("NW" : Size).eval κ (bindVar env "r" r) = M := by simp [Size.eval, bindVar, hM]
  obtain ⟨t2, h2, hI⟩ := ex_loop (m := m) (S := S) (H := H) (κ := κ) (i := "h") (sz := "NW")
    (env := bindVar env "r" r)
    (I := fun h t => SInv D κ s σ sc (part x W M r h) t) ht (fun h hh t' ht' => by
      rw [hMe] at hh
      exact run_cell hH0 ht' (by simp [bindVar, hk]) (by simp [bindVar, hn])
        (by simp [bindVar, hW]) (by simp [bindVar, hM]) (by simp [bindVar, hcol]) hNM h3 hc hne
        hx hh hrW)
  rw [hMe, part_next] at hI
  exact ⟨t2, h2, hI⟩

theorem upd_upd_one {α : Type*} (f g g' : ℕ → α) (c : ℕ) :
    upd (upd f c 1 g) c 1 g' = upd f c 1 g' := by
  funext r; simp only [upd]; split_ifs <;> rfl

set_option maxHeartbeats 1000000 in
theorem run_fold {sc bd : RB} {c : ℕ} (hH0 : H.coins 0 = pure []) (hr : Rep D κ s σ)
    (hk : env "K" = D.K) (hn : env "N" = D.N) (hcol : env "col" = c)
    (h3 : 3 ≤ sc.len D κ) (hc : c < bd.len D κ) (hne : sc ≠ bd) (y0 y1 y2 : Rg D)
    (h0 : σ sc 0 = y0) (h1 : σ sc 1 = y1) (h2 : σ sc 2 = y2) :
    ∃ s', (Node.runAll (explutCircuit S) κ H [fold1 sc bd, fold2 sc bd] env s : m Store) = pure s' ∧
      Rep D κ s' (Function.update σ bd (upd (σ bd) c 1 (fun _ => y0 - y1 + y2))) ∧
      ∀ a, (∀ b : RB, b.name ≠ a) → s'.lookup a = s.lookup a := by
  have hz : ∀ u, zipIndex.eval κ (bindVar env "zi" u) = c * D.N := by
    intro u; simp [zipIndex, Index.eval, Size.eval, bindVar, hn, hcol, Nat.mul_comm]
  refine ex_out (CoeffZip.out_ring (m := m) (S := S) (H := H) true (a := sc) (b := sc) (dst := bd) (p := 0) (q := 1) (r := c)
    hH0 y0 y1 hr hn hk (by intros; simp [Index.eval, Size.eval]) (by omega)
    (by intros; simp [Index.eval, Size.eval, bindVar, hn]) (by omega) hz hc h0 h1)
    fun s1 hr1 hl1 => ?_
  refine ex_out (CoeffZip.out_ring (m := m) (S := S) (H := H) false (a := bd) (b := sc) (dst := bd) (p := c) (q := 2) (r := c)
    hH0 (y0 - y1) y2 hr1 hn hk hz hc
    (by intros; simp [Index.eval, Size.eval, bindVar, hn]) (by omega) hz hc
    (by rw [Function.update_self]; simp [upd, CoeffZip.combine])
    (by rw [Function.update_of_ne hne, h2])) fun s2 hr2 hl2 => ?_
  refine ex_nil ⟨?_, fun a ha => (hl2 a ha).trans (hl1 a ha)⟩
  rw [Function.update_self, Function.update_idem, upd_upd_one] at hr2
  simpa [CoeffZip.combine] using hr2


theorem update_four {σ : RB → ℕ → Rg D} {sc bd : RB} (hne : sc ≠ bd) (w w' U U' : ℕ → Rg D) :
    Function.update (Function.update (Function.update (Function.update σ sc w) bd U) sc w') bd U' =
      Function.update (Function.update σ sc w') bd U' := by
  funext b
  by_cases hb : b = bd
  · subst hb; simp
  · by_cases hs : b = sc
    · subst hs; simp [hb]
    · simp [hb, hs]

set_option maxHeartbeats 1000000 in
theorem out_round {sc bd : RB} {x : Rg D} {c W M : ℕ}
    (hH0 : H.coins 0 = pure []) (hr : Rep D κ s σ)
    (hk : env "K" = D.K) (hn : env "N" = D.N) (hW : env "W" = W) (hM : env "NW" = M)
    (hcol : env "col" = c) (hNM : M * W = D.N)
    (h3 : 3 ≤ sc.len D κ) (hc : c < bd.len D κ) (hne : sc ≠ bd) (hx : σ bd c = x) :
    ∃ w, Out D κ S H (round sc bd) env s
      (Function.update (Function.update σ sc w) bd
        (upd (σ bd) c 1 (fun _ => aut D.N (1 + 2 * M) x))) := by
  obtain ⟨f1, hf1, s1, e1, r1, l1⟩ := run_clear3 (S := S) (H := H) (env := env) (sc := sc) hH0 hr hk hn h3
  obtain ⟨f2, hf2, s2, e2, r2, l2⟩ := run_scatter (S := S) (H := H) (bd := bd) (x := x) hH0 r1
    hk hn hW hM hcol hNM h3 hc hne (by rw [Function.update_of_ne hne.symm]; exact hx)
    (by intro p hp; rw [Function.update_self, Schoolbook.flat_pack, hf1 p hp])
  rw [Function.update_idem] at r2
  have hpk : ∀ i < 3, Schoolbook.pack D f2 i = Schoolbook.pack D (scat x W M) i :=
    fun i hi => pack_congr (L := 3) hf2 hi
  obtain ⟨s3, e3, r3, l3⟩ := run_fold (S := S) (H := H) (sc := sc) (bd := bd) (c := c) hH0 r2 hk hn
    hcol h3 hc hne (Schoolbook.pack D (scat x W M) 0) (Schoolbook.pack D (scat x W M) 1)
    (Schoolbook.pack D (scat x W M) 2)
    (by rw [Function.update_self, hpk 0 (by omega)]) (by rw [Function.update_self, hpk 1 (by omega)])
    (by rw [Function.update_self, hpk 2 (by omega)])
  rw [fold_scat x hNM, Function.update_of_ne hne.symm] at r3
  refine ⟨Schoolbook.pack D f2, s3, ?_, r3, fun a ha => (l3 a ha).trans ((l2 a ha).trans (l1 a ha))⟩
  unfold round
  rw [Node.run_seq, Node.runAll_cons, e1, LawfulFailure.pure_eq, pure_bind, Node.runAll_cons, e2,
    LawfulFailure.pure_eq, pure_bind]
  exact e3

set_option maxHeartbeats 1000000 in
theorem out_iter {sc bd : RB} {x : Rg D} {c W M j : ℕ}
    (hH0 : H.coins 0 = pure []) (hr : Rep D κ s σ)
    (hk : env "K" = D.K) (hn : env "N" = D.N) (hW : env "W" = W) (hM : env "NW" = M)
    (hcol : env "col" = c) (hNM : M * W = D.N) (hj : 2 ^ env "t" = j)
    (h3 : 3 ≤ sc.len D κ) (hc : c < bd.len D κ) (hne : sc ≠ bd) (hx : σ bd c = x) :
    ∃ w, Out D κ S H (.loop "it" (.pow2 "t") (round sc bd)) env s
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
      · simp [hb, hs]
  have step : ∀ i < (Size.pow2 "t").eval κ env, ∀ t, I i t →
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
  rw [show (Size.pow2 "t").eval κ env = j from hj] at hI
  obtain ⟨w, hrt, hl⟩ := hI
  exact ⟨w, t, e, hrt, hl⟩

set_option maxHeartbeats 1000000 in
theorem out_column {src dst sc : RB} {idx : Index} {o c W M j : ℕ} (y : Rg D)
    (hH0 : H.coins 0 = pure []) (hr : Rep D κ s σ)
    (hk : env "K" = D.K) (hn : env "N" = D.N) (hW : env "W" = W) (hM : env "NW" = M)
    (hcol : env "col" = c) (hNM : M * W = D.N) (hj : 2 ^ env "t" = j)
    (hi : idx.eval κ env = (o + c) * D.N) (hs : o + c + 1 ≤ src.len D κ) (hc : c < dst.len D κ)
    (h3 : 3 ≤ sc.len D κ) (hne : sc ≠ dst) (hy : σ src (o + c) = y) :
    ∃ w, Out D κ S H (.seq [.copy ⟨dst.name, zipIndex⟩ ⟨src.name, idx⟩ "N",
        .loop "it" (.pow2 "t") (round sc dst)]) env s
      (Function.update (Function.update σ sc w) dst
        (upd (σ dst) c 1 (fun _ => aut D.N ((1 + 2 * M) ^ j) y))) := by
  obtain ⟨s1, e1, r1, l1⟩ := out_copy (m := m) (S := S) (H := H) (c := "N") (n := 1)
    (b0 := src) (bo := dst) (i0 := idx) (io := zipIndex) (o0 := o + c) (oo := c)
    (fun _ => y) hr (by simp [Size.eval, hn]) hk hi hs
    (by simp [zipIndex, Index.eval, Size.eval, hn, hcol, Nat.mul_comm]) (by omega)
    (fun r hr => by rw [show r = 0 by omega, Nat.add_zero, hy])
  obtain ⟨w, s2, e2, r2, l2⟩ := out_iter (S := S) (H := H) (x := y) (j := j) hH0 r1 hk hn hW hM
    hcol hNM hj h3 hc hne (by simp [upd])
  rw [Function.update_self, upd_upd_one] at r2
  have hfun : Function.update (Function.update (Function.update σ dst
      (upd (σ dst) c 1 fun _ => y)) sc w) dst
        (upd (σ dst) c 1 (fun _ => aut D.N ((1 + 2 * M) ^ j) y)) =
      Function.update (Function.update σ sc w) dst
        (upd (σ dst) c 1 (fun _ => aut D.N ((1 + 2 * M) ^ j) y)) := by
    funext b
    by_cases hb : b = dst
    · subst hb; simp
    · by_cases hs' : b = sc
      · subst hs'; simp [hb]
      · simp [hb, hs']
  rw [hfun] at r2
  refine ⟨w, s2, ?_, r2, fun a ha => (l2 a ha).trans (l1 a ha)⟩
  rw [Node.run_seq, Node.runAll_cons, e1, LawfulFailure.pure_eq, pure_bind, Node.runAll_cons, e2,
    LawfulFailure.pure_eq, pure_bind, Node.runAll_nil, LawfulFailure.pure_eq]

theorem upd_single' {α : Type} (f g : ℕ → α) (c : ℕ) (x : α) (hx : x = g c) :
    upd (upd f 0 c g) c 1 (fun _ => x) = upd f 0 (c + 1) g := by
  funext r
  rcases lt_trichotomy r c with hr|hr|hr
  · rw [upd_lt hr]
    simp [upd, hr, show r < c + 1 by omega]
  · subst r; simp [upd, hx]
  · rw [upd_ge (by omega), upd_ge (by omega), upd_ge (by omega)]

set_option maxHeartbeats 1000000 in
/-- **The affine scatter/fold replaces `Aut` on a row of rings.** Same contract as
`out_autColumns`, except that the first three rings of the scratch buffer `sc` are clobbered. -/
theorem out_autScatter {src dst sc : RB} {idx : Index} {sz : Size} {n o W M j : ℕ}
    (hH0 : H.coins 0 = pure []) (f : ℕ → Rg D) (hr : Rep D κ s σ) (hn : sz.eval κ env = n)
    (hN : env "N" = D.N) (hK : env "K" = D.K) (hW : env "W" = W) (hM : env "NW" = M)
    (hNM : M * W = D.N) (hj : 2 ^ env "t" = j)
    (hi : ∀ c, idx.eval κ (bindVar env "col" c) = (o + c) * D.N)
    (hs : o + n ≤ src.len D κ) (hd : n ≤ dst.len D κ) (h3 : 3 ≤ sc.len D κ)
    (hsd : src ≠ dst) (hss : src ≠ sc) (hne : sc ≠ dst)
    (hf : ∀ r < n, σ src (o + r) = f r) :
    ∃ w, Out D κ S H (autScatter sz src dst sc idx) env s
      (Function.update (Function.update σ sc w) dst
        (upd (σ dst) 0 n fun r => sigmaE D.N D.K W (expOf W j 0) (f r))) := by
  have hWp : 0 < W := by
    rcases Nat.eq_zero_or_pos W with h0 | h0
    · have := D.N_pos; rw [h0, Nat.mul_zero] at hNM; omega
    · exact h0
  let F : ℕ → Rg D := fun r => sigmaE D.N D.K W (expOf W j 0) (f r)
  have hF : ∀ r, F r = aut D.N ((1 + 2 * M) ^ j) (f r) := fun r => by
    simp only [F, sigmaE, expOf, gGen_eq hWp hNM]; rfl
  let I := fun c t => ∃ w, Rep D κ t (Function.update (Function.update σ sc w) dst
      (upd (σ dst) 0 c F)) ∧ ∀ a, (∀ b : RB, b.name ≠ a) → t.lookup a = s.lookup a
  have init : I 0 s := by
    refine ⟨σ sc, rep_congr hr fun b r _ => ?_, fun _ _ => rfl⟩
    by_cases hb : b = dst
    · subst hb; simp [upd]
    · by_cases hs' : b = sc
      · subst hs'; simp [hb]
      · simp [hb, hs']
  have step : ∀ c < sz.eval κ env, ∀ t, I c t →
      ∃ t', (Node.run (explutCircuit S) κ H (.seq [.copy ⟨dst.name, zipIndex⟩ ⟨src.name, idx⟩ "N",
        .loop "it" (.pow2 "t") (round sc dst)]) (bindVar env "col" c) t : m Store) =
        pure t' ∧ I (c + 1) t' := by
    intro c hc t ⟨w, hrt, hl⟩
    rw [hn] at hc
    obtain ⟨w', t', e, hr', hl'⟩ := out_column (S := S) (H := H) (src := src) (dst := dst) (sc := sc) (idx := idx) (o := o) (c := c) (j := j) (f c) hH0 hrt
      (by simp [bindVar, hK]) (by simp [bindVar, hN]) (by simp [bindVar, hW]) (by simp [bindVar, hM])
      (by simp [bindVar]) hNM (by simp [bindVar, hj]) (hi c) (by omega) (by omega) h3 hne
      (by rw [Function.update_of_ne hsd, Function.update_of_ne hss]; exact hf c hc)
    rw [Function.update_self, update_four hne, upd_single' _ _ _ _ (hF c).symm] at hr'
    exact ⟨t', e, w', hr', fun a ha => (hl' a ha).trans (hl a ha)⟩
  obtain ⟨t, e, hI⟩ := ex_loop init step
  rw [hn] at hI
  obtain ⟨w, hrt, hl⟩ := hI
  exact ⟨w, t, e, hrt, hl⟩

end AdvancedCryptography.ExpLUT.Arch.EncRun.AutScatter

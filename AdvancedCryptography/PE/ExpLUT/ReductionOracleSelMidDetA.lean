import PE.ExpLUT.ReductionOracleSelMidSamp
import PE.ExpLUT.RunEncMathIdx

/-!
# The middle of `sel`: the copies and the first sums

After the samplers: the copies of `Ā`, the helper rows and `d` into `mpk2`, the core values `b`,
`h_k`, `c_m` into `ct2`, the hashes `B̄ · zr i` (`hs0`, `hs1`, `hbz`), `A₀` and `c₀`
(`phaseA`, with the facts `PA`).
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Oracle

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib Arch Dim Arch.EncRun

macro "lom" : tactic => `(tactic| (simp only [M4, C2, CD, AD, G4, oH, oa, oA0, oAin, oAaut, od,
  BC, J2, ch, cca, ccb, cci, cc0, ccm, oR0, oIn, oAu, nP, Nat.add_mul, Nat.one_mul] at *; omega))

theorem lt_blk {k k' n c : ℕ} (h : k' < k) (hc : c < n) : k' * n + c < k * n := by
  have : k' * n + n ≤ k * n := by nlinarith
  omega

theorem le_blk {k K n : ℕ} (h : k < K) : k * n + n ≤ K * n := by nlinarith

theorem upd_at {α : Type*} {f g : ℕ → α} {o n r : ℕ} (h1 : o ≤ r) (h2 : r < o + n) :
    upd f o n g r = g (r - o) := by
  simp only [upd]; rw [if_pos ⟨h1, h2⟩]

theorem upd0 {α : Type*} {f g : ℕ → α} {n r : ℕ} (h : r < n) : upd f 0 n g r = g r := by
  rw [upd_at (Nat.zero_le _) (by omega), Nat.sub_zero]

variable {C : Consts}

/-- The hash sums `Σ_{c < m̄} f_c Z_{r m̄ + c}`. -/
def hsum (D : Dims) (f z : ℕ → Rg D) (r : ℕ) : Rg D :=
  ∑ c ∈ Finset.range D.mb, f c * z (r * D.mb + c)

theorem hsum_congr (D : Dims) {f g : ℕ → Rg D} (z : ℕ → Rg D) (r : ℕ)
    (h : ∀ c < D.mb, f c = g c) : hsum D f z r = hsum D g z r :=
  Finset.sum_congr rfl fun c hc => by rw [h c (Finset.mem_range.mp hc)]

theorem mmF_eq (D : Dims) {n p r : ℕ} (f0 f1 : ℕ → Rg D) (hr : r < p) :
    mmF D n p f0 f1 r = ∑ c ∈ Finset.range n, f0 c * f1 (r * n + c) := by
  simp only [mmF, Nat.div_eq_of_lt hr, Nat.mod_eq_of_lt hr, Nat.zero_mul, Nat.zero_add]

/-- **The facts after the copies and the first sums**, from the meaning `σ` after the samplers. -/
structure PA (D : Dims) (κ : ℕ) (σ σ' : SB → ℕ → Rg D) : Prop where
  keep : ∀ b ∈ [SB.Z2, .hh2, .iaB, .ivB, .iad, .ivd, .iaH, .ivH, .e10, .e01, .g0, .g1], σ' b = σ b
  m1 : ∀ r < BC D, σ' .mpk2 r = σ .iaB r
  m2 : ∀ r < BC D, σ' .mpk2 (BC D + r) = σ .mpk2 (BC D + r)
  m3 : ∀ k < J2 D, ∀ c < C2 D, σ' .mpk2 (oH D + k * M4 D + c) = σ .iaH (k * C2 D + c)
  m4 : ∀ k < J2 D, ∀ c < C2 D,
    σ' .mpk2 (oH D + C2 D + k * M4 D + c) = σ .hh2 (k * C2 D + c)
  m5 : σ' .mpk2 (od D κ) = σ .iad 0
  m6 : σ' .mpk2 (od D κ + 1) = σ .mpk2 (od D κ + 1)
  m7 : ∀ q < C2 D, σ' .mpk2 (oA0 D κ + q) =
    hsum D (σ .iaB) (σ .Z2) (oR0 D κ + q) + σ .g0 q
  m8 : ∀ q < C2 D, σ' .mpk2 (oA0 D κ + C2 D + q) =
    hsum D (fun c => σ .mpk2 (BC D + c)) (σ .Z2) (oR0 D κ + q) + σ .g1 q
  c1 : ∀ r < BC D, σ' .ct2 r = σ .ivB r + σ .mpk2 (BC D + r)
  c2 : ∀ k < J2 D, ∀ c < C2 D, σ' .ct2 (ch D + k * C2 D + c) =
    σ .ivH (k * C2 D + c) - σ .g1 c + σ .hh2 (k * C2 D + c)
  c3 : σ' .ct2 (ccm D κ) = σ .ivd 0 + σ .mpk2 (od D κ + 1)
  c4 : ∀ q < C2 D, σ' .ct2 (cc0 D κ + q) =
    hsum D (fun c => σ .ivB c + σ .mpk2 (BC D + c)) (σ .Z2) (oR0 D κ + q) +
      σ .ct2 (cc0 D κ + q)
  c5 : ∀ r < D.b * CD D, σ' .ct2 (cca D + r) = σ .ct2 (cca D + r)
  c6 : ∀ r < κ * C2 D, σ' .ct2 (ccb D + r) = σ .ct2 (ccb D + r)
  c7 : ∀ r < κ * CD D, σ' .ct2 (cci D κ + r) = σ .ct2 (cci D κ + r)
  h0 : ∀ r < nP D κ, σ' .hs0 r = hsum D (σ .iaB) (σ .Z2) r
  h1 : ∀ r < nP D κ, σ' .hs1 r = hsum D (fun c => σ .mpk2 (BC D + c)) (σ .Z2) r
  hb : ∀ r < nP D κ, σ' .hbz r =
    hsum D (fun c => σ .ivB c + σ .mpk2 (BC D + c)) (σ .Z2) r

/-- `sx_out` with the new meaning as a fresh variable `σ''` (with its equation): later steps then
apply to a variable, which keeps the kernel from comparing unfolded meanings. -/
theorem sx_outg {A : Implementation} {kA : ℕ} {a : Algorithm} {s : Store} {n : Node}
    {ns : List Node} {env : String → ℕ} {F : String → List ℕ} {σ' : SB → ℕ → Rg C.D}
    {Q : (String → List ℕ) → Prop} (h : SOut C A kA a s n env F σ')
    (k : ∀ F' σ'', σ'' = σ' → SRep C F' σ'' → (∀ x, (∀ b : SB, b.name ≠ x) → F' x = F x) →
      SEx C A kA a s ns env F' Q) :
    SEx C A kA a s (n :: ns) env F Q :=
  sx_out h fun F' r u => k F' σ' rfl r u

variable (A : Implementation) (kA : ℕ) (a : Algorithm) (s : Store)

/-- The copies `Ā`, then the helper rows `H_k = [aH_k; H⁽²⁾_k]`. -/
theorem stepA1 (env : String → ℕ) {F : String → List ℕ} {σ : SB → ℕ → Rg C.D}
    (hrep : SRep C F σ) {ns : List Node} {Q : (String → List ℕ) → Prop}
    (k : ∀ F' σ', SRep C F' σ' → (∀ b, b ≠ .mpk2 → σ' b = σ b) →
      (∀ r < BC C.D, σ' .mpk2 r = σ .iaB r) →
      (∀ r, BC C.D ≤ r → r < oH C.D ∨ oa C.D ≤ r → σ' .mpk2 r = σ .mpk2 r) →
      (∀ k < J2 C.D, ∀ c < C2 C.D, σ' .mpk2 (oH C.D + k * M4 C.D + c) = σ .iaH (k * C2 C.D + c) ∧
        σ' .mpk2 (oH C.D + C2 C.D + k * M4 C.D + c) = σ .hh2 (k * C2 C.D + c)) →
      (∀ x, (∀ b : SB, b.name ≠ x) → F' x = F x) → SEx C A kA a s ns env F' Q) :
    SEx C A kA a s (.copy (ri .mpk2 (.const 0)) (ri .iaB (.const 0)) (.mul (oc C "BC") (oc C "N")) ::
      .loop "k" (oc C "J2") (.seq [
        .copy (rt .mpk2 (.mul (oc C "oH") (oc C "N")) "k" (.mul (oc C "M4") (oc C "N")))
          (rt .iaH (.const 0) "k" (.mul (oc C "C2") (oc C "N"))) (.mul (oc C "C2") (oc C "N")),
        .copy (rt .mpk2 (.mul (.add (oc C "oH") (oc C "C2")) (oc C "N")) "k" (.mul (oc C "M4") (oc C "N")))
          (rt .hh2 (.const 0) "k" (.mul (oc C "C2") (oc C "N"))) (.mul (oc C "C2") (oc C "N"))]) :: ns)
      env F Q := by
  have hK := C.D.K_pos
  refine sx_out (so_copy (b0 := .iaB) (bo := .mpk2) (o0 := 0) (oo := 0) (n := BC C.D) hrep
    (by sze) (by ixe) (by bnd) (by ixe) (by bnd)) fun F1 r1 u1 => ?_
  set σ1 := Function.update σ SB.mpk2 (upd (σ SB.mpk2) 0 (BC C.D) fun r => σ SB.iaB (0 + r)) with hσ1
  let I : ℕ → (String → List ℕ) → Prop := fun k F' => ∃ σ', SRep C F' σ' ∧
    (∀ b, b ≠ .mpk2 → σ' b = σ1 b) ∧
    (∀ r, r < oH C.D ∨ oH C.D + k * M4 C.D ≤ r → σ' .mpk2 r = σ1 .mpk2 r) ∧
    (∀ k' < k, ∀ c < C2 C.D, σ' .mpk2 (oH C.D + k' * M4 C.D + c) = σ1 .iaH (k' * C2 C.D + c) ∧
      σ' .mpk2 (oH C.D + C2 C.D + k' * M4 C.D + c) = σ1 .hh2 (k' * C2 C.D + c)) ∧
    (∀ x, (∀ b : SB, b.name ≠ x) → F' x = F1 x)
  refine sx_node (I := I (J2 C.D)) ?_ fun F2 ⟨σ2, r2, hkeep, hfr, hdone, u2⟩ => ?_
  · have := sx_loop (C := C) (A := A) (kA := kA) (a := a) (s := s) (i := "k") (sz := oc C "J2")
      (body := .seq [
        .copy (rt .mpk2 (.mul (oc C "oH") (oc C "N")) "k" (.mul (oc C "M4") (oc C "N")))
          (rt .iaH (.const 0) "k" (.mul (oc C "C2") (oc C "N"))) (.mul (oc C "C2") (oc C "N")),
        .copy (rt .mpk2 (.mul (.add (oc C "oH") (oc C "C2")) (oc C "N")) "k" (.mul (oc C "M4") (oc C "N")))
          (rt .hh2 (.const 0) "k" (.mul (oc C "C2") (oc C "N"))) (.mul (oc C "C2") (oc C "N"))])
      (env := env) (I := I) (F := F1)
      ⟨σ1, r1, fun _ _ => rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ _ => rfl⟩ ?_
    · simpa only [Size.eval, oe_J2] using this
    intro k hk F ⟨σ', hr, hkeep, hfr, hdone, hu⟩
    simp only [Size.eval, oe_J2] at hk
    have hk1 := le_blk (n := C2 C.D) hk
    have hk2 := le_blk (n := M4 C.D) hk
    refine sx_seq (sx_out (so_copy (b0 := .iaH) (bo := .mpk2) (o0 := k * C2 C.D)
      (oo := oH C.D + k * M4 C.D) (n := C2 C.D) hr (by sze) (by ixe) (by bnd) (by ixe) (by bnd))
      fun Fa ra ua => sx_out (so_copy (b0 := .hh2) (bo := .mpk2) (o0 := k * C2 C.D)
      (oo := oH C.D + C2 C.D + k * M4 C.D) (n := C2 C.D) ra (by sze) (by ixe) (by bnd) (by ixe)
        (by bnd)) fun Fb rb ub => sx_nil ⟨_, rb, ?_, ?_, ?_, ?_⟩)
    · intro b hb
      rw [Function.update_of_ne hb, Function.update_of_ne hb]; exact hkeep b hb
    · intro r hr'
      simp only [Function.update_self]
      rw [upd_out _ _ (by lom), upd_out _ _ (by lom)]
      exact hfr r (by lom)
    · intro k' hk' c hc
      simp only [Function.update_self, Function.update_of_ne (show SB.hh2 ≠ SB.mpk2 by decide)]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hk' | rfl
      · have := lt_blk (n := M4 C.D) hk' (show C2 C.D + c < M4 C.D by lom)
        rw [upd_out _ _ (by lom), upd_out _ _ (by lom),
          upd_out _ _ (by lom), upd_out _ _ (by lom)]
        exact hdone k' hk' c hc
      · rw [upd_out _ _ (by lom), upd_in _ _ hc, upd_in _ _ hc,
          hkeep _ (by decide), hkeep _ (by decide)]
        exact ⟨rfl, rfl⟩
    · intro x hx; rw [ub x hx, ua x hx, hu x hx]
  · refine k F2 σ2 r2 (fun b hb => ?_) (fun r hr => ?_) (fun r h1 h2 => ?_) (fun k hk c hc => ?_)
      (fun x hx => by rw [u2 x hx, u1 x hx])
    · rw [hkeep b hb, hσ1, Function.update_of_ne hb]
    · rw [hfr r (Or.inl (by simp only [oH, BC] at *; omega)), hσ1, Function.update_self,
        upd_at (Nat.zero_le _) (by omega)]
      simp
    · rw [hfr r (by simp only [oH, oa, BC] at *; omega), hσ1, Function.update_self,
        upd_out _ _ (by omega)]
    · obtain ⟨e1, e2⟩ := hdone k hk c hc
      rw [e1, e2, hσ1, Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
      exact ⟨rfl, rfl⟩

/-- `d₁` into `mpk2`, `b`, the helpers `h_k` and `c_m` into `ct2`. -/
theorem stepA2 (env : String → ℕ) {F : String → List ℕ} {σ : SB → ℕ → Rg C.D}
    (hrep : SRep C F σ) {ns : List Node} {Q : (String → List ℕ) → Prop}
    (k : ∀ F' σ', SRep C F' σ' → (∀ b, b ≠ .mpk2 → b ≠ .ct2 → b ≠ .x1 → σ' b = σ b) →
      (∀ r, r ≠ od C.D C.κ → σ' .mpk2 r = σ .mpk2 r) → σ' .mpk2 (od C.D C.κ) = σ .iad 0 →
      (∀ r < BC C.D, σ' .ct2 r = σ .ivB r + σ .mpk2 (BC C.D + r)) →
      (∀ k < J2 C.D, ∀ c < C2 C.D, σ' .ct2 (ch C.D + k * C2 C.D + c) =
        σ .ivH (k * C2 C.D + c) - σ .g1 c + σ .hh2 (k * C2 C.D + c)) →
      σ' .ct2 (ccm C.D C.κ) = σ .ivd 0 + σ .mpk2 (od C.D C.κ + 1) →
      (∀ r, cca C.D ≤ r → r < ccm C.D C.κ → σ' .ct2 r = σ .ct2 r) →
      (∀ x, (∀ b : SB, b.name ≠ x) → F' x = F x) → SEx C A kA a s ns env F' Q) :
    SEx C A kA a s (.copy (ri .mpk2 (.mul (oc C "od") (oc C "N"))) (ri .iad (.const 0)) (oc C "N") ::
      .call ⟨RAdd, RAdd.tm⟩ [oc C "BC", oc C "N", oc C "K"]
        [rf .ivB, ri .mpk2 (.mul (oc C "BC") (oc C "N"))] [rf .ct2] ::
      .loop "k" (oc C "J2") (.seq [
        .call ⟨RSub, RSub.tm⟩ [oc C "C2", oc C "N", oc C "K"]
          [rt .ivH (.const 0) "k" (.mul (oc C "C2") (oc C "N")), rf .g1] [rf .x1],
        .call ⟨RAdd, RAdd.tm⟩ [oc C "C2", oc C "N", oc C "K"]
          [rf .x1, rt .hh2 (.const 0) "k" (.mul (oc C "C2") (oc C "N"))]
          [rt .ct2 (.mul (oc C "ch") (oc C "N")) "k" (.mul (oc C "C2") (oc C "N"))]]) ::
      .call ⟨RAdd, RAdd.tm⟩ [.const 1, oc C "N", oc C "K"]
        [rf .ivd, ri .mpk2 (.mul (.add (oc C "od") (.const 1)) (oc C "N"))]
        [ri .ct2 (.mul (oc C "ccm") (oc C "N"))] :: ns) env F Q := by
  have hK := C.D.K_pos
  have p3 : ([oc C "BC", oc C "N", oc C "K"] : List Size).map (·.eval kA env) =
      [BC C.D, C.D.N, C.D.K] := by pse
  have p1 : ([.const 1, oc C "N", oc C "K"] : List Size).map (·.eval kA env) =
      [1, C.D.N, C.D.K] := by pse
  refine sx_outg (so_copy (b0 := .iad) (bo := .mpk2) (o0 := 0) (oo := od C.D C.κ) (n := 1) hrep
    (by sze; ring) (by ixe) (by bnd) (by ixe) (by bnd)) fun F3 σ3 hσ3 r3 u3 => ?_
  refine sx_outg (so_RAdd (b0 := .ivB) (b1 := .mpk2) (bo := .ct2) (o0 := 0) (o1 := BC C.D) (oo := 0)
    (fun r => σ3 .ivB (0 + r)) (fun r => σ3 .mpk2 (BC C.D + r)) r3 p3 (by ixe) (by bnd)
    (by ixe) (by bnd) (by ixe) (by bnd) (fun _ _ => rfl) (fun _ _ => rfl)) fun F4 σ4 hσ4 r4 u4 => ?_
  let I : ℕ → (String → List ℕ) → Prop := fun k F' => ∃ σ', SRep C F' σ' ∧
    (∀ b, b ≠ .ct2 → b ≠ .x1 → σ' b = σ4 b) ∧
    (∀ r, r < ch C.D ∨ ch C.D + k * C2 C.D ≤ r → σ' .ct2 r = σ4 .ct2 r) ∧
    (∀ k' < k, ∀ c < C2 C.D, σ' .ct2 (ch C.D + k' * C2 C.D + c) =
      σ4 .ivH (k' * C2 C.D + c) - σ4 .g1 c + σ4 .hh2 (k' * C2 C.D + c)) ∧
    (∀ x, (∀ b : SB, b.name ≠ x) → F' x = F4 x)
  refine sx_node (I := I (J2 C.D)) ?_ fun F5 ⟨σ5, r5, hkeep, hfr, hdone, u5⟩ => ?_
  · have := sx_loop (C := C) (A := A) (kA := kA) (a := a) (s := s) (i := "k") (sz := oc C "J2")
      (body := .seq [
        .call ⟨RSub, RSub.tm⟩ [oc C "C2", oc C "N", oc C "K"]
          [rt .ivH (.const 0) "k" (.mul (oc C "C2") (oc C "N")), rf .g1] [rf .x1],
        .call ⟨RAdd, RAdd.tm⟩ [oc C "C2", oc C "N", oc C "K"]
          [rf .x1, rt .hh2 (.const 0) "k" (.mul (oc C "C2") (oc C "N"))]
          [rt .ct2 (.mul (oc C "ch") (oc C "N")) "k" (.mul (oc C "C2") (oc C "N"))]])
      (env := env) (I := I) (F := F4)
      ⟨σ4, r4, fun _ _ _ => rfl, fun _ _ => rfl, fun _ h => absurd h (Nat.not_lt_zero _),
        fun _ _ => rfl⟩ ?_
    · simpa only [Size.eval, oe_J2] using this
    intro k hk F ⟨σ', hr, hkeep, hfr, hdone, hu⟩
    simp only [Size.eval, oe_J2] at hk
    have hk1 := le_blk (n := C2 C.D) hk
    have pc : ([oc C "C2", oc C "N", oc C "K"] : List Size).map (·.eval kA (bindVar env "k" k)) =
        [C2 C.D, C.D.N, C.D.K] := by pse
    refine sx_seq (sx_outg (so_RSub (b0 := .ivH) (b1 := .g1) (bo := .x1) (o0 := k * C2 C.D) (o1 := 0)
      (oo := 0) (fun r => σ' .ivH (k * C2 C.D + r)) (fun r => σ' .g1 (0 + r)) hr pc (by ixe)
      (by bnd) (by ixe) (by bnd) (by ixe) (by bnd) (fun _ _ => rfl) (fun _ _ => rfl))
      fun Fa σa hσa ra ua => sx_outg (so_RAdd (b0 := .x1) (b1 := .hh2) (bo := .ct2) (o0 := 0)
      (o1 := k * C2 C.D) (oo := ch C.D + k * C2 C.D) (fun r => σa .x1 (0 + r))
      (fun r => σa .hh2 (k * C2 C.D + r)) ra pc (by ixe) (by bnd) (by ixe) (by bnd)
      (by ixe) (by bnd) (fun _ _ => rfl) (fun _ _ => rfl)) fun Fb σb hσb rb ub =>
        sx_nil ⟨σb, rb, ?_, ?_, ?_, ?_⟩)
    · intro b h1 h2
      rw [hσb, Function.update_of_ne h1, hσa, Function.update_of_ne h2]; exact hkeep b h1 h2
    · intro r hr'
      rw [hσb, Function.update_self, upd_out _ _ (by lom), hσa, Function.update_of_ne (by decide)]
      exact hfr r (by lom)
    · intro k' hk' c hc
      rw [hσb, Function.update_self]
      rcases Nat.lt_succ_iff_lt_or_eq.mp hk' with hk' | rfl
      · have := lt_blk (n := C2 C.D) hk' hc
        rw [upd_out _ _ (by lom), hσa, Function.update_of_ne (by decide)]
        exact hdone k' hk' c hc
      · rw [upd_in _ _ hc, hσa, Function.update_self, upd_at (Nat.zero_le _) (by omega),
          Function.update_of_ne (show SB.hh2 ≠ SB.x1 by decide),
          hkeep .ivH (by decide) (by decide), hkeep .g1 (by decide) (by decide),
          hkeep .hh2 (by decide) (by decide)]
        simp only [Nat.zero_add, Nat.sub_zero]
    · intro x hx; rw [ub x hx, ua x hx, hu x hx]
  · refine sx_outg (so_RAdd (b0 := .ivd) (b1 := .mpk2) (bo := .ct2) (o0 := 0) (o1 := od C.D C.κ + 1)
      (oo := ccm C.D C.κ) (fun r => σ5 .ivd (0 + r)) (fun r => σ5 .mpk2 (od C.D C.κ + 1 + r)) r5 p1
      (by ixe) (by bnd) (by ixe) (by bnd) (by ixe) (by bnd) (fun _ _ => rfl) (fun _ _ => rfl))
      fun F6 σ6 hσ6 r6 u6 => k F6 σ6 r6 ?_ ?_ ?_ ?_ ?_ ?_ ?_
        (fun x hx => by rw [u6 x hx, u5 x hx, u4 x hx, u3 x hx])
    · intro b h1 h2 h3
      rw [hσ6, Function.update_of_ne h2, hkeep b h2 h3, hσ4, Function.update_of_ne h2, hσ3,
        Function.update_of_ne h1]
    · intro r hr
      rw [hσ6, Function.update_of_ne (by decide), hkeep _ (by decide) (by decide), hσ4,
        Function.update_of_ne (by decide), hσ3, Function.update_self, upd_out _ _ (by omega)]
    · rw [hσ6, Function.update_of_ne (by decide), hkeep _ (by decide) (by decide), hσ4,
        Function.update_of_ne (by decide), hσ3, Function.update_self,
        upd_at (le_refl _) (by omega)]
      simp only [Nat.sub_self, Nat.zero_add]
    · intro r hr
      rw [hσ6, Function.update_self, upd_out _ _ (by lom), hfr r (Or.inl (by lom)), hσ4,
        Function.update_self, upd_at (Nat.zero_le _) (by omega), hσ3,
        Function.update_of_ne (by decide), Function.update_self, upd_out _ _ (by lom)]
      simp only [Nat.zero_add, Nat.sub_zero]
    · intro k hk c hc
      have := lt_blk (n := C2 C.D) hk hc
      rw [hσ6, Function.update_self, upd_out _ _ (by lom), hdone k hk c hc, hσ4,
        Function.update_of_ne (by decide), Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), hσ3, Function.update_of_ne (by decide),
        Function.update_of_ne (by decide), Function.update_of_ne (by decide)]
    · rw [hσ6, Function.update_self, upd_at (le_refl _) (by omega)]
      simp only [Nat.sub_self, Nat.add_zero]
      rw [hkeep .ivd (by decide) (by decide), hkeep .mpk2 (by decide) (by decide), hσ4,
        Function.update_of_ne (by decide), Function.update_of_ne (by decide), hσ3,
        Function.update_of_ne (by decide), Function.update_self, upd_out _ _ (by omega)]
    · intro r h1 h2
      rw [hσ6, Function.update_self, upd_out _ _ (by lom), hfr r (Or.inr (by lom)), hσ4,
        Function.update_self, upd_out _ _ (by lom), hσ3, Function.update_of_ne (by decide)]

/-- The hashes `hs0`, `hs1`, `hbz`, then `A₀` into `mpk2` and `c₀` into `ct2`. -/
theorem stepA3 (env : String → ℕ) {F : String → List ℕ} {σ : SB → ℕ → Rg C.D}
    (hrep : SRep C F σ) {ns : List Node} {Q : (String → List ℕ) → Prop}
    (k : ∀ F' σ', SRep C F' σ' →
      (∀ b, b ≠ .mpk2 → b ≠ .ct2 → b ≠ .hs0 → b ≠ .hs1 → b ≠ .hbz → σ' b = σ b) →
      (∀ r, r < oA0 C.D C.κ ∨ oA0 C.D C.κ + M4 C.D ≤ r → σ' .mpk2 r = σ .mpk2 r) →
      (∀ q < C2 C.D, σ' .mpk2 (oA0 C.D C.κ + q) =
        hsum C.D (fun c => σ .mpk2 c) (σ .Z2) (oR0 C.D C.κ + q) + σ .g0 q) →
      (∀ q < C2 C.D, σ' .mpk2 (oA0 C.D C.κ + C2 C.D + q) =
        hsum C.D (fun c => σ .mpk2 (BC C.D + c)) (σ .Z2) (oR0 C.D C.κ + q) + σ .g1 q) →
      (∀ r, r < cc0 C.D C.κ ∨ cc0 C.D C.κ + C2 C.D ≤ r → σ' .ct2 r = σ .ct2 r) →
      (∀ q < C2 C.D, σ' .ct2 (cc0 C.D C.κ + q) =
        hsum C.D (fun c => σ .ct2 c) (σ .Z2) (oR0 C.D C.κ + q) + σ .ct2 (cc0 C.D C.κ + q)) →
      (∀ r < nP C.D C.κ, σ' .hs0 r = hsum C.D (fun c => σ .mpk2 c) (σ .Z2) r) →
      (∀ r < nP C.D C.κ, σ' .hs1 r = hsum C.D (fun c => σ .mpk2 (BC C.D + c)) (σ .Z2) r) →
      (∀ r < nP C.D C.κ, σ' .hbz r = hsum C.D (fun c => σ .ct2 c) (σ .Z2) r) →
      (∀ x, (∀ b : SB, b.name ≠ x) → F' x = F x) → SEx C A kA a s ns env F' Q) :
    SEx C A kA a s (
      .call ⟨MatMulT, MatMulT.tm⟩ [.const 1, oc C "mb", oc C "nP", oc C "N", oc C "K"]
        [rf .mpk2, rf .Z2] [rf .hs0] ::
      .call ⟨MatMulT, MatMulT.tm⟩ [.const 1, oc C "mb", oc C "nP", oc C "N", oc C "K"]
        [ri .mpk2 (.mul (oc C "BC") (oc C "N")), rf .Z2] [rf .hs1] ::
      .call ⟨MatMulT, MatMulT.tm⟩ [.const 1, oc C "mb", oc C "nP", oc C "N", oc C "K"]
        [rf .ct2, rf .Z2] [rf .hbz] ::
      .call ⟨RAdd, RAdd.tm⟩ [oc C "C2", oc C "N", oc C "K"]
        [ri .hs0 (.mul (oc C "oR0") (oc C "N")), rf .g0] [ri .mpk2 (.mul (oc C "oA0") (oc C "N"))] ::
      .call ⟨RAdd, RAdd.tm⟩ [oc C "C2", oc C "N", oc C "K"]
        [ri .hs1 (.mul (oc C "oR0") (oc C "N")), rf .g1]
        [ri .mpk2 (.mul (.add (oc C "oA0") (oc C "C2")) (oc C "N"))] ::
      .call ⟨RAdd, RAdd.tm⟩ [oc C "C2", oc C "N", oc C "K"]
        [ri .hbz (.mul (oc C "oR0") (oc C "N")), ri .ct2 (.mul (oc C "cc0") (oc C "N"))]
        [ri .ct2 (.mul (oc C "cc0") (oc C "N"))] :: ns) env F Q := by
  have hK := C.D.K_pos
  have pm : ([.const 1, oc C "mb", oc C "nP", oc C "N", oc C "K"] : List Size).map (·.eval kA env) =
      [1, C.D.mb, nP C.D C.κ, C.D.N, C.D.K] := by pse
  have pc : ([oc C "C2", oc C "N", oc C "K"] : List Size).map (·.eval kA env) =
      [C2 C.D, C.D.N, C.D.K] := by pse
  have hmm : ∀ (f z : ℕ → Rg C.D) r, r < nP C.D C.κ →
      mmF C.D C.D.mb (nP C.D C.κ) (fun r => f (0 + r)) (fun r => z (0 + r)) r = hsum C.D f z r := by
    intro f z r hr
    rw [mmF_eq _ _ _ hr]; simp only [hsum, Nat.zero_add]
  have hmm' : ∀ (f z : ℕ → Rg C.D) r, r < nP C.D C.κ →
      mmF C.D C.D.mb (nP C.D C.κ) (fun r => f (BC C.D + r)) (fun r => z (0 + r)) r =
        hsum C.D (fun c => f (BC C.D + c)) z r := by
    intro f z r hr
    rw [mmF_eq _ _ _ hr]; simp only [hsum, Nat.zero_add]
  refine sx_outg (so_MatMulT (b0 := .mpk2) (b1 := .Z2) (bo := .hs0) (o0 := 0) (o1 := 0) (oo := 0)
    hrep pm (by ixe) (by bnd) (by ixe) (by bnd) (by ixe) (by bnd)) fun F1 σ1 hσ1 r1 u1 => ?_
  refine sx_outg (so_MatMulT (b0 := .mpk2) (b1 := .Z2) (bo := .hs1) (o0 := BC C.D) (o1 := 0) (oo := 0)
    r1 pm (by ixe) (by bnd) (by ixe) (by bnd) (by ixe) (by bnd)) fun F2 σ2 hσ2 r2 u2 => ?_
  refine sx_outg (so_MatMulT (b0 := .ct2) (b1 := .Z2) (bo := .hbz) (o0 := 0) (o1 := 0) (oo := 0)
    r2 pm (by ixe) (by bnd) (by ixe) (by bnd) (by ixe) (by bnd)) fun F3 σ3 hσ3 r3 u3 => ?_
  refine sx_outg (so_RAdd (b0 := .hs0) (b1 := .g0) (bo := .mpk2) (o0 := oR0 C.D C.κ) (o1 := 0)
    (oo := oA0 C.D C.κ) (fun r => σ3 .hs0 (oR0 C.D C.κ + r)) (fun r => σ3 .g0 (0 + r)) r3 pc
    (by ixe) (by bnd) (by ixe) (by bnd) (by ixe) (by bnd) (fun _ _ => rfl) (fun _ _ => rfl))
    fun F4 σ4 hσ4 r4 u4 => ?_
  refine sx_outg (so_RAdd (b0 := .hs1) (b1 := .g1) (bo := .mpk2) (o0 := oR0 C.D C.κ) (o1 := 0)
    (oo := oA0 C.D C.κ + C2 C.D) (fun r => σ4 .hs1 (oR0 C.D C.κ + r)) (fun r => σ4 .g1 (0 + r)) r4 pc
    (by ixe) (by bnd) (by ixe) (by bnd) (by ixe) (by bnd) (fun _ _ => rfl) (fun _ _ => rfl))
    fun F5 σ5 hσ5 r5 u5 => ?_
  refine sx_outg (so_RAdd (b0 := .hbz) (b1 := .ct2) (bo := .ct2) (o0 := oR0 C.D C.κ)
    (o1 := cc0 C.D C.κ) (oo := cc0 C.D C.κ) (fun r => σ5 .hbz (oR0 C.D C.κ + r))
    (fun r => σ5 .ct2 (cc0 C.D C.κ + r)) r5 pc
    (by ixe) (by bnd) (by ixe) (by bnd) (by ixe) (by bnd) (fun _ _ => rfl) (fun _ _ => rfl))
    fun F6 σ6 hσ6 r6 u6 => k F6 σ6 r6 ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
      (fun x hx => by rw [u6 x hx, u5 x hx, u4 x hx, u3 x hx, u2 x hx, u1 x hx])
  · intro b h1 h2 h3 h4 h5
    rw [hσ6, Function.update_of_ne h2, hσ5, Function.update_of_ne h1, hσ4,
      Function.update_of_ne h1, hσ3, Function.update_of_ne h5, hσ2, Function.update_of_ne h4,
      hσ1, Function.update_of_ne h3]
  · intro r hr
    rw [hσ6, Function.update_of_ne (by decide), hσ5, Function.update_self, upd_out _ _ (by lom),
      hσ4, Function.update_self, upd_out _ _ (by lom), hσ3, Function.update_of_ne (by decide),
      hσ2, Function.update_of_ne (by decide), hσ1, Function.update_of_ne (by decide)]
  · intro q hq
    have hq' : oR0 C.D C.κ + q < nP C.D C.κ := by lom
    rw [hσ6, Function.update_of_ne (by decide), hσ5, Function.update_self, upd_out _ _ (by lom),
      hσ4, Function.update_self, upd_in _ _ hq, hσ3, Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), hσ2, Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), hσ1, Function.update_self, upd0 (by lom),
      hmm _ _ _ hq', Function.update_of_ne (by decide), Nat.zero_add]
  · intro q hq
    have hq' : oR0 C.D C.κ + q < nP C.D C.κ := by lom
    rw [hσ6, Function.update_of_ne (by decide), hσ5, Function.update_self, upd_in _ _ hq,
      hσ4, Function.update_of_ne (by decide), Function.update_of_ne (by decide), hσ3,
      Function.update_of_ne (by decide), Function.update_of_ne (by decide), hσ2,
      Function.update_self, upd0 (by lom), Function.update_of_ne (by decide), hσ1,
      Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), hmm' _ _ _ hq', Nat.zero_add]
  · intro r hr
    rw [hσ6, Function.update_self, upd_out _ _ (by lom), hσ5, Function.update_of_ne (by decide),
      hσ4, Function.update_of_ne (by decide), hσ3, Function.update_of_ne (by decide),
      hσ2, Function.update_of_ne (by decide), hσ1, Function.update_of_ne (by decide)]
  · intro q hq
    have hq' : oR0 C.D C.κ + q < nP C.D C.κ := by lom
    rw [hσ6, Function.update_self, upd_in _ _ hq, hσ5, Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), hσ4, Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), hσ3, Function.update_self, upd0 (by lom),
      Function.update_of_ne (by decide), hσ2, Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), hσ1, Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), hmm _ _ _ hq']
  · intro r hr
    rw [hσ6, Function.update_of_ne (by decide), hσ5, Function.update_of_ne (by decide), hσ4,
      Function.update_of_ne (by decide), hσ3, Function.update_of_ne (by decide), hσ2,
      Function.update_of_ne (by decide), hσ1, Function.update_self,
      upd0 (by lom), hmm _ _ _ hr]
  · intro r hr
    rw [hσ6, Function.update_of_ne (by decide), hσ5, Function.update_of_ne (by decide), hσ4,
      Function.update_of_ne (by decide), hσ3, Function.update_of_ne (by decide), hσ2,
      Function.update_self, upd0 (by lom), hσ1, Function.update_of_ne (by decide),
      Function.update_of_ne (by decide), hmm' _ _ _ hr]
  · intro r hr
    rw [hσ6, Function.update_of_ne (by decide), hσ5, Function.update_of_ne (by decide), hσ4,
      Function.update_of_ne (by decide), hσ3, Function.update_self,
      upd0 (by lom), hσ2, Function.update_of_ne (by decide), Function.update_of_ne (by decide),
      hσ1, Function.update_of_ne (by decide), Function.update_of_ne (by decide), hmm _ _ _ hr]

/-- The first twelve nodes after the samplers. -/
abbrev nodesA (C : Consts) : List Node := (detBody C).take 12

/-- **Phase A**: the copies and the first sums, with the facts `PA`. -/
theorem phaseA (env : String → ℕ) {F : String → List ℕ} {σ : SB → ℕ → Rg C.D}
    (hrep : SRep C F σ) {ns : List Node} {Q : (String → List ℕ) → Prop}
    (k : ∀ F' σ', SRep C F' σ' → PA C.D C.κ σ σ' →
      (∀ b, b ≠ .mpk2 → b ≠ .ct2 → b ≠ .x1 → b ≠ .hs0 → b ≠ .hs1 → b ≠ .hbz → σ' b = σ b) →
      (∀ x, (∀ b : SB, b.name ≠ x) → F' x = F x) → SEx C A kA a s ns env F' Q) :
    SEx C A kA a s (nodesA C ++ ns) env F Q := by
  have hK := C.D.K_pos
  have hmb : C.D.mb < BC C.D := by simp only [BC]; omega
  refine stepA1 A kA a s env hrep fun F1 σ1 r1 k1 a1 f1 d1 u1 => ?_
  refine stepA2 A kA a s env r1 fun F2 σ2 r2 k2 f2 o2 b2 h2 m2 g2 u2 => ?_
  refine stepA3 A kA a s env r2 fun F3 σ3 r3 k3 f3 a3 a3' f3c c3 e0 e1 eb u3 => ?_
  have K : ∀ b, b ≠ .mpk2 → b ≠ .ct2 → b ≠ .x1 → b ≠ .hs0 → b ≠ .hs1 → b ≠ .hbz → σ3 b = σ b :=
    fun b h1 h2 h3 h4 h5 h6 => by rw [k3 b h1 h2 h4 h5 h6, k2 b h1 h2 h3, k1 b h1]
  have eZ : σ2 .Z2 = σ .Z2 := by rw [k2 _ (by decide) (by decide) (by decide), k1 _ (by decide)]
  have mB : ∀ c < BC C.D, σ2 .mpk2 c = σ .iaB c := fun c hc => by
    rw [f2 c (by lom), a1 c hc]
  have mB2 : ∀ c < BC C.D, σ2 .mpk2 (BC C.D + c) = σ .mpk2 (BC C.D + c) := fun c hc => by
    rw [f2 _ (by lom), f1 _ (by omega) (Or.inl (by lom))]
  have cB : ∀ c < BC C.D, σ2 .ct2 c = σ .ivB c + σ .mpk2 (BC C.D + c) := fun c hc => by
    rw [b2 c hc, k1 _ (by decide), f1 _ (by omega) (Or.inl (by lom))]
  have cK : ∀ r, cca C.D ≤ r → r < cc0 C.D C.κ → σ3 .ct2 r = σ .ct2 r := fun r h1 h2 => by
    rw [f3c r (Or.inl h2), g2 r h1 (by lom), k1 _ (by decide)]
  refine k F3 σ3 r3 ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ K
    (fun x hx => by rw [u3 x hx, u2 x hx, u1 x hx])
  · intro b hb
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hb
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact K _ (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
  · intro r hr; rw [f3 r (Or.inl (by lom)), mB r hr]
  · intro r hr; rw [f3 _ (Or.inl (by lom)), mB2 r hr]
  · intro j hj c hc
    have := lt_blk (n := M4 C.D) hj (show c < M4 C.D by lom)
    rw [f3 _ (Or.inl (by lom)), f2 _ (by lom), (d1 j hj c hc).1]
  · intro j hj c hc
    have := lt_blk (n := M4 C.D) hj (show C2 C.D + c < M4 C.D by lom)
    rw [f3 _ (Or.inl (by lom)), f2 _ (by lom), (d1 j hj c hc).2]
  · rw [f3 _ (Or.inr (by lom)), o2, k1 .iad (by decide)]
  · rw [f3 _ (Or.inr (by lom)), f2 _ (by lom), f1 _ (by lom) (Or.inr (by lom))]
  · intro q hq
    rw [a3 q hq, eZ, k2 .g0 (by decide) (by decide) (by decide), k1 .g0 (by decide),
      hsum_congr C.D (g := σ .iaB) _ _ fun c hc => mB c (by omega)]
  · intro q hq
    rw [a3' q hq, eZ, k2 .g1 (by decide) (by decide) (by decide), k1 .g1 (by decide),
      hsum_congr C.D (g := fun c => σ .mpk2 (BC C.D + c)) _ _ fun c hc => mB2 c (by omega)]
  · intro r hr; rw [f3c r (Or.inl (by lom)), cB r hr]
  · intro j hj c hc
    have := lt_blk (n := C2 C.D) hj hc
    rw [f3c _ (Or.inl (by lom)), h2 j hj c hc, k1 .ivH (by decide), k1 .g1 (by decide),
      k1 .hh2 (by decide)]
  · rw [f3c _ (Or.inr (by lom)), m2, k1 .ivd (by decide), f1 _ (by lom) (Or.inr (by lom))]
  · intro q hq
    rw [c3 q hq, eZ, g2 _ (by lom) (by lom), k1 .ct2 (by decide),
      hsum_congr C.D (g := fun c => σ .ivB c + σ .mpk2 (BC C.D + c)) _ _
        fun c hc => cB c (by omega)]
  · intro r hr; exact cK _ (by lom) (by lom)
  · intro r hr; exact cK _ (by lom) (by lom)
  · intro r hr; exact cK _ (by lom) (by lom)
  · intro r hr
    rw [e0 r hr, eZ]
    exact hsum_congr C.D (g := σ .iaB) _ _ fun c hc => mB c (by omega)
  · intro r hr
    rw [e1 r hr, eZ]
    exact hsum_congr C.D (g := fun c => σ .mpk2 (BC C.D + c)) _ _ fun c hc => mB2 c (by omega)
  · intro r hr
    rw [eb r hr, eZ]
    exact hsum_congr C.D (g := fun c => σ .ivB c + σ .mpk2 (BC C.D + c)) _ _
      fun c hc => cB c (by omega)

end AdvancedCryptography.ExpLUT.Red.Oracle

end

import PE.ExpLUT.RunEncMathIdx

/-!
# The blocks of the ciphertext buffer at the end of `enc`

`ctFinal` evaluated on each block of the ciphertext buffer (`final_b`, `final_h`, `final_aut`,
`final_cinBot`, `final_cin`, `final_c0`, `final_cm`): each block holds the deterministic part
computed by its loop round plus the sample drawn into it. The three loops write disjoint blocks
(`foldl_blocks`).
-/

namespace AdvancedCryptography.ExpLUT.Arch.EncRun

open SigabaNeo SigabaNeo.Lattices Dim

/-- Linear arithmetic over the layout of the ciphertext buffer. -/
macro "lay" : tactic => `(tactic| ((try simp only [Cc, ccm, cc0, cci, ccb, cca, ch] at *); omega))

variable (D : Dims) (κ w : ℕ) (mp : ℕ → Rg D) (xv : ℕ → ℕ) (μ : Bool) (s : Rg D)

/-! ### The values written by the rounds -/

/-- The value of row `c` of the helper `h_{2t + neg}`, over the buffer `ct`. -/
def rowVal (t neg : ℕ) (ct : ℕ → Rg D) (c : ℕ) : Rg D :=
  (vecMatF D mp 2 (C2 D) (svF D s) (oH D + (2 * t + neg) * M4 D) c -
    scaleGF D (oneF D) (swF D s (expOf (2 ^ D.b) (2 ^ t) neg)) c) +
    ct (ch D + (2 * t + neg) * C2 D + c)

theorem helperRow_eq (t neg : ℕ) (ct : ℕ → Rg D) :
    helperRow D mp s t neg ct =
      upd ct (ch D + (2 * t + neg) * C2 D) (C2 D) (rowVal D mp s t neg ct) := rfl

/-- `C_{g_t}` from the row `row = h_{g_t⁻¹}`. -/
def gcV (t : ℕ) (row : ℕ → Rg D) : ℕ → Rg D :=
  upd (fun r => sigmaE D.N D.K (2 ^ D.b) (2 ^ t) (mp (oH D + (2 * t + 1) * M4 D + r))) (C2 D) (C2 D)
    fun c => sigmaE D.N D.K (2 ^ D.b) (2 ^ t) (mp (oH D + (2 * t + 1) * M4 D + (C2 D + c))) -
      sigmaE D.N D.K (2 ^ D.b) (2 ^ t) (row c)

/-- The deterministic part of the digit encodings of `C_{g_t}`. -/
def s2V (t : ℕ) (row : ℕ → Rg D) (c : ℕ) : Rg D :=
  vecMatF D mp 2 (CD D) (swF D s (2 ^ t)) (oAaut D κ + t * AD D) c -
    scaleGF D (ginvF D (gcV D mp t row)) (swF D s (2 ^ t)) c

theorem step2_eq (t : ℕ) (ct : ℕ → Rg D) :
    step2 D κ mp s t ct = upd ct (cca D + t * CD D) (CD D) fun c =>
      s2V D κ mp s t (fun c => ct (ch D + (2 * t + 1) * C2 D + c)) c + ct (cca D + t * CD D + c) :=
  rfl

/-- The deterministic part of the bottom row of `C^in_t`. -/
def cbV (t c : ℕ) : Rg D :=
  scaleGF D (fun _ => monoX D.N ^ (w * xv t)) (svF D s) c -
    vecMatF D mp 1 (C2 D) (svF D s) (oa D + t * C2 D) c

/-- `C^in_t` from its bottom row. -/
def cmV (t : ℕ) (row : ℕ → Rg D) : ℕ → Rg D :=
  fun r => if r < C2 D then mp (oa D + t * C2 D + r) else row (r - C2 D)

/-- The deterministic part of the digit encodings of `C^in_t`. -/
def s3V (t : ℕ) (row : ℕ → Rg D) (c : ℕ) : Rg D :=
  vecMatF D mp 2 (CD D) (svF D s) (oAin D κ + t * AD D) c -
    scaleGF D (ginvF D (cmV D mp t row)) (svF D s) c

theorem step3_eq (t : ℕ) (ct : ℕ → Rg D) :
    step3 D κ w mp xv s t ct =
      upd (upd ct (ccb D + t * C2 D) (C2 D) fun c => cbV D w mp xv s t c + ct (ccb D + t * C2 D + c))
        (cci D κ + t * CD D) (CD D) fun c =>
          s3V D κ mp s t (fun c =>
            upd ct (ccb D + t * C2 D) (C2 D) (fun c => cbV D w mp xv s t c + ct (ccb D + t * C2 D + c))
              (ccb D + t * C2 D + c)) c +
          upd ct (ccb D + t * C2 D) (C2 D) (fun c => cbV D w mp xv s t c + ct (ccb D + t * C2 D + c))
            (cci D κ + t * CD D + c) := rfl

/-- The deterministic part of `c₀`. -/
def c0V (c : ℕ) : Rg D :=
  vecMatF D mp 2 (C2 D) (svF D s) (oA0 D κ) c - scaleGF D (oneF D) (svF D s) c

/-- `μ ⌊q/2⌉`. -/
def accV : Rg D := if μ then algebraMap (ZMod D.q) (Rg D) (2 ^ (D.K - 1)) else 0

theorem tail_eq (ct : ℕ → Rg D) :
    tail D κ mp μ s ct =
      upd (upd ct (cc0 D κ) (C2 D) fun c => c0V D κ mp s c + ct (cc0 D κ + c)) (ccm D κ) 1 fun _ =>
        (vecMatF D mp 2 1 (svF D s) (od D κ) 0 +
          upd ct (cc0 D κ) (C2 D) (fun c => c0V D κ mp s c + ct (cc0 D κ + c)) (ccm D κ)) +
        accV D μ := rfl

/-! ### Arithmetic of blocks -/

theorem blk_in {o n t t' r : ℕ} (h1 : o + t * n ≤ r) (h2 : r < o + t * n + n) (h1' : o + t' * n ≤ r)
    (h2' : r < o + t' * n + n) : t = t' := by
  have := blk_eq (n := n) (k := t) (c := r - o - t * n) (k' := t') (by lay) (by lay) (by lay)
  lay

theorem blk_before {o n t t' : ℕ} (h : t' < t) : o + t' * n + n ≤ o + t * n := by
  have : (t' + 1) * n ≤ t * n := Nat.mul_le_mul_right _ h
  rw [Nat.succ_mul] at this
  lay

theorem blk_end {o n t T : ℕ} (h : t < T) : o + t * n + n ≤ o + T * n := blk_before h

theorem K_pos' : 0 < D.K := D.K_pos

/-- `ScaleG⟨G4⟩(GInvT⟨C2⟩(X), u)` reads `X` below `2 C2` only. -/
theorem scaleG_ginv_congr {X Y : ℕ → Rg D} (hXY : ∀ i < 2 * C2 D, X i = Y i) (u : ℕ → Rg D) {c : ℕ}
    (hc : c < CD D) : scaleGF D (ginvF D X) u c = scaleGF D (ginvF D Y) u c := by
  have hK := D.K_pos
  have h2K : 0 < 2 * D.K := by lay
  unfold scaleGF ginvF
  congr 3
  apply hXY
  set q := c / (2 * D.K)
  have hq : q < 2 * D.K * (2 * D.K) := by
    rw [Nat.div_lt_iff_lt_mul h2K]
    have : CD D = 2 * D.K * (2 * D.K) * (2 * D.K) := by simp only [CD]; ring
    lay
  have hb : q / (2 * D.K) < 2 * D.K := by rw [Nat.div_lt_iff_lt_mul h2K]; exact hq
  have ha : q % (2 * D.K) / D.K < 2 := by
    rw [Nat.div_lt_iff_lt_mul hK]; exact Nat.mod_lt _ h2K
  simp only [C2]
  interval_cases (q % (2 * D.K) / D.K) <;> lay

theorem gcV_congr (t : ℕ) {row row' : ℕ → Rg D} (h : ∀ c < C2 D, row c = row' c) :
    gcV D mp t row = gcV D mp t row' := by
  funext i
  unfold gcV upd
  split_ifs with hi
  · dsimp only; rw [h _ (by lay)]
  · rfl

theorem s3V_congr (t : ℕ) {row row' : ℕ → Rg D} (h : ∀ c < C2 D, row c = row' c) {c : ℕ}
    (hc : c < CD D) : s3V D κ mp s t row c = s3V D κ mp s t row' c := by
  unfold s3V
  rw [scaleG_ginv_congr D (fun i hi => ?_) _ hc]
  unfold cmV
  split_ifs with h1
  · rfl
  · exact h _ (by lay)

/-! ### The samples -/

section Samples

variable (L1 L2 L3 L4 L5 L6 : List (Rg D)) (em : Rg D)

theorem ct0_1 {c : ℕ} (hc : c < BC D) : ct0 D κ L1 L2 L3 L4 L5 L6 em c = L1.getD c 0 := by
  unfold ct0; rw [ite_eq_left hc]

theorem ct0_2 {q : ℕ} (hq : q < J2 D * C2 D) :
    ct0 D κ L1 L2 L3 L4 L5 L6 em (ch D + q) = L2.getD q 0 := by
  unfold ct0; rw [ite_eq_right (by lay), ite_eq_left (by lay)]; congr 1; lay

theorem ct0_3 {q : ℕ} (hq : q < D.b * CD D) :
    ct0 D κ L1 L2 L3 L4 L5 L6 em (cca D + q) = L3.getD q 0 := by
  unfold ct0; rw [ite_eq_right (by lay), ite_eq_right (by lay), ite_eq_left (by lay)]; congr 1; lay

theorem ct0_4 {q : ℕ} (hq : q < κ * C2 D) :
    ct0 D κ L1 L2 L3 L4 L5 L6 em (ccb D + q) = L4.getD q 0 := by
  unfold ct0
  rw [ite_eq_right (by lay), ite_eq_right (by lay), ite_eq_right (by lay), ite_eq_left (by lay)]; congr 1; lay

theorem ct0_5 {q : ℕ} (hq : q < κ * CD D) :
    ct0 D κ L1 L2 L3 L4 L5 L6 em (cci D κ + q) = L5.getD q 0 := by
  unfold ct0
  rw [ite_eq_right (by lay), ite_eq_right (by lay), ite_eq_right (by lay), ite_eq_right (by lay), ite_eq_left (by lay)]
  congr 1; lay

theorem ct0_6 {q : ℕ} (hq : q < C2 D) :
    ct0 D κ L1 L2 L3 L4 L5 L6 em (cc0 D κ + q) = L6.getD q 0 := by
  unfold ct0
  rw [ite_eq_right (by lay), ite_eq_right (by lay), ite_eq_right (by lay), ite_eq_right (by lay), ite_eq_right (by lay),
    ite_eq_left (by lay)]
  congr 1; lay

theorem ct0_7 : ct0 D κ L1 L2 L3 L4 L5 L6 em (ccm D κ) = em := by
  unfold ct0
  rw [ite_eq_right (by lay), ite_eq_right (by lay), ite_eq_right (by lay), ite_eq_right (by lay), ite_eq_right (by lay),
    ite_eq_right (by lay)]

/-! ### The loops -/

/-- The buffer after `b = s B + e_b`. -/
abbrev Fb : ℕ → Rg D := ctB D mp s (ct0 D κ L1 L2 L3 L4 L5 L6 em)

/-- After the first loop. -/
abbrev F1 : ℕ → Rg D :=
  (List.range D.b).foldl (fun ct t => step1 D mp s t ct) (Fb D κ mp s L1 L2 L3 L4 L5 L6 em)

/-- After the second loop. -/
abbrev F2 : ℕ → Rg D :=
  (List.range D.b).foldl (fun ct t => step2 D κ mp s t ct) (F1 D κ mp s L1 L2 L3 L4 L5 L6 em)

/-- After the third loop. -/
abbrev F3 : ℕ → Rg D :=
  (List.range κ).foldl (fun ct t => step3 D κ w mp xv s t ct) (F2 D κ mp s L1 L2 L3 L4 L5 L6 em)

theorem ctFinal_eq : ctFinal D κ w mp xv μ s L1 L2 L3 L4 L5 L6 em =
    tail D κ mp μ s (F3 D κ w mp xv s L1 L2 L3 L4 L5 L6 em) := rfl

theorem Fb_lo {c : ℕ} (hc : c < BC D) :
    Fb D κ mp s L1 L2 L3 L4 L5 L6 em c = vecMatF D mp 2 (BC D) (svF D s) 0 c + L1.getD c 0 := by
  have := upd_in (ct0 D κ L1 L2 L3 L4 L5 L6 em)
    (fun c => vecMatF D mp 2 (BC D) (svF D s) 0 c + ct0 D κ L1 L2 L3 L4 L5 L6 em c) (o := 0) hc
  simp only [Nat.zero_add] at this
  rw [Fb, ctB, this, ct0_1 D κ L1 L2 L3 L4 L5 L6 em hc]

theorem Fb_hi {r : ℕ} (hr : BC D ≤ r) :
    Fb D κ mp s L1 L2 L3 L4 L5 L6 em r = ct0 D κ L1 L2 L3 L4 L5 L6 em r := by
  rw [Fb, ctB, upd_out _ _ (Or.inr (by lay))]

theorem loop1 :
    (∀ r, (r < ch D ∨ cca D ≤ r) →
      F1 D κ mp s L1 L2 L3 L4 L5 L6 em r = Fb D κ mp s L1 L2 L3 L4 L5 L6 em r) ∧
    (∀ t < D.b, ∀ neg < 2, ∀ c < C2 D, F1 D κ mp s L1 L2 L3 L4 L5 L6 em (ch D + (2 * t + neg) * C2 D + c)
      = rowVal D mp s t neg (Fb D κ mp s L1 L2 L3 L4 L5 L6 em) c) := by
  set F0 := Fb D κ mp s L1 L2 L3 L4 L5 L6 em
  have e0 : ∀ t, (2 * t + 0) * C2 D = t * (2 * C2 D) := fun t => by ring
  have e1 : ∀ t, (2 * t + 1) * C2 D = t * (2 * C2 D) + C2 D := fun t => by ring
  have key := foldl_blocks (fun t r => ch D + t * (2 * C2 D) ≤ r ∧ r < ch D + t * (2 * C2 D) + 2 * C2 D)
    (fun t r => if r < ch D + t * (2 * C2 D) + C2 D then rowVal D mp s t 0 F0 (r - (ch D + t * (2 * C2 D)))
      else rowVal D mp s t 1 F0 (r - (ch D + t * (2 * C2 D) + C2 D)))
    F0 (fun t ct => step1 D mp s t ct) D.b
    (fun t _ t' _ r h h' => blk_in h.1 h.2 h'.1 h'.2) ?_
  · refine ⟨fun r hr => key.1 r fun t ht hin => ?_, fun t ht neg hneg c hc => ?_⟩
    · have := blk_end (o := ch D) (n := 2 * C2 D) ht
      have : D.b * (2 * C2 D) = J2 D * C2 D := by simp only [J2]; ring
      simp only [cca] at hr
      lay
    · interval_cases neg
      · have hr := key.2 t ht (ch D + (2 * t + 0) * C2 D + c) ⟨by rw [e0]; lay, by rw [e0]; lay⟩
        rw [ite_eq_left (by rw [e0]; lay)] at hr
        refine hr.trans ?_
        congr 1; rw [e0]; lay
      · have hr := key.2 t ht (ch D + (2 * t + 1) * C2 D + c) ⟨by rw [e1]; lay, by rw [e1]; lay⟩
        rw [ite_eq_right (by rw [e1]; lay)] at hr
        refine hr.trans ?_
        congr 1; rw [e1]; lay
  · intro t ht F hF
    have hF' : ∀ q, ch D + t * (2 * C2 D) ≤ q → F q = F0 q := fun q hq =>
      hF q fun t' ht' h => by have := blk_before (o := ch D) (n := 2 * C2 D) ht'; lay
    simp only [step1, helperRow_eq, e0, e1]
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · rw [upd_out _ _ (by lay), upd_out _ _ (by lay)]
    · by_cases h0 : r < ch D + t * (2 * C2 D) + C2 D
      · rw [upd_out _ _ (by lay), ite_eq_left h0]
        have := upd_in F (rowVal D mp s t 0 F) (o := ch D + t * (2 * C2 D)) (n := C2 D)
          (c := r - (ch D + t * (2 * C2 D))) (by lay)
        rw [show ch D + t * (2 * C2 D) + (r - (ch D + t * (2 * C2 D))) = r by lay] at this
        rw [this]
        unfold rowVal
        rw [hF' (ch D + (2 * t + 0) * C2 D + (r - (ch D + t * (2 * C2 D)))) (by rw [e0]; lay)]
      · rw [ite_eq_right h0]
        have := upd_in (upd F (ch D + t * (2 * C2 D)) (C2 D) (rowVal D mp s t 0 F))
          (rowVal D mp s t 1 (upd F (ch D + t * (2 * C2 D)) (C2 D) (rowVal D mp s t 0 F)))
          (o := ch D + (t * (2 * C2 D) + C2 D)) (n := C2 D) (c := r - (ch D + t * (2 * C2 D) + C2 D)) (by lay)
        rw [show ch D + (t * (2 * C2 D) + C2 D) + (r - (ch D + t * (2 * C2 D) + C2 D)) = r by lay]
          at this
        rw [this]
        unfold rowVal
        rw [e1, upd_out _ _ (by lay),
          hF' (ch D + (t * (2 * C2 D) + C2 D) + (r - (ch D + t * (2 * C2 D) + C2 D))) (by lay)]

theorem loop2 :
    (∀ r, r < cca D → F2 D κ mp s L1 L2 L3 L4 L5 L6 em r = F1 D κ mp s L1 L2 L3 L4 L5 L6 em r) ∧
    (∀ t < D.b, ∀ c < CD D, F2 D κ mp s L1 L2 L3 L4 L5 L6 em (cca D + t * CD D + c) =
      s2V D κ mp s t (fun c => F1 D κ mp s L1 L2 L3 L4 L5 L6 em (ch D + (2 * t + 1) * C2 D + c)) c +
        F1 D κ mp s L1 L2 L3 L4 L5 L6 em (cca D + t * CD D + c)) ∧
    (∀ r, ccb D ≤ r → F2 D κ mp s L1 L2 L3 L4 L5 L6 em r = F1 D κ mp s L1 L2 L3 L4 L5 L6 em r) := by
  set F0 := F1 D κ mp s L1 L2 L3 L4 L5 L6 em
  have key := foldl_blocks (fun t r => cca D + t * CD D ≤ r ∧ r < cca D + t * CD D + CD D)
    (fun t r => s2V D κ mp s t (fun c => F0 (ch D + (2 * t + 1) * C2 D + c)) (r - (cca D + t * CD D)) +
      F0 r)
    F0 (fun t ct => step2 D κ mp s t ct) D.b
    (fun t _ t' _ r h h' => blk_in h.1 h.2 h'.1 h'.2) ?_
  · refine ⟨fun r hr => key.1 r fun t ht hin => by lay, fun t ht c hc => ?_, fun r hr =>
      key.1 r fun t ht hin => ?_⟩
    · refine (key.2 t ht _ ⟨by lay, by lay⟩).trans ?_
      congr 2; lay
    · have := blk_end (o := cca D) (n := CD D) ht
      simp only [ccb] at hr
      lay
  · intro t ht F hF
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · rw [step2_eq, upd_out _ _ (by lay)]
    · have hin := upd_in F (fun c => s2V D κ mp s t (fun c => F (ch D + (2 * t + 1) * C2 D + c)) c +
        F (cca D + t * CD D + c)) (o := cca D + t * CD D) (n := CD D) (c := r - (cca D + t * CD D)) (by lay)
      rw [show cca D + t * CD D + (r - (cca D + t * CD D)) = r by lay] at hin
      rw [step2_eq, hin]
      have hrF : F r = F0 r := hF r fun t' ht' h => by
        have := blk_before (o := cca D) (n := CD D) ht'; lay
      rw [hrF]
      congr 1
      unfold s2V
      rw [gcV_congr D mp t (row' := fun c => F0 (ch D + (2 * t + 1) * C2 D + c)) fun c hc => hF _
        fun t' _ h => by
          have := blk_end (o := ch D) (n := 2 * C2 D) ht
          have : (2 * t + 1) * C2 D + C2 D = t * (2 * C2 D) + 2 * C2 D := by ring
          have : D.b * (2 * C2 D) = J2 D * C2 D := by simp only [J2]; ring
          simp only [cca] at h
          lay]

theorem loop3 :
    (∀ r, r < ccb D → F3 D κ w mp xv s L1 L2 L3 L4 L5 L6 em r = F2 D κ mp s L1 L2 L3 L4 L5 L6 em r) ∧
    (∀ t < κ, ∀ c < C2 D, F3 D κ w mp xv s L1 L2 L3 L4 L5 L6 em (ccb D + t * C2 D + c) =
      cbV D w mp xv s t c + F2 D κ mp s L1 L2 L3 L4 L5 L6 em (ccb D + t * C2 D + c)) ∧
    (∀ t < κ, ∀ c < CD D, F3 D κ w mp xv s L1 L2 L3 L4 L5 L6 em (cci D κ + t * CD D + c) =
      s3V D κ mp s t (fun c => cbV D w mp xv s t c + F2 D κ mp s L1 L2 L3 L4 L5 L6 em (ccb D + t * C2 D + c)) c +
        F2 D κ mp s L1 L2 L3 L4 L5 L6 em (cci D κ + t * CD D + c)) ∧
    (∀ r, cc0 D κ ≤ r → F3 D κ w mp xv s L1 L2 L3 L4 L5 L6 em r = F2 D κ mp s L1 L2 L3 L4 L5 L6 em r) := by
  set F0 := F2 D κ mp s L1 L2 L3 L4 L5 L6 em
  have key := foldl_blocks (fun t r => (ccb D + t * C2 D ≤ r ∧ r < ccb D + t * C2 D + C2 D) ∨
      (cci D κ + t * CD D ≤ r ∧ r < cci D κ + t * CD D + CD D))
    (fun t r => if r < cci D κ then cbV D w mp xv s t (r - (ccb D + t * C2 D)) + F0 r else
      s3V D κ mp s t (fun c => cbV D w mp xv s t c + F0 (ccb D + t * C2 D + c))
        (r - (cci D κ + t * CD D)) + F0 r)
    F0 (fun t ct => step3 D κ w mp xv s t ct) κ ?_ ?_
  · refine ⟨fun r hr => key.1 r fun t ht hin => ?_, fun t ht c hc => ?_, fun t ht c hc => ?_,
      fun r hr => key.1 r fun t ht hin => ?_⟩
    · have := blk_end (o := ccb D) (n := C2 D) ht
      lay
    · have := blk_end (o := ccb D) (n := C2 D) ht
      refine (key.2 t ht _ (Or.inl ⟨by lay, by lay⟩)).trans ?_
      rw [ite_eq_left (by lay)]
      congr 2; lay
    · refine (key.2 t ht _ (Or.inr ⟨by lay, by lay⟩)).trans ?_
      rw [ite_eq_right (by lay)]
      congr 2; lay
    · have := blk_end (o := ccb D) (n := C2 D) ht
      have := blk_end (o := cci D κ) (n := CD D) ht
      lay
  · intro t ht t' ht' r h h'
    have := blk_end (o := ccb D) (n := C2 D) ht
    have := blk_end (o := ccb D) (n := C2 D) ht'
    rcases h with h | h <;> rcases h' with h' | h'
    · exact blk_in h.1 h.2 h'.1 h'.2
    · lay
    · lay
    · exact blk_in h.1 h.2 h'.1 h'.2
  · intro t ht F hF
    have hA := blk_end (o := ccb D) (n := C2 D) ht
    have hB := blk_end (o := cci D κ) (n := CD D) ht
    have hown : ∀ q, (ccb D + t * C2 D ≤ q ∧ q < ccb D + t * C2 D + C2 D) ∨
        (cci D κ + t * CD D ≤ q ∧ q < cci D κ + t * CD D + CD D) → F q = F0 q := fun q hq =>
      hF q fun t' ht' h => by
        have := blk_before (o := ccb D) (n := C2 D) ht'
        have := blk_before (o := cci D κ) (n := CD D) ht'
        have := blk_end (o := ccb D) (n := C2 D) (Nat.lt_trans ht' ht)
        lay
    refine ⟨fun r hr => ?_, fun r hr => ?_⟩
    · rw [step3_eq, upd_out _ _ (by lay), upd_out _ _ (by lay)]
    · rw [step3_eq]
      rcases hr with hr | hr
      · rw [ite_eq_left (by lay), upd_out _ _ (by lay)]
        have hin := upd_in F (fun c => cbV D w mp xv s t c + F (ccb D + t * C2 D + c))
          (o := ccb D + t * C2 D) (n := C2 D) (c := r - (ccb D + t * C2 D)) (by lay)
        rw [show ccb D + t * C2 D + (r - (ccb D + t * C2 D)) = r by lay] at hin
        rw [hin, hown r (Or.inl hr)]
      · rw [ite_eq_right (by lay)]
        have hin := upd_in (upd F (ccb D + t * C2 D) (C2 D) (fun c => cbV D w mp xv s t c +
          F (ccb D + t * C2 D + c))) (fun c => s3V D κ mp s t (fun c =>
            upd F (ccb D + t * C2 D) (C2 D) (fun c => cbV D w mp xv s t c + F (ccb D + t * C2 D + c))
              (ccb D + t * C2 D + c)) c +
            upd F (ccb D + t * C2 D) (C2 D) (fun c => cbV D w mp xv s t c + F (ccb D + t * C2 D + c))
              (cci D κ + t * CD D + c)) (o := cci D κ + t * CD D) (n := CD D) (c := r - (cci D κ + t * CD D))
          (by lay)
        rw [show cci D κ + t * CD D + (r - (cci D κ + t * CD D)) = r by lay] at hin
        rw [hin, upd_out _ _ (by lay), hown r (Or.inr hr)]
        exact congrArg (· + F0 r) (s3V_congr D κ mp s t (fun c hc => by
          rw [upd_in _ _ hc, hown _ (Or.inl ⟨by lay, by lay⟩)]) (by lay))

/-! ### The blocks at the end -/

theorem final_lo {r : ℕ} (hr : r < cc0 D κ) :
    ctFinal D κ w mp xv μ s L1 L2 L3 L4 L5 L6 em r = F3 D κ w mp xv s L1 L2 L3 L4 L5 L6 em r := by
  rw [ctFinal_eq, tail_eq, upd_out _ _ (by lay), upd_out _ _ (by lay)]

theorem final_b {c : ℕ} (hc : c < BC D) :
    ctFinal D κ w mp xv μ s L1 L2 L3 L4 L5 L6 em c =
      vecMatF D mp 2 (BC D) (svF D s) 0 c + L1.getD c 0 := by
  rw [final_lo D κ w mp xv μ s L1 L2 L3 L4 L5 L6 em (by lay),
    (loop3 D κ w mp xv s L1 L2 L3 L4 L5 L6 em).1 c (by lay),
    (loop2 D κ mp s L1 L2 L3 L4 L5 L6 em).1 c (by lay),
    (loop1 D κ mp s L1 L2 L3 L4 L5 L6 em).1 c (Or.inl hc), Fb_lo D κ mp s L1 L2 L3 L4 L5 L6 em hc]

/-- The value of row `c` of the helper `h_{2t+neg}`. -/
def hV (t neg c : ℕ) : Rg D :=
  (vecMatF D mp 2 (C2 D) (svF D s) (oH D + (2 * t + neg) * M4 D) c -
    scaleGF D (oneF D) (swF D s (expOf (2 ^ D.b) (2 ^ t) neg)) c) + L2.getD ((2 * t + neg) * C2 D + c) 0

theorem F1_h {t neg c : ℕ} (ht : t < D.b) (hneg : neg < 2) (hc : c < C2 D) :
    F1 D κ mp s L1 L2 L3 L4 L5 L6 em (ch D + (2 * t + neg) * C2 D + c) = hV D mp s L2 t neg c := by
  rw [(loop1 D κ mp s L1 L2 L3 L4 L5 L6 em).2 t ht neg hneg c hc, rowVal, hV]
  have h1 : (2 * t + neg) * C2 D + c < J2 D * C2 D := by
    have := blk_end (o := 0) (n := C2 D) (show 2 * t + neg < J2 D by simp only [J2]; lay)
    lay
  rw [Fb_hi D κ mp s L1 L2 L3 L4 L5 L6 em (by lay), Nat.add_assoc (ch D),
    ct0_2 D κ L1 L2 L3 L4 L5 L6 em h1]

theorem final_h {t neg c : ℕ} (ht : t < D.b) (hneg : neg < 2) (hc : c < C2 D) :
    ctFinal D κ w mp xv μ s L1 L2 L3 L4 L5 L6 em (ch D + (2 * t + neg) * C2 D + c) =
      hV D mp s L2 t neg c := by
  have h1 : (2 * t + neg) * C2 D + c < J2 D * C2 D := by
    have := blk_end (o := 0) (n := C2 D) (show 2 * t + neg < J2 D by simp only [J2]; lay)
    lay
  rw [final_lo D κ w mp xv μ s L1 L2 L3 L4 L5 L6 em (by lay),
    (loop3 D κ w mp xv s L1 L2 L3 L4 L5 L6 em).1 _ (by lay),
    (loop2 D κ mp s L1 L2 L3 L4 L5 L6 em).1 _ (by lay), F1_h D κ mp s L1 L2 L3 L4 L5 L6 em ht hneg hc]

theorem final_aut {t c : ℕ} (ht : t < D.b) (hc : c < CD D) :
    ctFinal D κ w mp xv μ s L1 L2 L3 L4 L5 L6 em (cca D + t * CD D + c) =
      s2V D κ mp s t (hV D mp s L2 t 1) c + L3.getD (t * CD D + c) 0 := by
  have hb := blk_end (o := cca D) (n := CD D) ht
  rw [final_lo D κ w mp xv μ s L1 L2 L3 L4 L5 L6 em (by lay),
    (loop3 D κ w mp xv s L1 L2 L3 L4 L5 L6 em).1 _ (by lay),
    (loop2 D κ mp s L1 L2 L3 L4 L5 L6 em).2.1 t ht c hc,
    (loop1 D κ mp s L1 L2 L3 L4 L5 L6 em).1 _ (Or.inr (by lay)),
    Fb_hi D κ mp s L1 L2 L3 L4 L5 L6 em (by lay), Nat.add_assoc (cca D),
    ct0_3 D κ L1 L2 L3 L4 L5 L6 em (by have := blk_end (o := 0) (n := CD D) ht; lay)]
  congr 1
  unfold s2V
  rw [gcV_congr D mp t (row' := hV D mp s L2 t 1) fun c' hc' =>
    F1_h D κ mp s L1 L2 L3 L4 L5 L6 em ht (by lay) hc']

theorem F2_samp {q : ℕ} (hq : ccb D ≤ q) :
    F2 D κ mp s L1 L2 L3 L4 L5 L6 em q = ct0 D κ L1 L2 L3 L4 L5 L6 em q := by
  rw [(loop2 D κ mp s L1 L2 L3 L4 L5 L6 em).2.2 q hq,
    (loop1 D κ mp s L1 L2 L3 L4 L5 L6 em).1 _ (Or.inr (by lay)),
    Fb_hi D κ mp s L1 L2 L3 L4 L5 L6 em (by lay)]

/-- The bottom row of `C^in_t`. -/
def cbF (t c : ℕ) : Rg D := cbV D w mp xv s t c + L4.getD (t * C2 D + c) 0

theorem final_cinBot {t c : ℕ} (ht : t < κ) (hc : c < C2 D) :
    ctFinal D κ w mp xv μ s L1 L2 L3 L4 L5 L6 em (ccb D + t * C2 D + c) = cbF D w mp xv s L4 t c := by
  have hb := blk_end (o := ccb D) (n := C2 D) ht
  rw [final_lo D κ w mp xv μ s L1 L2 L3 L4 L5 L6 em (by lay),
    (loop3 D κ w mp xv s L1 L2 L3 L4 L5 L6 em).2.1 t ht c hc,
    F2_samp D κ mp s L1 L2 L3 L4 L5 L6 em (by lay), Nat.add_assoc (ccb D),
    ct0_4 D κ L1 L2 L3 L4 L5 L6 em (by have := blk_end (o := 0) (n := C2 D) ht; lay), cbF]

theorem final_cin {t c : ℕ} (ht : t < κ) (hc : c < CD D) :
    ctFinal D κ w mp xv μ s L1 L2 L3 L4 L5 L6 em (cci D κ + t * CD D + c) =
      s3V D κ mp s t (cbF D w mp xv s L4 t) c + L5.getD (t * CD D + c) 0 := by
  have hb := blk_end (o := cci D κ) (n := CD D) ht
  rw [final_lo D κ w mp xv μ s L1 L2 L3 L4 L5 L6 em (by lay),
    (loop3 D κ w mp xv s L1 L2 L3 L4 L5 L6 em).2.2.1 t ht c hc,
    F2_samp D κ mp s L1 L2 L3 L4 L5 L6 em (by lay), Nat.add_assoc (cci D κ),
    ct0_5 D κ L1 L2 L3 L4 L5 L6 em (by have := blk_end (o := 0) (n := CD D) ht; lay)]
  congr 1
  refine s3V_congr D κ mp s t (fun c' hc' => ?_) hc
  have := blk_end (o := ccb D) (n := C2 D) ht
  rw [F2_samp D κ mp s L1 L2 L3 L4 L5 L6 em (by lay), Nat.add_assoc (ccb D),
    ct0_4 D κ L1 L2 L3 L4 L5 L6 em (by have := blk_end (o := 0) (n := C2 D) ht; lay), cbF]

theorem final_c0 {c : ℕ} (hc : c < C2 D) :
    ctFinal D κ w mp xv μ s L1 L2 L3 L4 L5 L6 em (cc0 D κ + c) = c0V D κ mp s c + L6.getD c 0 := by
  rw [ctFinal_eq, tail_eq, upd_out _ _ (by lay), upd_in _ _ hc,
    (loop3 D κ w mp xv s L1 L2 L3 L4 L5 L6 em).2.2.2 _ (by lay),
    F2_samp D κ mp s L1 L2 L3 L4 L5 L6 em (by lay), ct0_6 D κ L1 L2 L3 L4 L5 L6 em hc]

theorem final_cm :
    ctFinal D κ w mp xv μ s L1 L2 L3 L4 L5 L6 em (ccm D κ) =
      (vecMatF D mp 2 1 (svF D s) (od D κ) 0 + em) + accV D μ := by
  rw [ctFinal_eq, tail_eq]
  have := upd_in (upd (F3 D κ w mp xv s L1 L2 L3 L4 L5 L6 em) (cc0 D κ) (C2 D) fun c =>
      c0V D κ mp s c + F3 D κ w mp xv s L1 L2 L3 L4 L5 L6 em (cc0 D κ + c))
    (fun _ => (vecMatF D mp 2 1 (svF D s) (od D κ) 0 +
      upd (F3 D κ w mp xv s L1 L2 L3 L4 L5 L6 em) (cc0 D κ) (C2 D) (fun c => c0V D κ mp s c +
        F3 D κ w mp xv s L1 L2 L3 L4 L5 L6 em (cc0 D κ + c)) (ccm D κ)) + accV D μ)
    (o := ccm D κ) (n := 1) (c := 0) (by lay)
  rw [Nat.add_zero] at this
  rw [this, upd_out _ _ (by lay), (loop3 D κ w mp xv s L1 L2 L3 L4 L5 L6 em).2.2.2 _ (by lay),
    F2_samp D κ mp s L1 L2 L3 L4 L5 L6 em (by lay), ct0_7]

end Samples

end AdvancedCryptography.ExpLUT.Arch.EncRun

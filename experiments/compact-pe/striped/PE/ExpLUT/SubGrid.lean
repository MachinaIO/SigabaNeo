import PE.ExpLUT.RunStripeExecute

/-!
# A quadratic-log lane count with a logarithmic digit period

For the degree with extra factor H, H = 2^clog2(ell+1), use 8 H²
frequencies. Each frequency consumes 8 H bits of the left input per word.
The tick count P * (8 H) is exactly the old span. Neither P nor a
division is needed in the circuit. The right input retains its full width.
-/
noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes.SubGrid
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Finset Grid

def ht (κ : ℕ) := Nat.clog 2 (Nat.clog 2 (κ+1) + 1)
def factor (κ : ℕ) := 2 ^ ht κ

def outerPlan (S κ : ℕ) : Plan :=
  ⟨Nat.clog 2 (κ+1), 2 ^ (addr S + 1 + ht κ), by positivity⟩

def fastPlan (S κ : ℕ) : Plan :=
  ⟨2 + 2 * ht κ, 2 ^ (Nat.clog 2 (κ+1) + addr S + 2 + ht κ - 2 * (2 + 2 * ht κ)),
    by positivity⟩

/-- A virtual plan for the digit machine only. It has the same P as fastPlan. -/
def clockPlan (S κ : ℕ) : Plan :=
  ⟨2 + ht κ, factor κ * (fastPlan S κ).d,
    Nat.mul_pos (Nat.two_pow_pos _) (fastPlan S κ).hd⟩

theorem log_bound (l : ℕ) : 3 * Nat.clog 2 (l+1) ≤ l + 5 := by
  have aux (j : ℕ) : 3 * (j+1) ≤ 2^j + 5 := by
    induction j with
    | zero => decide
    | succ j ih =>
      by_cases h : j < 2
      · interval_cases j <;> decide
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 2 ≤ j by omega)
      rw [pow_succ]
      omega
  rcases Nat.eq_zero_or_pos l with rfl | hl
  · decide
  have a := Nat.pow_pred_clog_lt_self (by decide : 1 < 2) (by omega : 1 < l+1)
  have b := Nat.clog_pos (by decide : 1 < 2) (by omega : 1 < l+1)
  have c := aux (Nat.clog 2 (l+1)).pred
  have := Nat.succ_pred_eq_of_pos b
  omega

theorem degree_eq (S κ : ℕ) : (dims S κ).N =
    (outerPlan S κ).B * (outerPlan S κ).m := altPlan_size S κ

theorem inner_eq {S : ℕ} (hS : 0 < S) (κ : ℕ) :
    (outerPlan S κ).M = (fastPlan S κ).B * (fastPlan S κ).m := by
  have := addr_lb hS
  have hb : 3 * ht κ ≤ Nat.clog 2 (κ+1) + 5 := log_bound _
  simp only [Plan.M, Plan.m, Plan.B, outerPlan, fastPlan, ← pow_add, ← pow_succ']
  congr 1
  omega

theorem same_period (S κ : ℕ) : (clockPlan S κ).P = (fastPlan S κ).P := by
  simp only [Plan.P, Plan.M, Plan.m, Plan.B, clockPlan, factor, ← mul_assoc, ← pow_add]
  rw [show 2 + ht κ + ht κ = 2 + 2 * ht κ by omega]
  rfl

theorem lane_ratio (S κ : ℕ) :
    (fastPlan S κ).T = (clockPlan S κ).T * factor κ := by
  rw [Plan.T_eq, Plan.T_eq, factor, ← pow_add]
  simp only [fastPlan, clockPlan]
  congr 1
  omega

theorem clock_size (S κ : ℕ) : (clockPlan S κ).T = 8 * factor κ := by
  rw [Plan.T_eq, factor, show 8 = 2^3 by decide, ← pow_add]
  simp only [clockPlan]
  congr 1
  omega

theorem bit_budget (S κ : ℕ) :
    16 * (outerPlan S κ).B * (fastPlan S κ).B < bias (clockPlan S κ).T := by
  have hu : Nat.clog 2 (κ+1) + 1 ≤ factor κ := Nat.le_pow_clog (by decide) _
  have hv : ht κ < factor κ := Nat.lt_two_pow_self
  rw [bias, clock_size, show 16 = 2^4 by decide, Plan.B, Plan.B, ← pow_add, ← pow_add]
  apply Nat.pow_lt_pow_right (by decide)
  simp only [outerPlan, fastPlan]
  omega

theorem clock_fits (S κ : ℕ) : (clockPlan S κ).T < (dims S κ).K := by
  have h : factor κ ≤ 2 * (Nat.clog 2 (κ+1) + 1) := altPow_clog _
  have : Nat.clog 2 (κ+1) ≤ κ := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  have := altK_ge S κ
  rw [clock_size]
  omega

def logH : Size := .clog2 (.add ell 1)
def digits : Size := .pow2 (.add 3 logH)
def lanes : Size := .pow2 (.add 3 (.mul 2 logH))
def extent (S : ℕ) : Size := .mul (spanSize S) (.pow2 logH)
def degree (S : ℕ) : Size := .pow2 (.add (.add (.const (addr S + 1)) (.mul 2 ell)) logH)

theorem span_eq_fast {S : ℕ} (hS : 0 < S) (κ : ℕ) :
    (extent S).evalK κ = span (fastPlan S κ) := by
  rw [span, mul_comm (fastPlan S κ).P, area, ← inner_eq hS]
  change 2 ^ (Nat.clog 2 (κ+1) + (addr S + 5)) * 2 ^ ht κ = _
  simp only [Plan.M, Plan.m, Plan.B, outerPlan, show 8 = 2^3 by decide,
    ← pow_add, ← pow_succ']
  congr 1
  omega

theorem exact_ticks {S : ℕ} (hS : 0 < S) (κ : ℕ) :
    (spanSize S).evalK κ = span (clockPlan S κ) := by
  have h := span_eq_fast hS κ
  rw [span, lane_ratio, ← mul_assoc, ← same_period] at h
  exact Nat.mul_right_cancel (show 0 < factor κ from Nat.two_pow_pos _) h


def circuit (S : ℕ) : Implementation where
  name := "Short digit period across a quadratic-log set of frequencies"
  sizes := [("F", extent S), ("T", lanes), ("bits", digits), ("ticks", spanSize S),
    ("K", width S), ("N", degree S), ("n", .mul (Slots.n S) (.pow2 logH)),
    ("lgF", .add (Slots.lgF S) logH), ("lgT", .add 3 (.mul 2 logH))]
  buffers := scratchBuffers
  algorithms := [⟨"Pointwise", ["PX","PY","U"], ["PZ"], points⟩]

def allocation (S : ℕ) : Size :=
  Size.sum ((circuit S).buffers.map fun b =>
    (circuit S).resolve (.mul b.length b.width))

set_option maxRecDepth 30000
set_option maxHeartbeats 2400000

theorem circuit_valid (S : ℕ) : (circuit S).Valid := by
  run_tac
    (← Lean.Elab.Tactic.getMainGoal).assign (← Lean.Meta.mkEqRefl (Lean.toExpr ([] : List String)))

theorem points_order (S : ℕ) : (points.work (circuit S)).order = some ⟨4,2⟩ := by
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (← Lean.Meta.mkEqRefl (← g.getType).appArg!)

theorem alloc_order (S : ℕ) : (allocation S).order = some ⟨3,2⟩ := by
  run_tac
    let g ← Lean.Elab.Tactic.getMainGoal
    g.assign (← Lean.Meta.mkEqRefl (← g.getType).appArg!)

theorem work_theta (S : ℕ) : IsTheta (points.work (circuit S)).evalK ⟨4,2⟩ :=
  Size.order_sound (points_order S)

theorem alloc_theta (S : ℕ) : IsTheta (allocation S).evalK ⟨3,2⟩ :=
  Size.order_sound (alloc_order S)

/-! ## Exact bounds, including the smallest index

Rotation permutes antipodal pairs. At most one member of a pair receives
a nonzero term at a time, and only the first B chunks are nonempty.
This saves a factor of two in each pass and another at the outer fold.
-/

variable {D : Dims} {p a q : Plan} {κ S : ℕ} {e : Env} {s t u : Bank D}

theorem paired {m c : ℕ} (x : Vec (ZMod m))
    (hx : ∀ i < p.B * p.m, zabs (x i) ≤ c) {k : ℕ} (hk : k < p.T)
    (j i : ℕ) (hi : i < p.M) :
    let v := horner p false (chunk p x) k j
    zabs (v i) + zabs (v (p.M+i)) ≤ c * min j p.B := by
  induction j generalizing i with
  | zero => simp [horner, zabs_zero]
  | succ j ih =>
    let v := horner p false (chunk p x) k j
    let w := fun i => v i + chunk p x j i
    have atPair (t : ℕ) (ht : t < p.M) :
        zabs (w t) + zabs (w (p.M+t)) ≤ c * min (j+1) p.B := by
      have hM : p.M = 2 * p.m := rfl
      have high : chunk p x j (p.M+t) = 0 := by rw [chunk, ite_eq_right (by omega)]
      have prev : zabs (v t) + zabs (v (p.M+t)) ≤ c * min j p.B := ih t ht
      unfold w
      rw [high, add_zero]
      by_cases h : j < p.B
      · rw [min_eq_left h.le] at prev
        rw [min_eq_left h, Nat.mul_succ]
        have := altChunk_bound p x hx j t
        have := zabs_add_le (v t) (chunk p x j t)
        omega
      · rw [show chunk p x j t = 0 by rw [chunk, ite_eq_right (by omega)], add_zero,
          show min (j+1) p.B = min j p.B by omega]
        exact prev
    have hs := p.shift_lt hk
    have hP : p.P = 2*p.M := rfl
    change zabs (rotate p false k w i) + zabs (rotate p false k w (p.M+i)) ≤ _
    simp only [rotate, Bool.false_eq_true, ite_false, right]
    have both (r s : ℕ) (h : (r < p.M ∧ s = p.M+r) ∨ (s < p.M ∧ r = p.M+s)) :
        zabs (w r) + zabs (w s) ≤ c * min (j+1) p.B := by
      rcases h with ⟨hr,rfl⟩|⟨hs',rfl⟩
      · exact atPair r hr
      · rw [add_comm]; exact atPair s hs'
    apply both
    split_ifs <;> omega

theorem forward_bound {m c : ℕ} (x : Vec (ZMod m))
    (hx : ∀ i < p.B * p.m, zabs (x i) ≤ c) (k i : ℕ) :
    zabs (forward p x k i) ≤ c * p.B := by
  suffices h : ∀ j t, zabs (horner p false (chunk p x) k j t) ≤ c * min j p.B from
    (h p.T i).trans (Nat.mul_le_mul_left _ (min_le_right _ _))
  intro j
  induction j with
  | zero => simp [horner, zabs_zero]
  | succ j ih =>
    intro t
    obtain ⟨r, hr⟩ := altRotate_at p false k
      (fun i => horner p false (chunk p x) k j i + chunk p x j i) t
    rw [horner, hr]
    by_cases h : j < p.B
    · rw [min_eq_left h, Nat.mul_succ]
      exact (zabs_add_le _ _).trans (Nat.add_le_add
        ((ih r).trans (by rw [min_eq_left h.le])) (altChunk_bound p x hx j r))
    · rw [show chunk p x j r = 0 by rw [chunk, ite_eq_right (by omega)], add_zero,
        show min (j+1) p.B = min j p.B by omega]
      exact ih r

theorem short_input (hn : p.M = a.B * a.m) (x : Mem D)
    (hx : ∀ i < p.B*p.m, zabs (x i) ≤ 16) {j : ℕ} (hj : j < p.T) (k i : ℕ) :
    zabs (forward a (diff p (forward p x j)) k i) ≤ 16 * p.B * a.B := by
  apply forward_bound
  intro t ht
  rw [← hn] at ht
  rw [diff, sub_eq_add_neg]
  apply (zabs_add_le _ _).trans
  rw [zabs_neg]
  exact (paired x hx hj p.T t ht).trans (Nat.mul_le_mul_left _ (min_le_right _ _))

theorem fast_fits (S κ : ℕ) : (fastPlan S κ).T < (dims S κ).K := by
  rw [lane_ratio, clock_size]
  have h : factor κ ≤ 2 * (Nat.clog 2 (κ+1) + 1) := altPow_clog _
  have hl : Nat.clog 2 (κ+1) ≤ κ := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  have h1 : 8 * factor κ < 8 * unit S κ := by
    have h2 := Nat.mul_le_mul_right (κ+1) (show 16 ≤ addr S + 16 by omega)
    unfold unit
    omega
  have h2 : factor κ ≤ logUnit S κ := by unfold logUnit; omega
  change _ < 8 * (unit S κ * logUnit S κ)
  rw [← mul_assoc]
  exact Nat.mul_lt_mul_of_lt_of_le h1 h2 (by unfold logUnit; omega)

theorem equal_scans (he : q.P = a.P) (ht : q.T ≤ a.T) (hk : a.T < D.K)
    (x y : Mem D) (hx : ∀ i < a.P, zabs (x i) < bias q.T) (c : ℕ) :
    scan D q x y c = scan D a x y c := by
  have h : bias q.T ≤ bias a.T :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right ht _)
  rw [scan_raw q (ht.trans_lt hk) _ _ (by rwa [he]),
    scan_raw a hk _ _ (fun i hi => (hx i hi).trans_le h)]
  unfold raw
  rw [he]

/-- The digit clock and the transform geometry share the same tape layout. -/
structure Timing (p q : Plan) (e : Env) : Prop where
  period : q.P = p.P
  le : q.T ≤ p.T
  bits : e "bits" = q.T
  ticks : e "ticks" = span q

theorem Timing.subspan (h : Timing p q e) : span q ≤ span p := by
  rw [span, h.period]
  exact Nat.mul_le_mul_left _ h.le

theorem Timing.slot (h : Timing p q e) (j : ℕ) : Timing p q (bindVar e "slot" j) :=
  ⟨h.period,h.le,by simp [bindVar,h.bits],by simp [bindVar,h.ticks]⟩

theorem timing (S κ : ℕ) (hS : 0 < S) :
    Timing (fastPlan S κ) (clockPlan S κ) ((circuit S).sizeEnv κ) := by
  refine ⟨same_period S κ, ?_, ?_, ?_⟩
  · rw [lane_ratio]
    exact Nat.le_mul_of_pos_right _ (Nat.two_pow_pos _)
  · change 2^(3 + ht κ) = _
    rw [clock_size, pow_add]
    rfl
  · exact exact_ticks hS κ

/-! ## Initializing the two clocks

Adapted from RunStripeStart. The proof tracks H only through F + bits.
R and Q still use the full T for their boundary stripes.
-/
structure ReadyGrid (p q : Plan) (s t : Bank D) : Prop where
  frame : Preserves s t ["O","B","H","R","Q","V","L","A"]
  zero : t "O" 0 = 0
  pulse : ∀ j < span p + q.T, t "H" j = if j % q.T = 0 then 1 else 0
  queue : ∀ j < span p + p.T, t "Q" j =
    if j < span p then s "X" j + (bias q.T : ZMod D.q) else 0
  live : ∀ j < p.T, t "L" j = t "Q" j
  leading : ∀ j < p.T, t "R" j = 0
  right : ∀ j < 2 * span p, t "R" (p.T+j) = if j < span p then s "Y" j else 0
  scale : ∀ j < 2 * span p, t "V" j = if j < span p then s "Y" j else 0
  acc : ∀ j < 2 * span p, t "A" j = 0

namespace BootProof

private theorem scalarFits {b : String} (hb : b ∈ localNames) :
    FitsRef D κ p e (ptr b) := by
  have h := span_pos p
  change 0 + 1 ≤ cap D p b ∧ 0 < 1
  rw [cap_local hb]
  omega

private theorem doubleLoop (hp : Params D p e) (tim : Timing p q e) (hs : s "B" 0 = 1) :
    ∃ t, Runs D κ p e (.loop "b0" "bits" (add (ptr "B") (ptr "B") (ptr "B"))) s t ∧
      Preserves s t ["B"] ∧ t "B" 0 = 2 ^ q.T := by
  refine Runs.loop_inv (I := fun j v => Preserves s v ["B"] ∧ v "B" 0 = 2 ^ j)
    (n := q.T) tim.bits ⟨fun _ _ => rfl, by simpa using hs⟩ ?_
  rintro j _ v ⟨frame, val⟩
  have hf : FitsRef D κ p (bindVar e "b0" j) (ptr "B") := scalarFits (by decide)
  refine ⟨_, Runs.add (hp.bind "b0" j (by decide)).k hf hf hf, ?_, ?_⟩
  · intro b hb
    simp at hb
    change put v "B" 0 _ b = s b
    simp [put, hb, frame b (by simpa using hb)]
  · change put v "B" 0 (v "B" 0 + v "B" 0) "B" 0 = _
    simp [put, val, pow_succ, mul_two]

private theorem halfBias (D : Dims) (q : Plan) :
    (2 : ZMod D.q) ^ (D.K - 1) * 2 ^ q.T = (bias q.T : ZMod D.q) := by
  have h : (2 : ZMod D.q) ^ q.T = 2 * 2 ^ (q.T - 1) := by
    rw [← pow_succ', Nat.sub_add_cancel q.T_pos]
  rw [h, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel D.K_pos, altTwo_pow_K, one_mul]
  simp [bias]

private def scalars : List Node := [
  sub (ptr "O") (ptr "U") (ptr "U"),
  .copy (ptr "B") (ptr "U") 1,
  .loop "b0" "bits" (add (ptr "B") (ptr "B") (ptr "B")),
  half (ptr "B") (ptr "B")]

private theorem stageScalars (hp : Params D p e) (tim : Timing p q e) (hu : s "U" 0 = 1) :
    ∃ t, Runs D κ p e (.seq scalars) s t ∧
      Preserves s t ["O","B"] ∧ t "O" 0 = 0 ∧ t "B" 0 = (bias q.T : ZMod D.q) := by
  have u : FitsRef D κ p e (ptr "U") := scalarFits (by decide)
  have o : FitsRef D κ p e (ptr "O") := scalarFits (by decide)
  have b : FitsRef D κ p e (ptr "B") := scalarFits (by decide)
  let v := put s "O" 0 0
  let w := put v "B" 0 1
  have r₁ : Runs D κ p e (sub (ptr "O") (ptr "U") (ptr "U")) s v := by
    have r := Runs.sub (s := s) hp.k o u u
    rw [sub_self] at r
    exact r
  have r₂ : Runs D κ p e (.copy (ptr "B") (ptr "U") 1) v w := by
    have h : get v κ e (ptr "U") = 1 := by
      change v "U" 0 = 1
      simp [v, put, hu]
    have r := Runs.copy_one (s := v) b u
    rw [h] at r
    exact r
  obtain ⟨a, r₃, fr, ha⟩ := doubleLoop (κ := κ) (s := w) hp tim (by simp [w, put])
  have r₄ := Runs.half (s := a) hp.k b b
  change Runs D κ p e _ a (put a "B" 0 ((2 : ZMod D.q) ^ (D.K - 1) * a "B" 0)) at r₄
  rw [ha, halfBias] at r₄
  refine ⟨_, Runs.cons r₁ (.cons r₂ (.cons r₃ (.cons r₄ .nil))), ?_, ?_, ?_⟩
  · intro x hx
    simp at hx
    simp [put, hx.1, hx.2, fr x (by simp [hx.2]), w, v]
  · simp [put, fr "O" (by decide), w, v]
  · simp [put]

/-- A local cell with its evaluated address and the required capacity check. -/
private structure Loc (D : Dims) (κ : ℕ) (p : Plan) (e : Env) (r : Ref) (j : ℕ) : Prop where
  idx : r.idx.eval κ e = j
  fits : FitsRef D κ p e r

private theorem atPtr {b : String} (hb : b ∈ localNames) :
    Loc D κ p e (ptr b) 0 := ⟨rfl, scalarFits hb⟩

private theorem atCell {b : String} {base : Size} {j i : ℕ}
    (hb : b ∈ localNames) (h : base.eval κ (bindVar e "c" j) + j = i) (hi : i < 3 * span p) :
    Loc D κ p (bindVar e "c" j) (cell b "c" base) i := by
  have hx : (cell b "c" base).idx.eval κ (bindVar e "c" j) = i := by
    simpa [cell, Index.eval, bindVar, Size.eval] using h
  exact ⟨hx, by rw [FitsRef, hx, show (cell b "c" base).buf = b from rfl,
    cap_local hb]; omega⟩

private theorem move {z x : Ref} {i j : ℕ} {a : ZMod D.q}
    (hz : Loc D κ p e z i) (hx : Loc D κ p e x j) (ha : s x.buf j = a) :
    Runs D κ p e (.copy z x 1) s (put s z.buf i a) := by
  have r := Runs.copy_one (s := s) hz.fits hx.fits
  unfold set get at r
  rw [hz.idx, hx.idx, ha] at r
  exact r

private def clearBody : Node := .seq [
  .copy (cell "H") (ptr "O") 1,
  .copy (cell "R") (ptr "O") 1,
  .copy (cell "Q" "c" "F") (ptr "O") 1]

private structure Cleared (p : Plan) (s : Bank D) (n : ℕ) (v : Bank D) : Prop where
  frame : Preserves s v ["H","R","Q"]
  lowH : ∀ i < n, v "H" i = 0
  lowR : ∀ i < n, v "R" i = 0
  highQ : ∀ i < n, v "Q" (span p + i) = 0

private theorem clearStep (hp : Params D p e) (ho : s "O" 0 = 0)
    (j : ℕ) (hj : j < p.T) (v : Bank D) (hv : Cleared p s j v) :
    ∃ w, Runs D κ p (bindVar e "c" j) clearBody v w ∧ Cleared p s (j+1) w := by
  have ht := T_le_span p
  have hO : Loc D κ p (bindVar e "c" j) (ptr "O") 0 := atPtr (by decide)
  have hH : Loc D κ p (bindVar e "c" j) (cell "H") j :=
    atCell (by decide) (Nat.zero_add _) (by omega)
  have hR : Loc D κ p (bindVar e "c" j) (cell "R") j :=
    atCell (by decide) (Nat.zero_add _) (by omega)
  have hQ : Loc D κ p (bindVar e "c" j) (cell "Q" "c" "F") (span p + j) :=
    atCell (by decide) (congrArg (· + j) hp.f) (by omega)
  have vo : v "O" 0 = 0 := by rw [hv.frame "O" (by decide), ho]
  refine ⟨_, Runs.cons (move hH hO vo) (.cons (move hR hO (a := 0) ?_)
    (.cons (move hQ hO (a := 0) ?_) .nil)), ?_⟩
  · simp [ptr, cell, put, vo]
  · simp [ptr, cell, put, vo]
  constructor
  · intro b hb
    have fr := hv.frame b hb
    simp at hb
    simp [cell, put, hb.1, hb.2.1, hb.2.2, fr]
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
    · simp [cell, put, h.ne, hv.lowH i h]
    · simp [cell, put]
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
    · simp [cell, put, h.ne, hv.lowR i h]
    · simp [cell, put]
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
    · simp [cell, put, h.ne, hv.highQ i h]
    · simp [cell, put]

private theorem clearLoop (hp : Params D p e) (ho : s "O" 0 = 0) :
    ∃ t, Runs D κ p e (.loop "c" "T" clearBody) s t ∧ Cleared p s p.T t := by
  refine Runs.loop_inv (I := Cleared p s) (n := p.T) hp.t ?_ (clearStep hp ho)
  exact ⟨fun _ _ => rfl, by simp, by simp, by simp⟩

private def fillBody : Node := .seq [
  .copy (cell "H" "c" "bits") (cell "H") 1,
  add (cell "Q") (cell "X") (ptr "B"),
  .copy (cell "R" "c" "T") (cell "Y") 1,
  .copy (cell "R" "c" (.add "T" "F")) (ptr "O") 1,
  .copy (cell "V") (cell "Y") 1,
  .copy (cell "V" "c" "F") (ptr "O") 1]

private theorem addBias {j : ℕ} {x b : ZMod D.q} (hp : Params D p e)
    (hq : Loc D κ p e (cell "Q") j) (hx : Loc D κ p e (cell "X") j)
    (vx : s "X" j = x) (vb : s "B" 0 = b) :
    Runs D κ p e (add (cell "Q") (cell "X") (ptr "B")) s (put s "Q" j (x + b)) := by
  have r := Runs.add (s := s) hp.k hq.fits hx.fits
    (scalarFits (b := "B") (by decide))
  unfold set get at r
  rw [hq.idx, hx.idx] at r
  subst x b
  exact r

/-- Reads after a single iteration, with offsets grouped by destination bank. -/
private structure Writes (p q : Plan) (v : Bank D) (j : ℕ) (w : Bank D) : Prop where
  frame : Preserves v w ["H","Q","R","V"]
  train : w "H" = Function.update (v "H") (q.T + j) (v "H" j)
  queue : w "Q" = Function.update (v "Q") j (v "X" j + v "B" 0)
  right : w "R" = Function.update (Function.update (v "R") (p.T + j) (v "Y" j))
    (p.T + span p + j) 0
  scale : w "V" = Function.update (Function.update (v "V") j (v "Y" j)) (span p + j) 0

private theorem writeStep (hp : Params D p e) (tim : Timing p q e) (j : ℕ) (hj : j < span p)
    (v : Bank D) (vo : v "O" 0 = 0) :
    ∃ w, Runs D κ p (bindVar e "c" j) fillBody v w ∧ Writes p q v j w := by
  have ht := T_le_span p
  let f := bindVar e "c" j
  have hO : Loc D κ p f (ptr "O") 0 := atPtr (by decide)
  have plain (b : String) (hb : b ∈ localNames) : Loc D κ p f (cell b) j :=
    atCell hb (Nat.zero_add _) (by omega)
  have offset (b : String) (hb : b ∈ localNames) :
      Loc D κ p f (cell b "c" "T") (p.T + j) :=
    atCell hb (congrArg (· + j) hp.t) (by omega)
  have hR : Loc D κ p f (cell "R" "c" (.add "T" "F")) (p.T + span p + j) :=
    atCell (by decide) (congrArg (· + j) (congrArg₂ Nat.add hp.t hp.f)) (by omega)
  have hV : Loc D κ p f (cell "V" "c" "F") (span p + j) :=
    atCell (by decide) (congrArg (· + j) hp.f) (by omega)
  have hH : Loc D κ p f (cell "H" "c" "bits") (q.T + j) :=
    atCell (by decide) (congrArg (· + j) tim.bits) (by have := tim.le; omega)
  have hY := plain "Y" (by decide)
  refine ⟨_, Runs.cons (move hH (plain "H" (by decide)) rfl)
    (.cons (addBias (hp.bind "c" j (by decide)) (plain "Q" (by decide))
      (plain "X" (by decide)) (x := v "X" j) (b := v "B" 0) ?_ ?_)
    (.cons (move (offset "R" (by decide)) hY (a := v "Y" j) ?_)
    (.cons (move hR hO (a := 0) ?_)
    (.cons (move (plain "V" (by decide)) hY (a := v "Y" j) ?_)
    (.cons (move hV hO (a := 0) ?_) .nil))))), ?_⟩
  · simp [cell, put]
  · simp [cell, put]
  · simp [cell, put]
  · simp [cell, ptr, put, vo]
  · simp [cell, put]
  · simp [cell, ptr, put, vo]
  constructor
  · intro b hb
    simp at hb
    simp [cell, put, hb.1, hb.2.1, hb.2.2.1, hb.2.2.2]
  all_goals simp [cell, put]

/-- The first T pulse entries and the Q and R boundary ranges are established
before the loop. Every iteration extends the pulse by one and stages one pair. -/
private structure Filling (p q : Plan) (s : Bank D) (n : ℕ) (v : Bank D) : Prop where
  frame : Preserves s v ["O","B","H","R","Q","V"]
  zero : v "O" 0 = 0
  biasB : v "B" 0 = (bias q.T : ZMod D.q)
  train : ∀ i < q.T + n, v "H" i = if i % q.T = 0 then 1 else 0
  tailQ : ∀ i < p.T, v "Q" (span p + i) = 0
  leadR : ∀ i < p.T, v "R" i = 0
  staged : ∀ i < n, v "Q" i = s "X" i + (bias q.T : ZMod D.q) ∧
    v "R" (p.T + i) = s "Y" i ∧ v "R" (p.T + span p + i) = 0 ∧
    v "V" i = s "Y" i ∧ v "V" (span p + i) = 0

private theorem extend {j : ℕ} {v w : Bank D} (hj : j < span p)
    (hv : Filling p q s j v) (hw : Writes p q v j w) : Filling p q s (j+1) w := by
  have ht := q.T_pos
  constructor
  · intro b hb
    rw [hw.frame b (by simp at hb; simp [hb]), hv.frame b hb]
  · rw [hw.frame "O" (by decide), hv.zero]
  · rw [hw.frame "B" (by decide), hv.biasB]
  · intro i hi
    rw [hw.train]
    by_cases h : i = q.T + j
    · subst i
      rw [Function.update_self, hv.train j (by omega), Nat.add_mod_left]
    · rw [Function.update_of_ne h, hv.train i (by omega)]
  · intro i hi
    rw [hw.queue, Function.update_of_ne (by omega : span p + i ≠ j), hv.tailQ i hi]
  · intro i hi
    rw [hw.right, Function.update_of_ne (by omega : i ≠ p.T + span p + j),
      Function.update_of_ne (by omega : i ≠ p.T + j), hv.leadR i hi]
  · intro i hi
    rw [hw.queue, hw.right, hw.scale]
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
    · rw [Function.update_of_ne h.ne,
        Function.update_of_ne (by omega : p.T + i ≠ p.T + span p + j),
        Function.update_of_ne (by omega : p.T + i ≠ p.T + j),
        Function.update_of_ne (by omega : p.T + span p + i ≠ p.T + span p + j),
        Function.update_of_ne (by omega : p.T + span p + i ≠ p.T + j),
        Function.update_of_ne (by omega : i ≠ span p + j),
        Function.update_of_ne (by omega : span p + i ≠ span p + j),
        Function.update_of_ne (by omega : span p + i ≠ j)]
      simpa [h.ne] using hv.staged i h
    · rw [Function.update_of_ne (by omega : p.T + i ≠ p.T + span p + i),
        Function.update_of_ne (by omega : i ≠ span p + i)]
      simp [hv.frame "X" (by decide), hv.frame "Y" (by decide), hv.biasB]

private def beforeFill : List Node :=
  scalars ++ [.loop "c" "T" clearBody, .copy (ptr "H") (ptr "U") 1]

private theorem seed (hp : Params D p e) (tim : Timing p q e) (hu : s "U" 0 = 1) :
    ∃ v, Runs D κ p e (.seq beforeFill) s v ∧ Filling p q s 0 v := by
  obtain ⟨a, ra, fa, ao, ab⟩ := stageScalars (κ := κ) hp tim hu
  obtain ⟨c, rc, hc⟩ := clearLoop (κ := κ) hp ao
  have cu : c "U" 0 = 1 := by
    rw [hc.frame "U" (by decide), fa "U" (by decide), hu]
  have rh : Runs D κ p e (.copy (ptr "H") (ptr "U") 1) c (put c "H" 0 1) :=
    move (atPtr (by decide)) (atPtr (by decide)) cu
  refine ⟨_, Runs.append ra (.cons rc (.cons rh .nil)), ?_⟩
  constructor
  · intro b hb
    have fc := hc.frame b (by simp at hb; simp [hb])
    have fs := fa b (by simp at hb; simp [hb])
    simp at hb
    simp [put, hb, fc, fs]
  · simp [put, hc.frame "O" (by decide), ao]
  · simp [put, hc.frame "B" (by decide), ab]
  · intro i hi
    have h : i < q.T := by omega
    by_cases hz : i = 0
    · subst i
      simp [put]
    · simp [put, hz, Nat.mod_eq_of_lt h, hc.lowH i (h.trans_le tim.le)]
  · simpa [put] using hc.highQ
  · simpa [put] using hc.lowR
  · simp

private theorem fillLoop (hp : Params D p e) (tim : Timing p q e) {a : Bank D} (ha : Filling p q s 0 a) :
    ∃ v, Runs D κ p e (.loop "c" "F" fillBody) a v ∧ Filling p q s (span p) v := by
  refine Runs.loop_inv (I := Filling p q s) (n := span p) hp.f ha ?_
  intro j hj v hv
  obtain ⟨w, r, hw⟩ := writeStep (κ := κ) hp tim j hj v hv.zero
  exact ⟨w, r, extend hj hv hw⟩

private theorem copyLive (hp : Params D p e) (s : Bank D) :
    ∃ t, Runs D κ p e (.copy (ptr "L") (ptr "Q") "T") s t ∧
    Preserves s t ["L"] ∧ ∀ i < p.T, t "L" i = s "Q" i := by
  have fits (b : String) (hb : b ∈ localNames) : FitsRef D κ p e (ptr b) p.T := by
    change 0 + p.T ≤ cap D p b ∧ 0 < p.T
    rw [cap_local hb]
    have := T_le_span p
    have := p.T_pos
    omega
  refine ⟨_, Runs.copy (n := p.T) hp.t (fits "L" (by decide)) (fits "Q" (by decide)), ?_, ?_⟩
  · intro b hb
    simp at hb
    simp [writeRange, ptr, hb]
  · intro i hi
    change writeRange s "L" 0 p.T (fun j => s "Q" (0+j)) "L" i = s "Q" i
    simp [writeRange, hi]

private theorem clearAcc (hp : Params D p e) (ho : s "O" 0 = 0) :
    ∃ t, Runs D κ p e (.loop "c" (.mul 2 "F") (.copy (cell "A") (ptr "O") 1)) s t ∧
    Preserves s t ["A"] ∧ ∀ i < 2 * span p, t "A" i = 0 := by
  refine Runs.loop_inv (I := fun n v => Preserves s v ["A"] ∧ ∀ i < n, v "A" i = 0)
    (n := 2 * span p) (congrArg (2 * ·) hp.f) ⟨fun _ _ => rfl, by simp⟩ ?_
  rintro j hj v ⟨fr, hv⟩
  have hA : Loc D κ p (bindVar e "c" j) (cell "A") j :=
    atCell (by decide) (Nat.zero_add _) (by omega)
  have vo : v "O" 0 = 0 := by rw [fr "O" (by decide), ho]
  refine ⟨_, move hA (atPtr (b := "O") (by decide)) vo, ?_, ?_⟩
  · intro b hb
    have h := fr b hb
    simp at hb
    simp [cell, put, hb, h]
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h|rfl
    · simp [cell, put, h.ne, hv i h]
    · simp [cell, put]

private theorem paddedRead {α : Type} [Zero α] {n m : ℕ} {v f : ℕ → α}
    (low : ∀ i < n, v i = f i) (high : ∀ i < m, v (n+i) = 0) :
    ∀ i < n + m, v i = if i < n then f i else 0 := by
  intro i hi
  split
  · exact low i ‹_›
  · have h := high (i-n) (by omega)
    rw [Nat.add_sub_of_le (by omega : n ≤ i)] at h
    exact h

private theorem finish {v l t : Bank D} (hv : Filling p q s (span p) v)
    (fl : Preserves v l ["L"]) (live : ∀ i < p.T, l "L" i = v "Q" i)
    (fa : Preserves l t ["A"]) (acc : ∀ i < 2 * span p, t "A" i = 0) :
    ReadyGrid p q s t := by
  constructor
  · intro b hb
    simp at hb
    rw [fa b (by simp [hb]), fl b (by simp [hb]), hv.frame b (by simp [hb])]
  · rw [fa "O" (by decide), fl "O" (by decide), hv.zero]
  · rw [fa "H" (by decide), fl "H" (by decide), Nat.add_comm (span p)]
    exact hv.train
  · rw [fa "Q" (by decide), fl "Q" (by decide)]
    exact paddedRead (fun i hi => (hv.staged i hi).1) hv.tailQ
  · rw [fa "L" (by decide), fa "Q" (by decide), fl "Q" (by decide)]
    exact live
  · rw [fa "R" (by decide), fl "R" (by decide)]
    exact hv.leadR
  · rw [fa "R" (by decide), fl "R" (by decide), two_mul]
    refine paddedRead (v := fun i => v "R" (p.T + i)) (fun i hi => (hv.staged i hi).2.1) ?_
    intro i hi
    simpa only [Nat.add_assoc] using (hv.staged i hi).2.2.1
  · rw [fa "V" (by decide), fl "V" (by decide), two_mul]
    exact paddedRead (fun i hi => (hv.staged i hi).2.2.2.1)
      (fun i hi => (hv.staged i hi).2.2.2.2)
  · exact acc

end BootProof

open BootProof in
/-- Execute the exact startup sequence from any bank with a unit at U[0]. -/
theorem run_boot (hp : Params D p e) (tim : Timing p q e) (hu : s "U" 0 = 1) :
    ∃ t, Runs D κ p e boot s t ∧ ReadyGrid p q s t := by
  obtain ⟨a, ra, ha⟩ := seed (κ := κ) hp tim hu
  obtain ⟨v, rv, hv⟩ := fillLoop (κ := κ) hp tim ha
  obtain ⟨l, rl, fl, live⟩ := copyLive (κ := κ) hp v
  have lo : l "O" 0 = 0 := by rw [fl "O" (by decide), hv.zero]
  obtain ⟨t, rt, fa, acc⟩ := clearAcc (κ := κ) hp lo
  exact ⟨t, Runs.append ra (.cons rv (.cons rl (.cons rt .nil))), finish hv fl live fa acc⟩

/-! ## Reusing the lane update with a shorter pulse train

Adapted from RunStripeLanes. The addresses are indexed by p while q
governs scalar state, digit extraction and termination.
-/

structure Active (p q : Plan) (s t : Bank D) (x y : Rows D) (r : ℕ) : Prop where
  frame : Preserves s t gridNames
  zero : t "O" 0 = 0
  pulses : ∀ j < span p + q.T, t "H" j = if j % q.T = 0 then 1 else 0
  left : ∀ f < p.T, (t "L" f).val = (lane q x y r f).live
  todo : ∀ f < p.T, ∀ i ≤ p.P, (t "Q" (i*p.T+f)).val = (lane q x y r f).queue i
  pad : ∀ f < p.T, t "R" f = 0
  base : ∀ f < p.T, ∀ i < 2*p.P, t "R" (p.T+(i*p.T+f)) = (lane q x y r f).base i
  pow : ∀ f < p.T, ∀ i < 2*p.P, t "V" (i*p.T+f) = (lane q x y r f).scale i
  sum : ∀ f < p.T, ∀ i < 2*p.P, t "A" (i*p.T+f) = (lane q x y r f).acc i

variable {x y : Rows D} {r : ℕ}

theorem stage (he : q.P = p.P) (hx : Holds p s "X" x) (hy : Holds p s "Y" y)
    (h : ReadyGrid p q s t) : Active p q s t x y 0 := by
  have hQ : ∀ f < p.T, ∀ i ≤ p.P, (t "Q" (i*p.T+f)).val = encode D q (x f) i := by
    intro f hf i hi
    have hb : i*p.T+f < span p + p.T := by
      have := Nat.mul_le_mul_right p.T hi
      unfold span
      omega
    rw [h.queue _ hb, encode, he]
    simp only [stripe_test hf]
    by_cases hh : i < p.P
    · rw [ite_eq_left hh, ite_eq_left hh, hx f hf _ hh]
    · simp [hh]
  have hY : ∀ f < p.T, ∀ i < 2*p.P,
      (if i*p.T+f < span p then s "Y" (i*p.T+f) else 0) = shifted q (y f) 0 i := by
    intro f hf i _
    simp only [stripe_test hf, shifted, he]
    simp only [Nat.zero_le, true_and, Nat.sub_zero]
    by_cases hi : i < p.P
    · rw [ite_eq_left hi, ite_eq_left hi, hy f hf _ hi]
    · simp [hi]
  refine ⟨?_, h.zero, h.pulse, ?_, ?_, h.leading, ?_, ?_, ?_⟩
  · intro b hb
    apply h.frame
    simp [gridNames] at hb
    simp_all only [List.mem_cons, List.not_mem_nil, not_false_eq_true, not_or,
      and_true]
  · intro f hf
    rw [h.live _ hf]
    simpa [lane, laneRun, snapshot] using hQ f hf 0 (Nat.zero_le _)
  · intro f hf i hi
    simpa [lane, laneRun, snapshot] using hQ f hf i hi
  · intro f hf i hi
    rw [h.right _ (stripe_range hf hi)]
    exact hY f hf i hi
  · intro f hf i hi
    rw [h.scale _ (stripe_range hf hi)]
    simpa [lane, laneRun, snapshot] using hY f hf i hi
  · intro f hf i hi
    rw [h.acc _ (stripe_range hf hi)]
    simp [lane, laneRun, snapshot]

theorem after_live (h : Active p q s t x y r) (hl : Loaded p e t u)
    (hz : marker e t = if (r+1) % q.T = 0 then 1 else 0) {f : ℕ} (hf : f < p.T) :
    (u "L" f).val = (lane q x y (r+1) f).live := by
  rw [hl.live f hf, hz, lane_more, advance]
  by_cases hc : (r+1) % q.T = 0
  · simp only [hc, ite_true, decide_true, ite_eq_right (unit_ne_zero D)]
    simpa only [one_mul] using h.todo f hf 1 p.P_pos
  · simp only [hc, ite_false, decide_false, ite_true, Bool.false_eq_true]
    rw [ZMod.val_natCast_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) (ZMod.val_lt _)),
      h.left f hf]

theorem after_queue (he : q.P = p.P) (h : Active p q s t x y r) (hl : Loaded p e t u)
    (hz : marker e t = if (r+1) % q.T = 0 then 1 else 0) {f : ℕ} (hf : f < p.T)
    {i : ℕ} (hi : i ≤ p.P) :
    (u "Q" (i*p.T+f)).val = (lane q x y (r+1) f).queue i := by
  rcases hi.eq_or_lt with hi | hi
  · subst i
    rw [hl.tail _ (Nat.le_add_right _ _), h.todo f hf _ le_rfl, lane_tail _ _ _ _ _ _ he.le,
      lane_tail _ _ _ _ _ _ he.le]
  rw [hl.queue _ (stripe_lt hi hf), hz, lane_more, advance]
  by_cases hc : (r+1) % q.T = 0
  · simp only [hc, ite_true, decide_true, ite_eq_right (unit_ne_zero D)]
    rw [show p.T + (i*p.T+f) = (i+1)*p.T+f by ring]
    exact h.todo f hf _ hi
  · simp only [hc, ite_false, decide_false, ite_true, Bool.false_eq_true]
    exact h.todo f hf _ hi.le

theorem after_base (h : Active p q s t x y r) {f : ℕ} (hf : f < p.T) {i : ℕ} (hi : i < 2*p.P) :
    t "R" (i*p.T+f) = push (D := D) (lane q x y r f).base i := by
  cases i with
  | zero => simpa [push] using h.pad f hf
  | succ i =>
    rw [show (i+1)*p.T+f = p.T+(i*p.T+f) by ring]
    exact h.base f hf i (by omega)

set_option maxHeartbeats 900000 in
theorem after_tick (heq : q.P = p.P) (h : Active p q s t x y r) (hl : Loaded p e t u)
    (hz : marker e t = if (r+1) % q.T = 0 then 1 else 0)
    {w : Bank D} (hw : Foldup p e u w) : Active p q s w x y (r+1) := by
  have he : marker e u = if (r+1) % q.T = 0 then 1 else 0 := by
    rw [marker, hl.frame "H" (by decide)]
    exact hz
  have kept : ∀ b, b ∉ ["L","Dg","Q"] → u b = t b := hl.frame
  have kr := kept "R" (by decide)
  have kv := kept "V" (by decide)
  refine ⟨?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro b hb
    have key : b ∉ ["Dg","digitBit","V","A","J","R"] ∧ b ∉ ["L","Dg","Q"] := by
      simp [gridNames] at hb
      simp only [List.mem_cons, List.not_mem_nil, not_or, not_false_eq_true, and_true]
      tauto
    rw [hw.frame b key.1, kept b key.2, h.frame b hb]
  · rw [hw.frame "O" (by decide), kept "O" (by decide), h.zero]
  · rw [hw.frame "H" (by decide), kept "H" (by decide)]
    exact h.pulses
  · rw [hw.frame "L" (by decide)]
    exact fun _ hf => after_live h hl hz hf
  · rw [hw.frame "Q" (by decide)]
    exact fun _ hf _ hi => after_queue heq h hl hz hf hi
  · intro f hf
    rw [hw.leading _ hf, kr, h.pad _ hf]
  · intro f hf i hi
    rw [hw.base _ (stripe_range hf hi), he, kr, h.base f hf _ hi, after_base h hf hi,
      lane_more, advance]
    by_cases hc : (r+1) % q.T = 0 <;>
      simp only [hc, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
        ite_eq_right (unit_ne_zero D)]
  · intro f hf i hi
    rw [hw.scale _ (stripe_range hf hi), he, kr, kv, h.pow f hf _ hi, after_base h hf hi,
      lane_more, advance]
    by_cases hc : (r+1) % q.T = 0 <;>
      simp only [hc, decide_true, decide_false, ite_true, ite_false, Bool.false_eq_true,
        ite_eq_right (unit_ne_zero D)]
  · intro f hf i hi
    rw [hw.acc _ (stripe_range hf hi), (flat_coordinates p i hf).2, hl.digit _ hf,
      hz, h.left _ hf, kept "A" (by decide), kv, h.pow _ hf _ hi, h.sum _ hf _ hi,
      lane_more, advance]
    simp

theorem run_ticks (tim : Timing p q e) (a : Params D p e)
    (hi : Active p q s t x y 0) :
    ∃ w, Runs D κ p e (.loop "r" "ticks" Grid.tick) t w ∧ Active p q s w x y (span q) := by
  refine Runs.loop_inv (I := fun r w => Active p q s w x y r) tim.ticks hi ?_
  intro r hr v hv
  have hrp := hr.trans_le tim.subspan
  have b := a.bind "r" r (by decide)
  have hre : bindVar e "r" r "r" = r := by simp [bindVar]
  have hz : marker (bindVar e "r" r) v = if (r+1) % q.T = 0 then 1 else 0 := by
    rw [marker, hre, Nat.add_comm 1, hv.pulses _ (by have := q.T_pos; omega)]
  obtain ⟨l,hl,gl⟩ := load_grid (κ := κ) (s := v) b (hre.symm ▸ hrp)
  have hd : ∀ i < p.T, zabs (l "Dg" i) ≤ 16 := by
    intro i hi
    rw [gl.digit _ hi]
    exact digit_small (by rw [hz]; split <;> simp) _
  obtain ⟨w,hw,gw⟩ := fold_grid (κ := κ) b (hre.symm ▸ hrp) hd
  exact ⟨w, tick_eq ▸ hl.append hw, after_tick tim.period hv gl hz gw⟩


theorem run_kernel (a : Params D p e) (tim : Timing p q e) (unit : s "U" 0 = 1)
    (hx : Holds p s "X" x) (hy : Holds p s "Y" y)
    (hk : p.T < D.K) (hs : ∀ f i, zabs (x f i) < bias q.T) :
    ∃ w, Runs D κ p e kernel s w ∧ Preserves s w ("Z" :: gridNames) ∧ w "O" 0 = 0 ∧
      Holds p w "Z" (fun f i => scan D p (x f) (y f) i + scan D p (x f) (y f) (p.P+i)) := by
  obtain ⟨t,ht,st⟩ := run_boot (κ := κ) a tim unit
  obtain ⟨u,hu,h⟩ := run_ticks (κ := κ) tim a (stage tim.period hx hy st)
  obtain ⟨w,hw,fr,z⟩ := combine_run (κ := κ) a u
  refine ⟨w, Runs.cons ht (Runs.cons hu (Runs.cons hw Runs.nil)), ?_, ?_, ?_⟩
  · intro b hb
    simp only [List.mem_cons, not_or] at hb
    rw [fr _ (by simp [hb.1]), h.frame _ hb.2]
  · rw [fr "O" (by decide), h.zero]
  · intro f hf i hi
    rw [z _ (stripe_lt hi hf), h.sum f hf i (by omega),
      show span p+(i*p.T+f) = (p.P+i)*p.T+f by unfold span; ring,
      h.sum f hf (p.P+i) (by omega)]
    simp only [lane, span, lane_correct, equal_scans tim.period tim.le hk (x f) (y f)
      (fun i _ => hs f i)]

/-! ## Transport through the existing streamed transforms

Use RunStripePoint's preparation and inverse unchanged. Each slot
supplies the bound for its own left input before running the new kernel.
-/

section
variable {x y : Mem D}

theorem run_slot (hp : Params D a e) (tim : Timing a q e)
    (hk : a.T < D.K) (hs : ∀ k i, zabs (forward a (diff p x) k i) < bias q.T) (hf : Fixed a s) (hn : e "n" = p.M)
    (hr : (e "slot"+1)*(2*e "n") ≤ 8*D.N) (hu : s "U" 0 = 1)
    (hx : Has (s "PX") (e "slot" * p.P) p.P x)
    (hy : Has (s "PY") (e "slot" * p.P) p.P y) :
    ∃ t, Runs D κ a e oneSlot s t ∧ Fixed a t ∧ t "U" 0 = 1 ∧
      t "PX" = s "PX" ∧ t "PY" = s "PY" ∧
      Has (t "PZ") (e "slot"*p.P) p.P (slot D p a x y) ∧
      ∀ i < e "slot"*p.P, t "PZ" i = s "PZ" i := by
  obtain ⟨u,ru,fu,hu'⟩ := prepare_run (κ := κ) (dst := "X") hp hf hn (.inl rfl)
    (by decide) hr hx
  obtain ⟨v,rv,fv,hv⟩ := prepare_run (κ := κ) (src := "PY") (dst := "Y") (x := y)
    hp (fu.fixed hf (by decide)) hn (.inr rfl) (by decide) hr
    (by rw [fu _ (by decide)]; exact hy)
  have hxu : Holds a v "X" (forward a (diff p x)) :=
    fun f h i hi => (congrFun (fv "X" (by decide)) _).trans (hu' f h i hi)
  have f := fu.chain fv
  obtain ⟨w,rw',fw,hw,hw'⟩ := run_kernel (κ := κ) hp tim
    (by rw [f _ (by decide),hu]) hxu hv hk hs
  have hf' : Fixed a w := by
    have keep (b : String) (h : b ∈ ["period","mid","block","stride","outside","high","tail"]) :
        w b = s b := (f.chain fw) b ((show ∀ j ∈ ["period","mid","block","stride","outside","high","tail"],
          j ∉ (prepNames "X" ++ prepNames "Y") ++ ("Z" :: gridNames) by decide) b h)
    refine ⟨hw,?_,?_,?_,?_,?_,?_,?_⟩
    · rw [keep _ (by decide),hf.period]
    · rw [keep _ (by decide),hf.mid]
    · rw [keep _ (by decide),hf.block]
    · rw [keep _ (by decide),hf.stride]
    · rw [keep _ (by decide)]; exact hf.outside
    · rw [keep _ (by decide)]; exact hf.high
    · rw [keep _ (by decide)]; exact hf.tail
  obtain ⟨t,rt,ft,ht,ht'⟩ := finish_run (κ := κ) (x := x) (y := y) hp hf' hn hr hw'
  have fall := (f.chain fw).chain ft
  refine ⟨t,.cons ru (.cons rv (.cons rw' (.cons rt .nil))),ft.fixed hf' (by decide),
    ?_,fall _ (by decide),fall _ (by decide),ht,?_⟩
  · rw [fall _ (by decide),hu]
  · intro i hi
    rw [ht' i hi,(f.chain fw) _ (by decide)]

theorem run_points (hp : Params D a e) (tim : Timing a q e) (hk : a.T < D.K)
    (hs : ∀ j < p.T, ∀ k i, zabs (forward a (diff p (forward p x j)) k i) < bias q.T)
    (hn : e "n" = p.M)
    (hc : Slots.count.eval κ e = p.T) (harea : p.T*p.P = 8*D.N)
    (hu : s "U" 0 = 1) (hx : GridHas p (s "PX") 0 (forward p x))
    (hy : GridHas p (s "PY") 0 (forward p y)) :
    ∃ t, Runs D κ a e points s t ∧ GridHas p (t "PZ") 0 (nested D p a x y) := by
  obtain ⟨u,ru,hc'⟩ := run_config (κ := κ) hp hu
  let I := fun (k : ℕ) (v : Bank D) =>
    Fixed a v ∧ v "U" 0 = 1 ∧ v "PX" = s "PX" ∧ v "PY" = s "PY" ∧
      ∀ j < k, Has (v "PZ") (j*p.P) p.P (nested D p a x y j)
  have init : I 0 u := ⟨hc'.fixed,by rw [hc'.frame _ (by decide),hu],
    hc'.frame _ (by decide),hc'.frame _ (by decide),by simp⟩
  have all : ∃ t, Runs D κ a e (.loop "slot" Slots.count oneSlot) u t ∧ I p.T t := by
    refine Runs.loop_inv hc init ?_
    intro j hj v hv
    obtain ⟨hf,hu',hvx,hvy,hold⟩ := hv
    let e' := bindVar e "slot" j
    have hj' : e' "slot" = j := by simp [e',bindVar]
    have hn' : e' "n" = p.M := by simp [e',bindVar,hn]
    have hab : (e' "slot"+1)*(2*e' "n") ≤ 8*D.N := by
      rw [hj',hn',← harea]; exact Nat.mul_le_mul_right p.P hj
    dsimp only [e'] at hj'
    obtain ⟨w,rw',hw,hw',hwx,hwy,hnew,hkeep⟩ :=
      run_slot (κ := κ) (x := forward p x j) (y := forward p y j)
        (hp.bind "slot" j (by decide)) (tim.slot j) hk (hs j hj) hf hn' hab hu'
        (by rw [hj',hvx]; simpa using hx j hj)
        (by rw [hj',hvy]; simpa using hy j hj)
    rw [hj'] at hnew hkeep
    refine ⟨w,rw',hw,hw',hwx.trans hvx,hwy.trans hvy,?_⟩
    intro f h
    rcases Nat.lt_succ_iff.mp h |>.eq_or_lt with hfj|hfj
    · subst f; exact hnew
    intro i hi
    have hlt := Nat.mul_le_mul_right p.P (show f+1 ≤ j from hfj)
    rw [Nat.succ_mul] at hlt
    rw [hkeep _ (by omega)]
    exact hold f hfj i hi
  obtain ⟨t,rt,_,_,_,_,ht⟩ := all
  exact ⟨t,.cons ru (.cons rt .nil),fun j hj => by rw [zero_add]; exact ht j hj⟩

end

/-- Specialize to the chosen degree and the original word width.
No choice of unrelated scheme parameters is required by this component. -/
theorem parameters (hS : 0 < S) (hK : D.K = (dims S κ).K) :
    Params D (fastPlan S κ) ((circuit S).sizeEnv κ) := by
  have hs := span_eq_fast hS κ
  have hn : (circuit S).sizeEnv κ "n" = (outerPlan S κ).M := by
    change 2 ^ (Nat.clog 2 (κ+1) + (addr S + 2)) * 2^ht κ = _
    simp only [outerPlan, Plan.M, Plan.m, Plan.B, ← pow_add, ← pow_succ']
    congr 1
    omega
  have hg : 2 ^ ((circuit S).sizeEnv κ "lgF") = span (fastPlan S κ) := by
    rw [← hs]
    change 2 ^ ((Nat.clog 2 (κ+1) + (addr S + 5)) + ht κ) = _
    rw [pow_add]
    rfl
  refine ⟨hK.symm, hs, ?_, hg, ?_, hn.trans (inner_eq hS κ), ?_⟩
  · change 2 ^ (3 + 2 * ht κ) = _
    rw [Plan.T_eq]
    simp only [fastPlan]
    congr 1
    omega
  · change 3 + 2 * ht κ = 2 + 2 * ht κ + 1
    omega
  · rw [← hg, Dims.q, hK]
    let l := Nat.clog 2 (κ+1)
    have h : ht κ ≤ l := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
    have h1 := addr_le_unit S κ
    have h2 := unit_le_volume S κ
    have h3 := Nat.mul_le_mul_left (unit S κ) (show 16 + 4*l ≤ logUnit S κ by
      unfold logUnit; dsimp [l]; omega)
    have h4 : 16 + 4*l ≤ volume S κ := by
      apply le_trans _ h3
      exact Nat.le_mul_of_pos_left _ (by have := sixteen_le_unit S κ; omega)
    have small : l + (addr S + 5) + ht κ + 1 < 8 * volume S κ := by omega
    have hp := Nat.pow_lt_pow_right (by decide : 1 < 2) small
    rw [pow_succ] at hp
    change 2 ^ (l + (addr S + 5) + ht κ) < 2^(8*volume S κ) - 1
    have := Nat.two_pow_pos (l + (addr S + 5) + ht κ)
    omega

theorem transformed_short (hS : 0 < S) (hN : D.N = (dims S κ).N)
    (x : Rg D) (hx : cnorm x ≤ 16) :
    ∀ j < (outerPlan S κ).T, ∀ k i, zabs (forward (fastPlan S κ)
      (diff (outerPlan S κ) (forward (outerPlan S κ) (Schoolbook.coeff x) j)) k i) <
      bias (clockPlan S κ).T := by
  intro j hj k i
  apply lt_of_le_of_lt _ (bit_budget S κ)
  apply short_input (inner_eq hS κ) _ _ hj
  intro r hr
  rw [← degree_eq, ← hN] at hr
  rw [Schoolbook.coeff, dite_eq_left hr]
  exact (zabs_coeffs_le_cnorm _ _).trans hx

/-- Reusing the original inverse and normalization gives the exact ring product. -/
theorem product (hS : 0 < S) (hN : D.N = (dims S κ).N)
    (hK : D.K = (dims S κ).K) (x y : Rg D) (hx : cnorm x ≤ 16) :
    let p := outerPlan S κ
    let v := nested D p (fastPlan S κ) (Schoolbook.coeff x) (Schoolbook.coeff y)
    embed D.N D.N (fun i => ((2 : ZMod D.q) ^ (D.K - 1)) ^ (p.l + 1) *
      fold3 D.N (spread p (trans p true v)) i) = x * y := by
  intro p v
  have h := transformed_short hS hN x hx
  have hk : (fastPlan S κ).T < D.K := by rw [hK]; exact fast_fits S κ
  have tim := timing S κ hS
  have le : bias (clockPlan S κ).T ≤ bias (fastPlan S κ).T :=
    Nat.pow_le_pow_right (by decide) (Nat.sub_le_sub_right tim.le _)
  have hr := altLift p (hN.trans (degree_eq S κ)) (Schoolbook.coeff x) (Schoolbook.coeff y)
    (trans p true v) (fun s hs => by
      rw [altTrans p true _ hs.le, ← altResult p _ _ hs, result, altTrans p true _ hs.le]
      refine sum_congr rfl fun j hj => ?_
      unfold v
      rw [nested, slot_correct p _ (inner_eq hS κ) hk _ _
        (fun k i => (h j (mem_range.mp hj) k i).trans_le le), freq, altCyclic]
      rfl)
  have ex : embed D.N D.N (Schoolbook.coeff x) = x := (Schoolbook.expand x).symm
  have ey : embed D.N D.N (Schoolbook.coeff y) = y := (Schoolbook.expand y).symm
  rw [altEmbed_mul_left, hr, ex, ey, mul_assoc, ← nsmul_eq_mul,
    ← Nat.cast_smul_eq_nsmul (ZMod D.q), smul_smul, altNormalize, one_smul]

theorem points_width : keepsWidth points = true := by decide +kernel

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes.SubGrid

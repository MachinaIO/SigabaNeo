import PE.ExpLUT.FlatTree
import PE.ExpLUT.FlatFFT
import PE.ExpLUT.BitStage

/-!
# Inverse grid fold

Rotate the second group of m columns down one row within each T-row
parent. Subtracting opposite rows *after* that rotation supplies the
negative sign on wraparound. No boundary correction scan is needed.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.FlatFold
open SigabaNeo SigabaNeo.Lattices Cslib Dim CoeffFFT FlatTree FlatTree.Grid

variable {A : Type*} [CommRing A] (p : Plan)

/-- Arithmetic specification of the row immediately before subtraction. -/
def joined (v : ℕ → Vec A) (k t : ℕ) :=
  diff p (v k) t + diff p (v (if k = 0 then p.T-1 else k-1)) (p.m+t)

theorem lookup_at (v : ℕ → Vec A) (b k : ℕ) {t : ℕ} (ht : t < p.m) :
    lookup p v b (k*p.m+t) = if k < p.T then diff p (v k) (b+t) else 0 := by
  rw [lookup, mul_comm k, Nat.mul_add_div p.m_pos, Nat.div_eq_of_lt ht,
      add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]

theorem gather_zero (v : ℕ → Vec A) {t : ℕ} (ht : t < p.m) :
    gather p v t = diff p (v 0) t := by
  simp [gather, lookup, Nat.div_eq_of_lt ht, Nat.mod_eq_of_lt ht, p.T_pos, ht.not_ge]

theorem gather_succ (v : ℕ → Vec A) (k : ℕ) {t : ℕ} (ht : t < p.m) :
    gather p v ((k+1)*p.m+t) =
      (if k+1 < p.T then diff p (v (k+1)) t else 0) +
      (if k < p.T then diff p (v k) (p.m+t) else 0) := by
  have he : (k+1)*p.m+t = p.m+(k*p.m+t) := by ring
  rw [gather, lookup_at p v 0 _ ht, zero_add, ite_eq_left (show p.m ≤ (k+1)*p.m+t by omega),
    show (k+1)*p.m+t-p.m = k*p.m+t by omega, lookup_at p v _ _ ht]

theorem fold_eq (v : ℕ → Vec A) {n k t : ℕ} (hn : n = p.B*p.m)
    (hk : k < p.B) (ht : t < p.m) :
    fold3 n (gather p v) (k*p.m+t) = joined p v k t - joined p v (p.B+k) t := by
  have hT : p.T = 2*p.B := rfl
  have hb := p.B_pos
  rw [fold3, hn, ← add_assoc, ← add_mul, ← mul_assoc, ← add_assoc, ← add_mul]
  cases k with
  | zero =>
    rw [zero_mul, zero_add, add_zero, add_zero,
      show p.B*p.m+t = (p.B-1+1)*p.m+t by rw [Nat.sub_add_cancel hb],
      show 2*p.B*p.m+t = (p.T-1+1)*p.m+t by rw [Nat.sub_add_cancel p.T_pos, hT],
      gather_zero p v ht, gather_succ p v _ ht, gather_succ p v _ ht]
    simp only [Nat.sub_add_cancel hb, Nat.sub_add_cancel p.T_pos, joined,
      ite_eq_left (show p.B < p.T by omega), ite_eq_left (show p.B-1 < p.T by omega),
      ite_eq_left (show p.T-1 < p.T by omega), ite_eq_right (lt_irrefl p.T),
      ite_true, ite_eq_right hb.ne']
    ring
  | succ k =>
    rw [Nat.add_succ p.B k, Nat.add_succ (2*p.B) k, gather_succ p v _ ht,
        gather_succ p v _ ht, gather_succ p v _ ht]
    simp only [joined, Nat.add_succ, Nat.succ_ne_zero, ite_false, Nat.succ_sub_one,
      ite_eq_left (show k+1 < p.T by omega), ite_eq_left (show k < p.T by omega),
      ite_eq_left (show p.B+k+1 < p.T by omega), ite_eq_left (show p.B+k < p.T by omega),
      ite_eq_right (show ¬ 2*p.B+k+1 < p.T by omega), ite_eq_right (show ¬ 2*p.B+k < p.T by omega)]
    ring

/-- One masked bit stage. Each instruction uses the old bank for both reads. -/
structure Step where
  op : BitStage.Mode
  d : ℕ
  mask : ℕ → Bool

def applyStep (x : Vec A) (s : Step) := BitStage.stage s.op s.d s.mask x

def run (ops : List Step) (x : Vec A) := ops.foldl applyStep x

theorem run_one (s : Step) (x : Vec A) : run [s] x = applyStep x s := rfl

theorem run_append (ops ops' : List Step) (x : Vec A) :
    run (ops ++ ops') x = run ops' (run ops x) := List.foldl_append

/-- A single plane streams from low to high row bits. -/
def borrow (μ : ℕ) : ℕ → ℕ → Bool
  | 0 => fun i => i.testBit μ
  | h+1 => fun i => borrow μ h i && !(i.testBit (μ+2+h))

def turn (μ h : ℕ) := (List.range h).map fun a =>
  Step.mk .route (μ+2+a) (borrow μ a)

theorem turn_succ (μ h : ℕ) (x : Vec A) :
    run (turn μ (h+1)) x =
      BitStage.stage .route (μ+2+h) (borrow μ h) (run (turn μ h) x) := by
  simp only [turn, List.range_succ, List.map_append, List.map_singleton, run_append]
  rfl

theorem borrow_at (μ h q : ℕ) {t : ℕ} (ht : t < 2^(μ+2)) :
    borrow μ h (q*2^(μ+2)+t) =
      (t.testBit μ && !((List.range h).any q.testBit)) := by
  induction h with
  | zero => simp [borrow, FlatFFT.bit_low ht (show μ < μ+2 by omega)]
  | succ h ih =>
    simp only [borrow, ih]
    rw [FlatFFT.bit_high ht (by omega), Nat.add_sub_cancel_left]
    simp [List.range_succ, Bool.and_assoc]

theorem turn_at (μ h u : ℕ) (x : Vec A) {k t : ℕ} (hk : k < 2^h)
    (ht : t < 2^(μ+2)) :
    run (turn μ h) x ((u*2^h+k)*2^(μ+2)+t) =
      x ((u*2^h+(if t.testBit μ then (if k = 0 then 2^h-1 else k-1) else k))*2^(μ+2)+t) := by
  induction h generalizing u k with
  | zero =>
    have : k = 0 := by simpa using hk
    simp [this, turn, run]
  | succ h ih =>
    let P := 2^(μ+2)
    have hpow : 2^(μ+2+h) = 2^h*P := by rw [pow_add, mul_comm]
    have ha := Nat.two_pow_pos h
    have ev (r : ℕ) (hr : r < 2^h) (b : ℕ) :
        borrow μ h ((b*2^h+r)*P+t) = (t.testBit μ && decide (r = 0)) := by
      rw [borrow_at μ h _ ht, FlatFFT.low_any, add_comm (b*_), Nat.add_mul_mod_self_right,
        Nat.mod_eq_of_lt hr]
      simp
    rw [turn_succ, BitStage.stage_route, pow_succ 2 h, show u*(2^h*2) = u*2*2^h by ring]
    rw [pow_succ] at hk
    by_cases hlow : k < 2^h
    · rw [ev k hlow]
      by_cases hc : t.testBit μ = true ∧ k = 0
      · obtain ⟨hb,rfl⟩ := hc
        have he : ((u*2*2^h+0)*P+t).testBit (μ+2+h) = false := by
          rw [FlatFFT.bit_high ht (by omega), Nat.add_sub_cancel_left,
            FlatFFT.bit_high (Nat.two_pow_pos h) le_rfl]
          simp [Nat.testBit_zero]
        rw [ite_eq_left (by simp [hb]), BitStage.flip_up he, hpow,
          show (u*2*2^h+0)*P+t+2^h*P = ((u*2+1)*2^h+0)*P+t by ring,
          ih _ ha]
        simp only [hb, ite_true]
        rw [show (u*2+1)*2^h+(2^h-1) = u*2*2^h+(2^h*2-1) by
          rw [Nat.succ_mul]; omega]
      · rw [ite_eq_right (by simpa using hc), ih _ hlow]
        split
        · split
          · exact False.elim (hc ⟨by assumption, by assumption⟩)
          · rfl
        · rfl
    · obtain ⟨r,rfl⟩ := Nat.exists_eq_add_of_le (le_of_not_gt hlow)
      have hr : r < 2^h := by omega
      rw [show u*2*2^h+(2^h+r) = (u*2+1)*2^h+r by ring, ev r hr]
      by_cases hc : t.testBit μ = true ∧ r = 0
      · obtain ⟨hb,rfl⟩ := hc
        have he : (((u*2+1)*2^h+0)*P+t).testBit (μ+2+h) = true := by
          rw [FlatFFT.bit_high ht (by omega), Nat.add_sub_cancel_left,
            FlatFFT.bit_high (Nat.two_pow_pos h) le_rfl]
          simp [Nat.testBit_zero, Nat.add_mod]
        have hf := BitStage.flip_down he
        rw [hpow, Nat.succ_mul (u*2), add_zero, add_mul] at hf
        rw [ite_eq_left (by simp [hb]),
          show (((u*2+1)*2^h+0)*P+t) ^^^ 2^(μ+2+h) = (u*2*2^h+0)*P+t by
            rw [hpow, Nat.succ_mul (u*2), add_zero, add_zero, add_mul]; omega, ih _ ha]
        simp [hb]
      · rw [ite_eq_right (by simpa using hc), ih _ hr]
        congr 3
        rw [Nat.succ_mul (u*2)]
        by_cases hh : t.testBit μ = true
        · have hr0 : r ≠ 0 := fun he => hc ⟨hh,he⟩
          simp only [hh, ite_true, ite_eq_right hr0, ite_eq_right (show 2^h+r ≠ 0 by omega)]
          omega
        · simp [hh, Nat.add_assoc]

/-- Arithmetic stages only need the low member of each pair. -/
def pair (op : BitStage.Mode) (d : ℕ) : Step := ⟨op, d, fun _ => true⟩

theorem pair_at (op : BitStage.Mode) (d : ℕ) (x : Vec A) {i : ℕ}
    (hi : i.testBit d = false) :
    applyStep x (pair op d) i = BitStage.combine op (x i) (x (i+2^d)) := by
  simp [applyStep, pair, BitStage.stage, BitStage.flip_up hi]

theorem low_zero {d t : ℕ} (ht : t < 2^d) : t.testBit d = false := by
  simp [Nat.testBit_eq_decide_div_mod_eq, Nat.div_eq_of_lt ht]

theorem mask_zero {d w t : ℕ} (hw : d < w) (ht : t < 2^d) (q : ℕ) :
    (q*2^w+t).testBit d = false := by
  rw [FlatFFT.bit_low (ht.trans (Nat.pow_lt_pow_right (by decide) hw)) hw, low_zero ht]

/-- Column subtraction, rotation, column addition and row subtraction. -/
def joinOps (μ l : ℕ) :=
  [pair .minus (μ+1)] ++ turn μ (l+1) ++ [pair .plus μ]

def stages (μ l : ℕ) := joinOps μ l ++ [pair .minus (μ+2+l)]

theorem stages_length (μ l : ℕ) : (stages μ l).length = l+4 := by
  simp [stages, joinOps, turn]

variable {μ : ℕ}

theorem dims (hm : p.m = 2^μ) : p.M = 2^(μ+1) ∧ p.P = 2^(μ+2) := by
  simp [Plan.P, Plan.M, hm, pow_succ']

theorem column_at (hm : p.m = 2^μ) (x : Vec A) (j k : ℕ) {t : ℕ} (ht : t < p.M) :
    applyStep x (pair .minus (μ+1)) (atCell p j k t) =
      diff p (fun a => x (atCell p j k a)) t := by
  obtain ⟨hM,hP⟩ := dims p hm
  rw [hM] at ht
  rw [atCell, hP, pair_at _ _ _ (mask_zero (by omega) ht _), ← hM, ← hP]
  simp only [BitStage.combine, diff, atCell, Nat.add_assoc, Nat.add_comm t p.M]

theorem shift_at (hm : p.m = 2^μ) (x : Vec A) (j : ℕ) {k t : ℕ}
    (hk : k < p.T) (ht : t < p.P) :
    run (turn μ (p.l+1)) x (atCell p j k t) =
      x (atCell p j (if t.testBit μ then (if k = 0 then p.T-1 else k-1) else k) t) := by
  have hp := (dims p hm).2
  rw [p.T_eq] at hk
  rw [hp] at ht
  rw [atCell, atCell, hp, p.T_eq, turn_at _ _ _ _ hk ht]

theorem joined_at (hm : p.m = 2^μ) (x : Vec A) (j : ℕ) {k t : ℕ}
    (hk : k < p.T) (ht : t < p.m) :
    run (joinOps μ p.l) x (atCell p j k t) =
      joined p (fun r a => x (atCell p j r a)) k t := by
  have h0 : t.testBit μ = false := low_zero (ht.trans_eq hm)
  have h1 : (p.m+t).testBit μ = true := by
    rw [hm, add_comm, ← BitStage.flip_up h0]
    simp [Nat.testBit_xor, h0]
  have hc : (atCell p j k t).testBit μ = false := by
    rw [atCell, (dims p hm).2]
    exact mask_zero (by omega) (ht.trans_eq hm) _
  have he : atCell p j k t + 2^μ = atCell p j k (p.m+t) := by
    unfold atCell; rw [← hm]; omega
  have ht' : p.m+t < p.M := by unfold Plan.M; omega
  have hM : p.M < p.P := by have := p.M_pos; unfold Plan.P; omega
  rw [joinOps, run_append, run_append]
  rw [run_one, run_one]
  rw [pair_at _ _ _ hc, he, shift_at p hm _ _ hk (by omega),
    shift_at p hm _ _ hk (ht'.trans hM), h0, h1]
  simp only [Bool.false_eq_true, ite_false, ite_true, BitStage.combine,
    column_at p hm _ _ _ (show t < p.M by omega), column_at p hm _ _ _ ht', joined]

theorem row_pair (hm : p.m = 2^μ) (j : ℕ) {k t : ℕ}
    (hk : k < p.B) (ht : t < p.P) :
    (atCell p j k t).testBit (μ+2+p.l) = false ∧
    atCell p j k t + 2^(μ+2+p.l) = atCell p j (p.B+k) t := by
  have hp := (dims p hm).2
  constructor
  · rw [atCell, hp, FlatFFT.bit_high (ht.trans_eq hp) (by omega), Nat.add_sub_cancel_left,
      p.T_eq]
    exact mask_zero (by omega) hk _
  · rw [atCell, atCell, pow_add, ← hp, ← Plan.B]; ring

theorem stages_at (hm : p.m = 2^μ) (x : Vec A) (j : ℕ) {n k t : ℕ}
    (hn : n = p.B*p.m) (hk : k < p.B) (ht : t < p.m) :
    run (stages μ p.l) x (atCell p j k t) =
      fold3 n (gather p (fun r a => x (atCell p j r a))) (k*p.m+t) := by
  have hT : p.T = 2*p.B := rfl
  obtain ⟨ha,hb⟩ := row_pair p hm j hk (show t < p.P by unfold Plan.P Plan.M; omega)
  rw [stages, run_append, fold_eq p _ hn hk ht]
  rw [run_one]
  rw [pair_at _ _ _ ha, hb, joined_at p hm _ j (by omega) ht, joined_at p hm _ j (by omega) ht]
  rfl

/-- Tabulate every stage over exactly F cells, overwriting the whole next bank. -/
def sweep (F : ℕ) (ops : List Step) (x : Vec A) :=
  ops.foldl (fun v s => tab F 0 (applyStep v s)) x

def Fits (R : ℕ) (ops : List Step) := ∀ s ∈ ops, s.d < R

theorem reads {R i : ℕ} {ops : List Step} (h : Fits R ops) {s : Step}
    (hs : s ∈ ops) (hi : i < 2^R) : i ^^^ 2^s.d < 2^R :=
  BitStage.flip_lt (h s hs) hi

theorem sweep_at {R : ℕ} {ops : List Step} (h : Fits R ops) (x : Vec A)
    {i : ℕ} (hi : i < 2^R) : sweep (2^R) ops x i = run ops x i := by
  induction ops using List.reverseRecOn generalizing i with
  | nil => rfl
  | append_singleton ops s ih =>
    have hs := reads h (s := s) (by simp) hi
    have hf : Fits R ops := fun a ha => h a (by simp [ha])
    rw [run_append, run_one, sweep, List.foldl_append, List.foldl_cons,
      List.foldl_nil, tab_at _ _ hi]
    rw [← sweep]
    simp only [applyStep, BitStage.stage, ih hf hi, ih hf hs]

theorem stages_fit {μ l R : ℕ} (h : μ+l+3 ≤ R) : Fits R (stages μ l) := by
  intro s hs
  simp only [stages, joinOps, turn, List.mem_append, List.mem_singleton, List.mem_map,
    List.mem_range] at hs
  rcases hs with ((rfl | ⟨a, ha, rfl⟩) | rfl) | rfl <;> simp only [pair] <;> omega

def mu (s : Shape) := s.e - s.e/2

theorem layout (s : Shape) : s.p.m = 2^(mu s) ∧ mu s+s.p.l = s.e := by
  simp only [mu, Shape.p, plan, Plan.m, Plan.B, ← pow_add]
  constructor
  · congr 1; omega
  · omega

variable (D : Dims)

/-- Apply WordHalf once per transform bit. -/
def normalize (F : ℕ) (x : Mem D) : ℕ → Mem D
  | 0 => x
  | h+1 =>
    let prev := normalize F x h
    tab F 0 fun i => (2 : ZMod D.q)^(D.K-1) * prev i

theorem normalize_at (x : Mem D) {F i : ℕ} (hi : i < F) (h : ℕ) :
    normalize D F x h i = ((2 : ZMod D.q)^(D.K-1))^h * x i := by
  induction h with
  | zero => simp [normalize]
  | succ h ih => rw [normalize, tab_at _ _ hi, ih, pow_succ', mul_assoc]

def folded (R : ℕ) (s : Shape) (x : Mem D) :=
  normalize D (2^R) (sweep (2^R) (stages (mu s) s.p.l) x) (s.p.l+1)

theorem folded_at {R L : ℕ} {s : Shape} (hR : s.e+3 ≤ R) (hf : 8*s.cells ≤ 2^R)
    (hL : s.cells ≤ L) (x : Mem D) {j k t : ℕ} (hj : j < s.count)
    (hk : k < s.p.B) (ht : t < s.p.m) :
    folded D R s x (atCell s.p j k t) = decode D L s x (j*s.n+(k*s.p.m+t)) := by
  obtain ⟨hm,he⟩ := layout s
  have hn : s.n = s.p.B*s.p.m := plan_size s.e
  have hi : atCell s.p j k t < 2^R :=
    (inside (s := s) le_rfl hj (by unfold Plan.T; omega) (by unfold Plan.P Plan.M; omega)).trans_le hf
  have hb : k*s.p.m+t < s.n := hn.symm ▸ addr_lt hk ht
  rw [folded, normalize_at D _ hi, sweep_at (stages_fit (by omega)) _ hi,
    stages_at s.p hm x j hn hk ht, decode, pack_at D _ hL hj hb]
  rfl

/-! ### Compaction

Read the source bits from low to high in execution order. When tracing
a result back through the stages, each control depends only on address
bits that have not yet changed. The three holes can be set to zero.
The top three destination bits are ignored, replicating each output.
-/

/-- Value wanted for source bit d of a packed output address i. -/
def wire (μ l d i : ℕ) : Bool :=
  if d < μ then i.testBit d
  else if d < μ+2 then false
  else if d < μ+2+l then i.testBit (d-2)
  else if d = μ+2+l then false
  else i.testBit (d-3)

def place (μ l d : ℕ) : FlatFFT.Gate :=
  ⟨d, fun i => i.testBit d ^^ wire μ l d i⟩

def compact (μ l h : ℕ) : List Step :=
  (List.range h).map fun a =>
    ⟨.route, μ+a, (place μ l (μ+a)).mask⟩

theorem compact_length (μ l h : ℕ) : (compact μ l h).length = h := by simp [compact]

theorem compact_fit (μ l R : ℕ) : Fits R (compact μ l (R-μ)) := by
  intro s hs
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hs
  rw [List.mem_range] at ha
  change μ+a < R
  omega

/-- Invariant for a partial routing pass, with no upper bound on i. -/
theorem compact_source (μ l h i : ℕ) :
    ∃ a : ℕ, (∀ x : Vec A, run (compact μ l h) x i = x a) ∧
      ∀ d, a.testBit d = if d < μ+h then wire μ l d i else i.testBit d := by
  induction h generalizing i with
  | zero =>
    refine ⟨i, fun _ => rfl, fun d => ?_⟩
    by_cases hd : d < μ <;> simp [wire, hd]
  | succ h ih =>
    let g := place μ l (μ+h)
    obtain ⟨a,ha,hb⟩ := ih (g.read i)
    have hg (d : ℕ) (hd : d ≠ μ+h) : (g.read i).testBit d = i.testBit d := by
      rw [FlatFFT.Gate.bit_read, ite_eq_right (show d ≠ g.bit from hd)]
    refine ⟨a, fun x => ?_, fun d => ?_⟩
    · have he : compact μ l (h+1) =
          compact μ l h ++ [⟨.route, μ+h, g.mask⟩] := by
        simp only [compact, List.range_succ, List.map_append, List.map_singleton, g]
      rw [he, run_append, run_one, ← ha x, applyStep, BitStage.stage_route]
      rw [FlatFFT.Gate.read, apply_ite (run (compact μ l h) x)]
      rfl
    · rw [hb]
      by_cases hd : d < μ+h
      · rw [ite_eq_left hd, ite_eq_left (show d < μ+(h+1) by omega)]
        unfold wire
        rw [hg d hd.ne, hg (d-2) (by omega), hg (d-3) (by omega)]
      rw [ite_eq_right hd]
      by_cases he : d = μ+h
      · subst d
        simp [g, FlatFFT.Gate.bit_read, place]
      · rw [hg d he, ite_eq_right (by omega)]

theorem wire_cell (hm : p.m = 2^μ) (j : ℕ) {k t : ℕ} (hk : k < p.B) (ht : t < p.m)
    (d : ℕ) :
    (atCell p j k t).testBit d = wire μ p.l d ((j*p.B+k)*p.m+t) := by
  have ht' := ht.trans_eq hm
  have htP : t < 2^(μ+2) := ht'.trans (Nat.pow_lt_pow_right (by decide) (by omega))
  have hk' : k < 2^p.l := hk
  have hkT : k < 2^(p.l+1) := hk'.trans (Nat.pow_lt_pow_right (by decide) (by omega))
  rw [atCell, (dims p hm).2, p.T_eq, hm, Plan.B, wire]
  split
  · rename_i h
    rw [FlatFFT.bit_low htP (by omega), FlatFFT.bit_low ht' h]
  split
  · rename_i h
    rw [FlatFFT.bit_low htP h, low_zero (ht'.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]
  rw [FlatFFT.bit_high htP (by omega)]
  split
  · rw [FlatFFT.bit_low hkT (by omega), FlatFFT.bit_high ht' (by omega),
      FlatFFT.bit_low hk' (by omega), show d-2-μ = d-(μ+2) by omega]
  split
  · rw [FlatFFT.bit_low hkT (by omega), show d-(μ+2) = p.l by omega, low_zero hk']
  · rw [FlatFFT.bit_high hkT (by omega), FlatFFT.bit_high ht' (by omega),
      FlatFFT.bit_high hk' (by omega), show d-3-μ-p.l = d-(μ+2)-(p.l+1) by omega]

theorem compact_at (hm : p.m = 2^μ) {R : ℕ} (hR : μ+p.l+3 ≤ R)
    (x : Vec A) (j : ℕ) {k t : ℕ} (hk : k < p.B) (ht : t < p.m)
    (hf : atCell p j k t < 2^R) :
    sweep (2^R) (compact μ p.l (R-μ)) x ((j*p.B+k)*p.m+t) = x (atCell p j k t) := by
  have hi : (j*p.B+k)*p.m+t < 2^R := by
    apply lt_of_le_of_lt _ hf
    unfold atCell
    exact Nat.add_le_add_right (Nat.mul_le_mul
      (Nat.add_le_add_right (Nat.mul_le_mul_left _ (by unfold Plan.T; omega)) _)
      (by unfold Plan.P Plan.M; omega)) _
  obtain ⟨a,ha,hb⟩ := compact_source (A := A) μ p.l (R-μ) ((j*p.B+k)*p.m+t)
  rw [sweep_at (compact_fit _ _ _) _ hi, ha]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro d
  rw [hb, Nat.add_sub_of_le (show μ ≤ R by omega)]
  split
  · exact (wire_cell p hm j hk ht _).symm
  · have he := Nat.pow_le_pow_right (show 0 < 2 by decide) (show R ≤ d by omega)
    rw [low_zero (hi.trans_le he), low_zero (hf.trans_le he)]

def packed (R : ℕ) (s : Shape) (x : Mem D) :=
  sweep (2^R) (compact (mu s) s.p.l (R-mu s)) (folded D R s x)

theorem packed_at {R L : ℕ} {s : Shape} (hR : s.e+3 ≤ R) (hf : 8*s.cells ≤ 2^R)
    (hL : s.cells ≤ L) (x : Mem D) {i : ℕ} (hi : i < s.cells) :
    packed D R s x i = decode D L s x i := by
  have hn : s.n = s.p.B*s.p.m := plan_size s.e
  have hj := (Nat.div_lt_iff_lt_mul (show 0 < s.n from Nat.two_pow_pos _)).mpr hi
  have ht := Nat.mod_lt (i%s.n) s.p.m_pos
  have hk := (Nat.div_lt_iff_lt_mul s.p.m_pos).mpr
    ((Nat.mod_lt i (show 0 < s.n from Nat.two_pow_pos _)).trans_eq hn)
  let j := i/s.n
  let k := i%s.n/s.p.m
  let t := i%s.n%s.p.m
  have he : j*s.n+(k*s.p.m+t) = i := by
    unfold j k t
    rw [Nat.div_add_mod', Nat.div_add_mod']
  have hd : (j*s.p.B+k)*s.p.m+t = i := by
    rw [add_mul, mul_assoc, ← hn, add_assoc, he]
  have hi' : atCell s.p j k t < 2^R :=
    (inside (s := s) le_rfl hj (by unfold Plan.T; omega) (by unfold Plan.P Plan.M; omega)).trans_le hf
  obtain ⟨hm,hb⟩ := layout s
  exact (congrArg (packed D R s x) hd.symm).trans
    ((compact_at s.p hm (by omega) _ j hk ht hi').trans
      ((folded_at D hR hf hL x hj hk ht).trans (congrArg (decode D L s x) he)))

/-- The final routing stage reads the same cell for both values of
the high address bit. Its two outputs can be subtracted to clear padding. -/
theorem duplicate {μ l R : ℕ} (hR : μ+l+3 ≤ R) (x : Vec A) {i : ℕ} (hi : i < 2^R) :
    sweep (2^R) (compact μ l (R-μ)) x (i ^^^ 2^(R-1)) =
    sweep (2^R) (compact μ l (R-μ)) x i := by
  have hj := BitStage.flip_lt (show R-1 < R by omega) hi
  obtain ⟨a,ha,ha'⟩ := compact_source (A := A) μ l (R-μ) i
  obtain ⟨b,hb,hb'⟩ := compact_source (A := A) μ l (R-μ) (i ^^^ 2^(R-1))
  rw [sweep_at (compact_fit _ _ _) _ hj, sweep_at (compact_fit _ _ _) _ hi, hb, ha]
  congr 1
  apply Nat.eq_of_testBit_eq
  intro d
  rw [ha', hb', Nat.add_sub_of_le (show μ ≤ R by omega)]
  have hbit (c : ℕ) (hc : c ≠ R-1) : (i ^^^ 2^(R-1)).testBit c = i.testBit c := by
    simp [Nat.testBit_xor, hc.symm]
  split
  · unfold wire
    split_ifs <;> first | rfl | exact hbit _ (by omega)
  · exact hbit _ (by omega)

/-! ### Exact zero padding, including the empty batch -/

/-- Public comparison plane. Each new address bit and the corresponding
bit of the public length select one AND or OR update. -/
def cutoff (F c : ℕ) : ℕ → ℕ → Bool
  | 0 => fun _ => true
  | h+1 =>
    let prev := cutoff F c h
    if c.testBit h then tab F false fun i => i.testBit h && prev i
    else tab F false fun i => i.testBit h || prev i

theorem cutoff_eq {F i : ℕ} (hi : i < F) (c h : ℕ) :
    cutoff F c h i = decide (c%2^h ≤ i%2^h) := by
  induction h with
  | zero => simp [cutoff, Nat.mod_one]
  | succ h ih =>
    have ha := Nat.mod_lt c (Nat.two_pow_pos h)
    have hb := Nat.mod_lt i (Nat.two_pow_pos h)
    have hc := Nat.mod_lt (c/2^h) (by decide : 0 < 2)
    have hd := Nat.mod_lt (i/2^h) (by decide : 0 < 2)
    rw [cutoff]
    simp only [Nat.testBit_eq_decide_div_mod_eq, pow_succ, Nat.mod_mul]
    by_cases he : c/2^h%2 = 1
    · rw [ite_eq_left (decide_eq_true he), tab_at _ _ hi, ih, he, mul_one]
      by_cases hy : i/2^h%2 = 1
      · simp [hy]
      · simp [show i/2^h%2 = 0 by omega, show ¬ c%2^h+2^h ≤ i%2^h by omega]
    · rw [ite_eq_right (by simpa using he), tab_at _ _ hi, ih,
        show c/2^h%2 = 0 by omega, mul_zero, add_zero]
      by_cases hy : i/2^h%2 = 1
      · simp [hy, show c%2^h ≤ i%2^h+2^h by omega]
      · simp [show i/2^h%2 = 0 by omega]

def erase (R c : ℕ) : Step := ⟨.minus, R-1, cutoff (2^R) c R⟩

def finishOps (R : ℕ) (s : Shape) :=
  compact (mu s) s.p.l (R-mu s) ++ [erase R s.cells]

theorem finish_fit {R : ℕ} {s : Shape} (hR : s.e+3 ≤ R) : Fits R (finishOps R s) := by
  intro a ha
  rcases List.mem_append.mp ha with h|h
  · exact compact_fit _ _ _ a h
  · obtain rfl := List.mem_singleton.mp h
    change R-1 < R
    omega

def execute (R : ℕ) (s : Shape) (x : Mem D) :=
  sweep (2^R) (finishOps R s) (folded D R s x)

theorem execute_at {R : ℕ} {s : Shape} (hR : s.e+3 ≤ R) (hf : 8*s.cells ≤ 2^R)
    (x : Mem D) {i : ℕ} (hi : i < 2^R) :
    execute D R s x i = if i < s.cells then packed D R s x i else 0 := by
  have hc : s.cells < 2^R := by have := Nat.two_pow_pos R; omega
  have hd := duplicate (μ := mu s) (l := s.p.l)
    (show mu s+s.p.l+3 ≤ R by rw [(layout s).2]; exact hR) (folded D R s x) hi
  rw [execute, finishOps, sweep, List.foldl_append, List.foldl_cons, List.foldl_nil,
    tab_at _ _ hi, ← sweep]
  simp only [applyStep, erase, BitStage.stage, cutoff_eq hi,
    Nat.mod_eq_of_lt hc, Nat.mod_eq_of_lt hi, hd]
  by_cases h : i < s.cells
  · simp [h, h.not_ge, packed]
  · simp [h, le_of_not_gt h, BitStage.combine]

theorem decode_zero (s : Shape) (L : ℕ) (x : Mem D) {i : ℕ} (hi : s.cells ≤ i) :
    decode D L s x i = 0 := by
  have hn : 0 < s.n := Nat.two_pow_pos _
  have hc : ¬ i/s.n < s.count := fun h => hi.not_gt ((Nat.div_lt_iff_lt_mul hn).mp h)
  by_cases h : i < L
  · rw [decode, pack, tab_at _ _ h]
    simp [tab, hc]
  · simp [decode, pack, tab, h]

/-- Exact agreement as total memories. L need not equal the physical capacity. -/
theorem execute_eq {R L : ℕ} {s : Shape} (hR : s.e+3 ≤ R) (hf : 8*s.cells ≤ 2^R)
    (hL : s.cells ≤ L) (x : Mem D) : execute D R s x = decode D L s x := by
  funext i
  by_cases hi : i < 2^R
  · rw [execute_at D hR hf x hi]
    split
    · exact packed_at D hR hf hL x (by assumption)
    · exact (decode_zero D s L x (by omega)).symm
  · rw [decode_zero D s L x (by omega), execute, finishOps, sweep, List.foldl_append,
      List.foldl_cons, List.foldl_nil]
    simp [tab, hi]

theorem backward_eq {R L : ℕ} {s : Shape} (hR : s.e+3 ≤ R) (hf : 8*s.cells ≤ 2^R)
    (hL : s.cells ≤ L) {op : Mem D → Mem D} (hop : Implements D s true op) (z : Mem D) :
    execute D R s (op (inject D L s z)) = up D L s z := by
  rw [execute_eq D hR hf hL, backward D hL hop]

theorem scan_count (R : ℕ) (s : Shape) :
    (stages (mu s) s.p.l).length + (s.p.l+1) + (finishOps R s).length =
      2*s.p.l + (R-mu s) + 6 := by
  rw [stages_length, finishOps, List.length_append, compact_length, List.length_singleton]
  omega

/-! ### Streaming the rotation masks

Only the current borrow plane and data bank cross each iteration.
The extra final borrow is unused. All masks for compaction are XORs
of two address bits or a single address bit.
-/

def streamTurn (F μ : ℕ) (x : Vec A) : ℕ → Vec Bool × Vec A
  | 0 => (tab F false (fun i => i.testBit μ), x)
  | h+1 =>
    let (b,y) := streamTurn F μ x h
    let d := μ+2+h
    (tab F false (fun i => b i && !(i.testBit d)),
      tab F 0 (BitStage.stage .route d b y))

theorem streamTurn_eq (F μ : ℕ) (x : Vec A) (h : ℕ) :
    (∀ i < F, (streamTurn F μ x h).1 i = borrow μ h i) ∧
    (streamTurn F μ x h).2 = sweep F (turn μ h) x := by
  induction h with
  | zero =>
    refine ⟨fun i hi => ?_, rfl⟩
    simp only [streamTurn, tab_at _ _ hi, borrow]
  | succ h ih =>
    constructor
    · intro i hi
      simp only [streamTurn, tab_at _ _ hi, ih.1 i hi, borrow]
    · funext i
      simp only [streamTurn, turn, List.range_succ, List.map_append, List.map_singleton,
        sweep, List.foldl_append, List.foldl_cons, List.foldl_nil]
      by_cases hi : i < F
      · rw [tab_at _ _ hi, tab_at _ _ hi, ih.2]
        simp only [applyStep, BitStage.stage, ih.1 i hi, turn, sweep]
      · simp [tab, hi]

theorem sweep_append (F : ℕ) (xs ys : List Step) (x : Vec A) :
    sweep F (xs ++ ys) x = sweep F ys (sweep F xs x) := List.foldl_append

/-- Physical data flow with bounded live storage. -/
def stream (R : ℕ) (s : Shape) (x : Mem D) :=
  let F := 2^R
  let μ := mu s
  let l := s.p.l
  let cols := sweep F [pair .minus (μ+1)] x
  let rotated := (streamTurn F μ cols (l+1)).2
  let summed := sweep F [pair .plus μ, pair .minus (μ+2+l)] rotated
  let scaled := normalize D F summed (l+1)
  sweep F (finishOps R s) scaled

theorem stream_execute (R : ℕ) (s : Shape) (x : Mem D) :
    stream D R s x = execute D R s x := by
  simp only [stream, execute, folded, stages, joinOps, sweep_append, (streamTurn_eq _ _ _ _).2]
  rfl

theorem stream_eq {R L : ℕ} {s : Shape} (hR : s.e+3 ≤ R) (hf : 8*s.cells ≤ 2^R)
    (hL : s.cells ≤ L) (x : Mem D) : stream D R s x = decode D L s x := by
  rw [stream_execute, execute_eq D hR hf hL]

/-- All the ascending tiers may use the same F. -/
theorem tier_room {R r : ℕ} (hR : r+depth r+3 ≤ R) (b : ℕ) {i : ℕ} (hi : i ≤ depth r) :
    (tier r b i).e+3 ≤ R ∧ 8*(tier r b i).cells ≤ 2^R := by
  have hc : 0 < (tier r b i).count := by
    by_contra! he
    have hz := active r b i
    rw [Shape.cells, Nat.eq_zero_of_le_zero he, zero_mul] at hz
    exact (Nat.two_pow_pos _).ne hz
  have h := Nat.le_mul_of_pos_left (tier r b i).n hc
  rw [← Shape.cells, active, Shape.n] at h
  have he := (Nat.pow_le_pow_iff_right (show 1 < 2 by decide)).mp h
  refine ⟨by omega, ?_⟩
  rw [active, show 8 = 2^3 by decide, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

variable (op : Shape → Bool → Mem D → Mem D)

/-- Drop-in replacement for the grid decoder in the ascending fold. -/
def ascendStream (R r b i : ℕ) (z : Mem D) :=
  (List.range i).foldr (fun k a =>
    let s := tier r b k
    stream D R s (op s true (inject D (width r) s a))) z

theorem ascendStream_eq {R r i : ℕ} (hR : r+depth r+3 ≤ R) (b : ℕ)
    (hi : i ≤ depth r) (z : Mem D) :
    ascendStream D op R r b i z = ascend D op r b i z := by
  induction i generalizing z with
  | zero => rfl
  | succ i ih =>
    have ht : i ≤ depth r := by omega
    obtain ⟨he,hf⟩ := tier_room hR b ht
    rw [ascend_step, ascendStream, List.range_succ, List.foldr_append, List.foldr_cons,
      List.foldr_nil, ← ascendStream, ih ht, stream_eq D he hf (fits r b i ht)]

theorem ascendStream_back {R r b i : ℕ} (hR : r+depth r+3 ≤ R) (hop : FlatTree.Grid.Ready D op r b)
    (hi : i ≤ depth r) (z : Mem D) :
    ascendStream D op R r b i z = back D r b i z := by
  rw [ascendStream_eq D op hR b hi, ascend_eq D op hop hi]

theorem product_eq {R r b : ℕ} (hR : r+depth r+3 ≤ R)
    (hop : FlatTree.Grid.Ready D op r b) (x y : Mem D)
    (hx : ∀ t < 2^r, zabs (x t) < 2^b) :
    let h := depth r
    let u := descend D op r b h x
    let v := descend D op r b h y
    let z := FlatTree.Scan.leaves D (width r) (tier r b h) u v
    row D (2^r) (ascendStream D op R r b h z) 0 = CoeffFFT.product D r b x y := by
  intro h u v z
  rw [ascendStream_eq D op hR b (le_refl h)]
  exact evaluate_eq D op hop x y hx

/-! ### Work of the masked stages

Charge each address step its standalone BitStage circuit cost, including
snapshots. This subtotal excludes the public control planes and WordHalf.
-/

def stepWork (arena : Plan) (R κ : ℕ) (a : Step) :=
  ((BitStage.node a.op).work (BitStage.fixed a.op D.K R a.d arena)).evalK κ

theorem stepWork_eq (arena : Plan) (R κ : ℕ) (a : Step) :
    stepWork D arena R κ a = 2^R * (BitStage.factor a.op * D.K + 1) :=
  BitStage.work_exact a.op R a.d κ D arena

theorem bitWork_eq (arena : Plan) (R κ : ℕ) (s : Shape) :
    ((stages (mu s) s.p.l ++ finishOps R s).map (stepWork D arena R κ)).sum =
      (s.p.l+1+(R-mu s)) * (2^R * (42*D.K+1)) + 4 * (2^R * (36*D.K+1)) := by
  simp only [stages, joinOps, turn, finishOps, compact, List.map_append, List.sum_append,
    List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.map_map, Function.comp_def,
    stepWork_eq, pair, erase, BitStage.factor]
  simp [List.map_const', List.sum_replicate]
  ring

/-! ### Simpler public controls for the actual tiers -/

/-- Three padding positions need only the direction bit. Every other
mask combines that bit with a fixed offset of two or three. -/
theorem place_masks (μ l : ℕ) :
    (place μ l μ).mask = (fun i => i.testBit μ) ∧
    (place μ l (μ+1)).mask = (fun i => i.testBit (μ+1)) ∧
    (∀ a < l, (place μ l (μ+2+a)).mask =
      fun i => i.testBit (μ+2+a) ^^ i.testBit (μ+a)) ∧
    (place μ l (μ+2+l)).mask = (fun i => i.testBit (μ+2+l)) ∧
    (∀ a, (place μ l (μ+3+l+a)).mask =
      fun i => i.testBit (μ+3+l+a) ^^ i.testBit (μ+l+a)) := by
  refine ⟨?_, ?_, fun a ha => ?_, ?_, fun a => ?_⟩ <;> funext i <;>
    simp only [place, wire] <;> split_ifs <;> try omega
  all_goals simp [show ∀ b : ℕ, μ+2+b-2 = μ+b by intro; omega,
    show ∀ b : ℕ, μ+3+l+b-3 = μ+l+b by intro; omega]

/-- For a power-of-two batch, ignore every address bit below the
active exponent. There is no need to compare against a runtime word. -/
def spill (F a : ℕ) : ℕ → Vec Bool
  | 0 => fun _ => false
  | k+1 =>
    let prev := spill F a k
    tab F false fun i => i.testBit (a+k) || prev i

theorem cutoff_pow (F a k : ℕ) :
    cutoff F (2^a) (a+k+1) = spill F a (k+1) := by
  induction k with
  | zero =>
    funext i
    by_cases hi : i < F
    · simp [cutoff, spill, tab_at _ _ hi, cutoff_eq hi]
    · simp [cutoff, spill, tab, hi]
  | succ k ih =>
    rw [← Nat.add_assoc, cutoff, spill, ih]
    simp [show a ≠ a+k+1 by omega, ← Nat.add_assoc]

theorem tier_finish {R r i : ℕ} (hR : r+depth r+3 ≤ R) (b : ℕ) (hi : i ≤ depth r) :
    let s := tier r b i
    finishOps R s = compact (mu s) s.p.l (R-mu s) ++
      [⟨.minus, R-1, spill (2^R) (r+i) (R-(r+i))⟩] := by
  have h := cutoff_pow (2^R) (r+i) (R-(r+i)-1)
  rw [show r+i+(R-(r+i)-1)+1 = R by omega,
    show R-(r+i)-1+1 = R-(r+i) by omega] at h
  simp only [finishOps, erase, active, h]

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.FlatFold

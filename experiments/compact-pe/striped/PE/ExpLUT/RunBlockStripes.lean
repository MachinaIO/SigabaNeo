import PE.ExpLUT.StripeCircuit
import PE.ExpLUT.RunBlockAlt
import PE.ExpLUT.WideDigits
import PE.ExpLUT.Impl.WideDigit
import PE.ExpLUT.Impl.LogHalf

/-!
# Interleaved second transform for the encryption column product

Inside an outer slot, fold the two halves first. Use an inner plan with T
frequencies and P coefficients per frequency. The full grid has width F = T P,
eight times the outer auxiliary degree. A row processes one binary digit
for all frequencies together. SubGrid uses a shorter digit clock.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Finset

def slice (h i x : ℕ) := x / 2^(h*i) % 2^h

theorem slice_lt (h i x : ℕ) : slice h i x < 2^h :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem addr_lb {S : ℕ} (hS : 0 < S) : 8 ≤ addr S := by
  have h := Nat.le_pow_clog (by decide : 1 < 2) (S * 256)
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  exact le_trans (by norm_num; omega : 2^8 ≤ S * 256) h

theorem area (p : Plan) : p.T * p.P = 8 * (p.B * p.m) := by
  unfold Plan.T Plan.P Plan.M
  ring

variable {D : Dims}

def bias (t : ℕ) := 2 ^ (t - 1)

theorem biased_lt {t : ℕ} (ht : 0 < t) (hk : t < D.K) {x : ZMod D.q}
    (hx : zabs x < bias t) : (x + (bias t : ZMod D.q)).val < 2 ^ t := by
  have hb : bias t + bias t = 2^t := by
    rw [← two_mul, bias, ← pow_succ', Nat.sub_add_cancel ht]
  have hq : 2^t ≤ D.q := Nat.le_sub_one_of_lt (Nat.pow_lt_pow_right (by decide) hk)
  rw [zabs, ZMod.valMinAbs_natAbs_eq_min] at hx
  rw [ZMod.val_add, ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : bias t < D.q)]
  rcases min_lt_iff.mp hx with h|h
  · rw [Nat.mod_eq_of_lt (by omega : x.val + bias t < D.q)]
    omega
  · have hv := x.val_lt
    rw [Nat.mod_eq_sub_mod (by omega : D.q ≤ x.val + bias t),
      Nat.mod_eq_of_lt (by omega : x.val + bias t - D.q < D.q)]
    omega

/-- The difference of two binary digits is in {-1,0,1}. -/
def digit (t : ℕ) (x : ZMod D.q) (d : ℕ) : ZMod D.q :=
  (slice 1 d (x + (bias t : ZMod D.q)).val : ZMod D.q) -
  (slice 1 d (bias t) : ZMod D.q)

theorem reconstruct {t : ℕ} (ht : 0 < t) (hk : t < D.K) {x : ZMod D.q}
    (hx : zabs x < bias t) :
    ∑ d ∈ range t, (2 : ZMod D.q)^d * digit (D := D) t x d = x := by
  have recast : ∀ n < 2^t, ∑ d ∈ range t, (2 : ZMod D.q)^d *
      (slice 1 d n : ZMod D.q) = (n : ZMod D.q) := by
    intro n hn
    have hh := Wide.sum_radix_carry n 2 t
    rw [Nat.div_eq_of_lt hn, mul_zero, add_zero] at hh
    simpa [slice] using congrArg (Nat.cast : ℕ → ZMod D.q) hh
  have hb : bias t < 2^t := Nat.pow_lt_pow_right (by decide) (by omega)
  simp only [digit, mul_sub, sum_sub_distrib]
  rw [recast _ (biased_lt (D := D) ht hk hx), recast _ hb, ZMod.natCast_zmod_val,
    add_sub_cancel_right]

variable {R : Type*} [CommRing R]

/-- The coefficient reached in a zero-padded, right-shifted copy of Y. -/
def shifted (p : Plan) (y : Vec R) (i c : ℕ) : R :=
  if i ≤ c ∧ c - i < p.P then y (c-i) else 0

/-- Each tick contributes to all output positions in one frequency. -/
def scan (D : Dims) (p : Plan) (x y : Mem D) (c : ℕ) : ZMod D.q :=
  ∑ r ∈ range (p.P * p.T), digit (D := D) p.T (x (r / p.T)) (r % p.T) *
    (2 ^ (r % p.T) * shifted p y (r / p.T) c)

theorem scan_raw (p : Plan) (hk : p.T < D.K) (x y : Mem D)
    (hx : ∀ i < p.P, zabs (x i) < bias p.T) (c : ℕ) :
    scan D p x y c = raw p x y c := by
  rw [scan, altSumBlocks, raw]
  refine sum_congr rfl fun i hi => ?_
  have hs : ∀ d ∈ range p.T, (i * p.T + d) / p.T = i ∧ (i * p.T + d) % p.T = d := by
    intro d hd
    rw [mem_range] at hd
    rw [mul_comm, Nat.mul_add_div p.T_pos, Nat.div_eq_of_lt hd,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hd, add_zero]
    exact ⟨rfl,rfl⟩
  calc _ = (∑ d ∈ range p.T, (2 : ZMod D.q)^d * digit (D := D) p.T (x i) d) *
        shifted p y i c := by
          rw [sum_mul]
          refine sum_congr rfl fun d hd => ?_
          rw [(hs d hd).1, (hs d hd).2]
          ring
    _ = _ := by
      rw [reconstruct (D := D) p.T_pos hk (hx i (mem_range.mp hi)), shifted]
      split_ifs with h
      · rw [sum_eq_single_of_mem (c-i) (mem_range.mpr h.2)
          (fun j _ hj => ite_eq_right (by omega)), ite_eq_left (by omega)]
      · rw [mul_zero, sum_eq_zero]
        intro j hj
        rw [mem_range] at hj
        exact ite_eq_right (by omega)

/-- One complete inner pass, using the flat scan in place of the scalar grid. -/
def forward (p : Plan) (x : Vec R) := trans p false (chunk p x)

def stripes (D : Dims) (p : Plan) (x y : Mem D) (k c : ℕ) : ZMod D.q :=
  let v := scan D p (forward p x k) (forward p y k)
  v c + v (p.P + c)

def route (D : Dims) (p : Plan) (n : ℕ) (x y : Mem D) (i : ℕ) : ZMod D.q :=
  ((2 : ZMod D.q) ^ (D.K - 1)) ^ (p.l + 1) *
    fold3 n (spread p (trans p true (stripes D p x y))) i

theorem route_correct (p : Plan) {n : ℕ} (hn : n = p.B * p.m) (hk : p.T < D.K)
    (x y : Mem D) (hx : ∀ k i, zabs (forward p x k i) < bias p.T) :
    embed n n (route D p n x y) = embed n n x * embed n n y := by
  have he : stripes D p x y = freq p x y := by
    funext k c
    dsimp only [stripes]
    rw [scan_raw p hk _ _ (fun i _ => hx k i), scan_raw p hk _ _ (fun i _ => hx k i)]
    rfl
  unfold route
  rw [he, altEmbed_mul_left]
  have hr := altRoute p hn x y
  unfold result at hr
  rw [hr, mul_assoc, ← nsmul_eq_mul,
    ← Nat.cast_smul_eq_nsmul (ZMod D.q), smul_smul, altNormalize, one_smul]

theorem folded (p : Plan) (x : Vec R) : embed p.M p.M (diff p x) = view p x := by
  apply Negacyclic.ext
  funext i
  have hi := i.isLt
  rw [view, altCoeff _ _ _ (by omega), Plan.P, altCoeff _ _ _ le_rfl,
    ite_eq_left hi, ite_eq_right (by omega), sub_zero, ite_eq_left (by omega),
    ite_eq_left (by omega), diff]

def slot (D : Dims) (p a : Plan) (x y : Mem D) (i : ℕ) : ZMod D.q :=
  if i < p.M then route D a p.M (diff p x) (diff p y) i else 0

theorem slot_correct (p a : Plan) (hn : p.M = a.B * a.m) (hk : a.T < D.K)
    (x y : Mem D) (hx : ∀ k i, zabs (forward a (diff p x) k i) < bias a.T) :
    view p (slot D p a x y) = view p x * view p y := by
  have he : embed p.M p.M (diff p (slot D p a x y)) =
      embed p.M p.M (route D a p.M (diff p x) (diff p y)) := by
    unfold embed
    refine sum_congr rfl fun i hi => ?_
    rw [diff, slot, slot, ite_eq_left (mem_range.mp hi), ite_eq_right (by omega), sub_zero]
  rw [← folded, he, route_correct a hn hk _ _ hx, folded, folded]

def nested (D : Dims) (p a : Plan) (x y : Mem D) (k : ℕ) :=
  slot D p a (forward p x k) (forward p y k)

theorem outer_correct (p a : Plan) (hn : p.M = a.B * a.m) (hk : a.T < D.K)
    (x y : Mem D)
    (hx : ∀ j k i, zabs (forward a (diff p (forward p x j)) k i) < bias a.T)
    (s : ℕ) (hs : s < p.T) :
    view p (trans p true (nested D p a x y) s) = view p (result p x y s) := by
  rw [result, altTrans p true _ hs.le, altTrans p true _ hs.le]
  refine sum_congr rfl fun j _ => ?_
  rw [nested, slot_correct p a hn hk _ _ (hx j), freq, altCyclic]
  rfl

namespace Grid

def spanSize (S : ℕ) : Size := .pow2 (.add ell (.const (addr S + 5)))
def width (S : ℕ) : Size :=
  .mul 8 (.mul (.mul (.const (addr S + 16)) (.add .kappa 1))
    (.add (.const (addr S + 16)) (.mul 4 ell)))

theorem width_eq (S κ : ℕ) : (width S).evalK κ = (dims S κ).K := rfl
end Grid

/-! ## Execution in one frequency lane

A lane consists of the words at f, T+f, 2T+f, ... . Its active quotient
is a natural word. Removing the low bit before WordHalf performs exact
division, even though the machine halves modulo an odd number.
-/

theorem half_even (D : Dims) (n : ℕ) :
    (2 : ZMod D.q)^(D.K-1) * ((n : ZMod D.q) - (↑(n%2) : ZMod D.q)) =
      ((n / 2 : ℕ) : ZMod D.q) := by
  have he : (n : ZMod D.q) = ↑(n%2) + 2 * (↑(n/2) : ZMod D.q) := by
    simpa using congrArg (Nat.cast : ℕ → ZMod D.q) (Nat.mod_add_div n 2).symm
  rw [he, add_sub_cancel_left, ← mul_assoc, ← pow_succ, Nat.sub_add_cancel D.K_pos,
    altTwo_pow_K, one_mul]

def pulse (t r : ℕ) := (r+1) % t = 0

theorem pulse_iff {t i d : ℕ} (hd : d < t) : pulse t (i*t+d) ↔ d+1 = t := by
  unfold pulse
  rw [add_assoc, mul_comm i, Nat.mul_add_mod]
  rcases lt_or_eq_of_le (show d + 1 ≤ t from hd) with h|h
  · rw [Nat.mod_eq_of_lt h]
    omega
  · rw [h, Nat.mod_self]
    simp

theorem bias_bit {t d : ℕ} (hd : d < t) :
    slice 1 d (bias t) = if d+1 = t then 1 else 0 := by
  simp only [slice, one_mul, pow_one, bias]
  split_ifs with h
  · rw [← h, Nat.add_sub_cancel, Nat.div_self (by positivity)]
  · rw [show t-1 = d + (t-1-d) by omega, pow_add, Nat.mul_div_cancel_left _ (by positivity)]
    obtain ⟨e, he⟩ : ∃ e, t-1-d = e+1 := ⟨t-1-d-1, by omega⟩
    rw [he, pow_succ, Nat.mul_mod_left]

structure Lane (D : Dims) where
  queue : ℕ → ℕ
  live : ℕ
  base : Mem D
  scale : Mem D
  acc : Mem D

def push (v : Mem D) : Mem D
  | 0 => 0
  | c+1 => v c

def advance (D : Dims) (last : Bool) (s : Lane D) : Lane D :=
  let bit : ZMod D.q := ↑(s.live % 2) - (if last then 1 else 0)
  { queue := if last then fun j => s.queue (j+1) else s.queue
    live := if last then s.queue 1 else s.live / 2
    base := if last then push (D := D) s.base else s.base
    scale := if last then push (D := D) s.base else fun c => s.scale c + s.scale c
    acc := fun c => s.acc c + bit * s.scale c }

def encode (D : Dims) (p : Plan) (x : Mem D) (i : ℕ) :=
  if i < p.P then (x i + (bias p.T : ZMod D.q)).val else 0

def term (D : Dims) (p : Plan) (x y : Mem D) (r c : ℕ) :=
  digit (D := D) p.T (x (r / p.T)) (r % p.T) * (2^(r % p.T) * shifted p y (r / p.T) c)

def snapshot (D : Dims) (p : Plan) (x y : Mem D) (i d : ℕ) : Lane D where
  queue j := encode D p x (i+j)
  live := encode D p x i / 2^d
  base := shifted p y i
  scale c := 2^d * shifted p y i c
  acc c := ∑ r ∈ range (i*p.T+d), term D p x y r c

theorem legal_digit (x : ZMod D.q) (t d : ℕ) :
    zabs (digit (D := D) t x d) ≤ 16 := by
  have low_bound (n : ℕ) : zabs (↑(slice 1 d n) : ZMod D.q) ≤ 1 := by
    rw [← Int.cast_natCast]
    apply (zabs_intCast_le _).trans
    rw [Int.natAbs_natCast]
    have h : slice 1 d n < 2 := slice_lt 1 d n
    omega
  rw [digit, sub_eq_add_neg]
  apply (zabs_add_le _ _).trans
  rw [zabs_neg]
  exact (Nat.add_le_add (low_bound _) (low_bound _)).trans (by decide)

theorem push_shifted (p : Plan) (y : Mem D) (i : ℕ) :
    push (D := D) (shifted p y i) = shifted p y (i+1) := by
  funext c
  cases c with
  | zero => simp [push, shifted]
  | succ c => simp [push, shifted]

theorem update_lane (p : Plan) (x y : Mem D) {i d : ℕ} (hi : i < p.P) (hd : d < p.T) :
    advance D (decide (d+1 = p.T)) (snapshot D p x y i d) =
      if d+1 = p.T then snapshot D p x y (i+1) 0 else snapshot D p x y i (d+1) := by
  have ht : ∀ c, term D p x y (i*p.T+d) c =
      ((↑(encode D p x i / 2^d % 2) : ZMod D.q) - (if d+1 = p.T then 1 else 0)) *
      (2^d * shifted p y i c) := by
    intro c
    rw [term, mul_comm i, Nat.mul_add_div p.T_pos, Nat.div_eq_of_lt hd, add_zero,
      Nat.mul_add_mod, Nat.mod_eq_of_lt hd, digit, bias_bit hd, encode, ite_eq_left hi]
    simp [slice, apply_ite Nat.cast]
  by_cases h : d+1 = p.T
  · have he : (i+1)*p.T+0 = i*p.T+d+1 := by rw [Nat.succ_mul]; omega
    have heq : (fun j => encode D p x (i+(j+1))) = fun j => encode D p x (i+1+j) := by
      funext j; congr 1; omega
    simp only [h, decide_true, ite_true, advance, snapshot, push_shifted, pow_zero,
      Nat.div_one, one_mul, he, sum_range_succ, ht, heq]
  · simp only [h, decide_false, Bool.false_eq_true, ite_false, advance, snapshot,
      Nat.add_assoc, pow_succ, ← Nat.div_div_eq_div_mul, Lane.mk.injEq, true_and]
    constructor
    · funext c
      ring
    · funext c
      rw [← add_assoc, sum_range_succ, ht, ite_eq_right h]

def laneRun (D : Dims) (p : Plan) (x y : Mem D) : ℕ → Lane D
  | 0 => snapshot D p x y 0 0
  | r+1 => advance D (decide ((r+1) % p.T = 0)) (laneRun D p x y r)

theorem lane_iter (p : Plan) (x y : Mem D) (i : ℕ) (hi : i ≤ p.P) :
    laneRun D p x y (i*p.T) = snapshot D p x y i 0 := by
  induction i with
  | zero => simp [laneRun]
  | succ i ih =>
    have step : ∀ d < p.T, laneRun D p x y (i*p.T+d+1) =
        if d+1 = p.T then snapshot D p x y (i+1) 0 else snapshot D p x y i (d+1) := by
      intro d hd
      induction d with
      | zero =>
        rw [laneRun, ← update_lane p x y hi hd]
        have h := pulse_iff (i := i) hd
        unfold pulse at h
        simp only [h, ih (by omega)]
      | succ d ihd =>
        rw [add_assoc] at ihd
        rw [laneRun, ihd (by omega), ite_eq_right (by omega), ← update_lane p x y hi hd]
        have h := pulse_iff (i := i) hd
        unfold pulse at h
        simp only [h]
    have hp := p.T_pos
    have h := step (p.T-1) (by omega)
    rw [add_assoc, Nat.sub_add_cancel hp, ite_eq_left rfl, ← Nat.succ_mul] at h
    exact h

theorem lane_correct (p : Plan) (x y : Mem D) (c : ℕ) :
    (laneRun D p x y (p.P*p.T)).acc c = scan D p x y c := by
  rw [lane_iter p x y _ le_rfl]
  rfl

theorem barrel_bound {d : ℕ} {s c n : ℕ} (hs : s < d)
    (hc : c < n) (hn : 2^d ≤ 2*n) : 2^s+c < 2*n := by
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) (show s+1 ≤ d from hs)
  rw [pow_succ] at he
  omega

theorem span_power (S κ : ℕ) :
    (Grid.spanSize S).evalK κ = 2 ^ ((altPlan S κ).l + (addr S+5)) := rfl

/-! ## Power-of-two shifts on a zero-extended window

Each stage is a scan with stride one and fixed displacement 2^d.
The two directions realize a cyclic shift by adding the wrapped part.
-/

def slideAt (rightward : Bool) (a : ℕ) (v : Vec R) (c : ℕ) :=
  if rightward then (if a ≤ c then v (c-a) else 0) else v (a+c)

theorem slide_add (b : Bool) (a e : ℕ) (v : Vec R) :
    slideAt b e (slideAt b a v) = slideAt b (a+e) v := by
  funext c
  cases b
  · simp [slideAt, add_assoc]
  · simp only [slideAt, ite_true]
    split_ifs <;> first | rfl | omega | congr 1; omega

def barrel (b : Bool) (offset : ℕ) (v : Vec R) : ℕ → Vec R
  | 0 => v
  | d+1 =>
      if slice 1 d offset = 0 then barrel b offset v d
      else slideAt b (2^d) (barrel b offset v d)

theorem barrel_read (b : Bool) (offset : ℕ) (v : Vec R) (d : ℕ) :
    barrel b offset v d = slideAt b (∑ j ∈ range d, 2^j * slice 1 j offset) v := by
  induction d with
  | zero => funext c; cases b <;> simp [barrel, slideAt]
  | succ d ih =>
    rw [barrel, sum_range_succ, ih]
    have h : slice 1 d offset < 2 := slice_lt 1 d offset
    rcases (show slice 1 d offset = 0 ∨ slice 1 d offset = 1 by omega)
      with hh|hh <;> simp [hh, slide_add]

theorem barrel_end (b : Bool) {offset d : ℕ} (h : offset < 2^d) (v : Vec R) :
    barrel b offset v d = slideAt b offset v := by
  rw [barrel_read]
  have he := Wide.sum_radix_carry offset 2 d
  rw [Nat.div_eq_of_lt h, mul_zero, add_zero] at he
  simp only [slice, one_mul, pow_one, he]

theorem barrel_rotate (p : Plan) (inv : Bool) {k : ℕ} (hk : k < p.T) (v : Vec R)
    (hz : ∀ c, p.P ≤ c → v c = 0) {c : ℕ} (_hc : c < p.P) :
    slideAt (!inv) (k*p.step) v c + slideAt inv (p.P-k*p.step) v c =
      rotate p inv k v c := by
  have ha := p.shift_lt hk
  cases inv
  · simp only [Bool.not_false, slideAt, rotate, Bool.false_eq_true, ite_true, ite_false, right]
    by_cases h : c < k*p.step
    · rw [ite_eq_left h, ite_eq_right (by omega), zero_add]
      congr 1; omega
    · rw [ite_eq_right h, ite_eq_left (by omega), hz (p.P-k*p.step+c) (by omega), add_zero]
  · simp only [Bool.not_true, slideAt, rotate, Bool.false_eq_true, ite_true, ite_false, left]
    by_cases h : c + k*p.step < p.P
    · rw [ite_eq_left h, ite_eq_right (by omega), add_zero, add_comm]
    · rw [ite_eq_right h, ite_eq_left (by omega), hz _ (by omega), zero_add]
      congr 1; omega

theorem mask_value (a c : ℕ) :
    slideAt true a (fun _ => (1 : R)) c = if c < a then 0 else 1 := by
  simp only [slideAt, ite_true]
  split_ifs <;> first | rfl | omega

theorem padded_chunk (p : Plan) (v : Vec R) (j c : ℕ) :
    (if c < p.m then slideAt false (j*p.m)
      (fun u => if u < p.B*p.m then v u else 0) c else 0) = chunk p v j c := by
  simp only [slideAt, Bool.false_eq_true, ite_false, chunk]
  by_cases h : j < p.B
  · have := Nat.mul_le_mul_right p.m (show j+1 ≤ p.B from h)
    rw [Nat.succ_mul] at this
    split_ifs <;> first | rfl | omega
  · have := Nat.mul_le_mul_right p.m (le_of_not_gt h)
    split_ifs <;> first | rfl | omega

theorem span_lt_modulus (S κ : ℕ) : (Grid.spanSize S).evalK κ < (dims S κ).q := by
  have hl : (altPlan S κ).l ≤ κ := Nat.clog_le_of_le_pow Nat.lt_two_pow_self
  have hk := altK_ge S κ
  have ha : 8 * (addr S + 16) ≤ (dims S κ).K :=
    Nat.mul_le_mul_left 8 ((addr_add_le_unit S κ).trans (unit_le_volume S κ))
  rw [span_power]
  have h := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show (altPlan S κ).l + (addr S + 5) + 2 ≤ (dims S κ).K by omega)
  rw [pow_add, show 2^2 = 4 by decide] at h
  have := Nat.two_pow_pos ((altPlan S κ).l + (addr S+5))
  unfold Dims.q
  omega

theorem stripe_lt {p : Plan} {c f : ℕ} (hc : c < p.P) (hf : f < p.T) :
    c*p.T + f < p.P*p.T := by
  have h := Nat.mul_le_mul_right p.T (show c+1 ≤ p.P from hc)
  rw [Nat.succ_mul] at h
  omega

theorem flat_coordinates (p : Plan) (c : ℕ) {f : ℕ} (hf : f < p.T) :
    (c*p.T + f)/p.T = c ∧ (c*p.T + f)%p.T = f := by
  rw [mul_comm, Nat.mul_add_div p.T_pos, Nat.div_eq_of_lt hf, add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt hf]
  exact ⟨rfl, rfl⟩

/-- Output after all ticks and the final wrap in the interleaved grid. -/
def readLane (D : Dims) (p : Plan) (x y : Mem D) (k c : ℕ) : ZMod D.q :=
  let s := laneRun D p (forward p x k) (forward p y k) (p.P*p.T)
  s.acc c + s.acc (p.P + c)

theorem readLane_eq (p : Plan) (x y : Mem D) :
    readLane D p x y = stripes D p x y := by
  funext k c
  simp only [readLane, lane_correct, stripes]

/-- Exact public dimensions recovered by repeated WordHalf.
Each equation is in the coefficient ring, with no truncation assumptions. -/
theorem recover (D : Dims) (p : Plan) :
    let h := (2 : ZMod D.q) ^ (D.K-1)
    h^(p.l+1) * ↑(p.P*p.T) = (p.P : ZMod D.q) ∧
    h^(p.l+1) * ↑p.P = (p.step : ZMod D.q) ∧
    h * ↑p.P = (p.M : ZMod D.q) ∧ h * ↑p.M = (p.m : ZMod D.q) := by
  intro h
  have h2 : h * 2 = 1 := by
    unfold h
    rw [← pow_succ, Nat.sub_add_cancel D.K_pos, altTwo_pow_K]
  have divT (n : ℕ) : h^(p.l+1) * ↑(n*p.T) = (n : ZMod D.q) := by
    rw [mul_comm n, Nat.cast_mul, ← mul_assoc, show h^(p.l+1) * p.T = 1 from altNormalize p D,
      one_mul]
  refine ⟨divT _, ?_, ?_, ?_⟩
  · simpa only [p.shift_P] using divT p.step
  · rw [Plan.P, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, h2, one_mul]
  · rw [Plan.M, Nat.cast_mul, Nat.cast_ofNat, ← mul_assoc, h2, one_mul]

/-! ## Padded vector execution of a complete slot -/

/-- The accumulation buffer is padded back to zero after each rotation. -/
def padded (p : Plan) (d : ℕ) (inv : Bool) (rows : ℕ → Vec R) (k : ℕ) : ℕ → Vec R
  | 0 => fun _ => 0
  | j+1 =>
    let v := fun i => if i < p.P then padded p d inv rows k j i + rows j i else 0
    fun i => if i < p.P then
      barrel (!inv) (k*p.step) v d i + barrel inv (p.P-k*p.step) v d i else 0

theorem padded_horner (p : Plan) {d : ℕ} (hd : p.P < 2^d) (inv : Bool)
    (rows src : ℕ → Vec R) (hr : ∀ j < p.T, ∀ i < p.P, rows j i = src j i)
    {k : ℕ} (hk : k < p.T) {j : ℕ} (hj : j ≤ p.T) (c : ℕ) (hc : c < p.P) :
    padded p d inv rows k j c = horner p inv src k j c := by
  induction j generalizing c with
  | zero => rfl
  | succ j ih =>
    let v := fun i => if i < p.P then padded p d inv rows k j i + rows j i else 0
    have ha := p.shift_lt hk
    have hv : ∀ i < p.P, v i = horner p inv src k j i + src j i := by
      intro i hi
      simp only [v, ite_eq_left hi, ih (by omega) i hi, hr j hj i hi]
    have hz : ∀ i, p.P ≤ i → v i = 0 := fun i hi => ite_eq_right (not_lt.mpr hi)
    simp only [padded, ite_eq_left hc]
    rw [barrel_end _ (ha.trans hd),
      barrel_end _ (lt_of_le_of_lt (Nat.sub_le _ _) hd), barrel_rotate p inv hk v hz hc, horner]
    cases inv <;> simp only [rotate, left, right, Bool.false_eq_true, ite_false, ite_true] <;>
      apply hv <;> split <;> omega

/-- Signed scatter as one positive shift per row. -/
def deposit (p : Plan) (d : ℕ) (z : ℕ → Vec R) (c : ℕ) : R :=
  ∑ s ∈ range p.T, barrel true (s*p.m)
    (fun i => if i < p.M then z s i - barrel false p.M (z s) d i else 0) d c

theorem deposit_eq (p : Plan) {d : ℕ} (hd : p.P < 2^d) (ht : p.T*p.m ≤ 2^d)
    (z v : ℕ → Vec R) (hz : ∀ s < p.T, ∀ i < p.P, z s i = v s i) :
    deposit p d z = spread p v := by
  funext c
  rw [deposit, spread]
  refine sum_congr rfl fun s hs => ?_
  rw [mem_range] at hs
  have hb := lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right hs p.m_pos) ht
  have he : p.P = 2*p.M := rfl
  rw [barrel_end true hb, barrel_end false (by omega : p.M < 2^d)]
  simp only [slideAt, ite_true, Bool.false_eq_true, ite_false]
  by_cases h : s*p.m ≤ c ∧ c-s*p.m < p.M
  · rw [ite_eq_left h.1, ite_eq_left h.2, hz s hs _ (by omega), hz s hs _ (by omega),
      sum_eq_single_of_mem (c-s*p.m) (mem_range.mpr h.2) (fun i _ hi => ite_eq_right (by omega)),
      ite_eq_left (by omega), diff]
  · rw [sum_eq_zero]
    · split_ifs <;> first | rfl | omega
    · intro i hi
      rw [mem_range] at hi
      exact ite_eq_right (by omega)

/-- Read the zero-padded forward buffers, execute all digit ticks, and fold. -/
def streamed (D : Dims) (p : Plan) (d : ℕ) (x y : Mem D) (k c : ℕ) :=
  let f := fun u => padded p d false (chunk p u) k p.T
  let s := laneRun D p (f x) (f y) (p.P*p.T)
  s.acc c + s.acc (p.P+c)

theorem streamed_eq (p : Plan) {d : ℕ} (hd : p.P < 2^d) (x y : Mem D)
    {k : ℕ} (hk : k < p.T) (c : ℕ) :
    streamed D p d x y k c = stripes D p x y k c := by
  let f := fun u : Mem D => padded p d false (chunk p u) k p.T
  have h (u : Mem D) : ∀ i < p.P, f u i = forward p u k i :=
    padded_horner p hd false _ _ (fun _ _ _ _ => rfl) hk le_rfl
  have e (a : ℕ) : (laneRun D p (f x) (f y) (p.P*p.T)).acc a =
      scan D p (forward p x k) (forward p y k) a := by
    rw [lane_correct, scan, scan]
    refine sum_congr rfl fun r hr => ?_
    have hi := (Nat.div_lt_iff_lt_mul p.T_pos).mpr (mem_range.mp hr)
    rw [h x _ hi, shifted, shifted]
    split_ifs with hc
    · rw [h y _ hc.2]
    · rfl
  exact congrArg₂ (· + ·) (e c) (e (p.P+c))

def slotProgram (D : Dims) (p a : Plan) (d : ℕ) (x y : Mem D) (i : ℕ) : ZMod D.q :=
  let rows := streamed D a d (diff p x) (diff p y)
  let z := fun k => padded a d true rows k a.T
  if i < p.M then ((2 : ZMod D.q)^(D.K-1))^(a.l+1) *
    fold3 p.M (deposit a d z) i else 0

theorem slotProgram_eq (D : Dims) (p a : Plan) {d : ℕ} (hd : a.P*a.T = 2^d)
    (x y : Mem D) : slotProgram D p a d x y = slot D p a x y := by
  have ht : a.T = 2*a.B := rfl
  have hT := a.B_pos
  have ha : a.P < 2^d := by
    rw [← hd]
    exact lt_mul_of_one_lt_right a.P_pos (by omega)
  have hb : a.T*a.m ≤ 2^d := by
    rw [← hd, mul_comm a.P]
    exact Nat.mul_le_mul_left _ (by unfold Plan.P Plan.M; omega)
  let x' := diff p x
  let y' := diff p y
  have hz : ∀ k < a.T, ∀ i < a.P,
      padded a d true (streamed D a d x' y') k a.T i =
        trans a true (stripes D a x' y') k i :=
    fun _ hk => padded_horner a ha true _ _
      (fun _ hj i _ => streamed_eq a ha x' y' hj i) hk le_rfl
  funext i
  dsimp only [slotProgram, slot, route]
  rw [deposit_eq a ha hb _ _ hz]

/-! ## Routing the grid between the outer passes

PX, PY and PZ are the three consecutive slot arrays, each with ft*fp
coefficients. U is a word with value one. All the remaining buffers
are private scratch. Each shift has a public displacement held as a
K-bit word. Padding each logical vector to F makes all scan lengths
expressible, even when P is not a size expression.
-/
namespace Slots
open Grid

def n (S : ℕ) : Size := .pow2 (.add ell (.const (addr S + 2)))
def lgF (S : ℕ) : Size := .add ell (.const (addr S + 5))
def lgT : Size := .add (.clog2 (.add ell 8)) 1

end Slots
end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Stripes

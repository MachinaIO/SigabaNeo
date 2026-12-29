import PE.ExpLUT.CoeffFFT

/-!
# Full-bank radix-two passes

Reverse the input row bits once. At depth k the low k bits are natural-order
frequencies. The high bits specify the remaining input residue in reverse
order. Each butterfly reads the same old bank for both of its operands.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.FlatFFT
open CoeffFFT

variable {R : Type*} [CommRing R] (p : Plan)

theorem bank_at {n j i : ℕ} (x : ℕ → Vec R) (hj : j < n) (hi : i < p.P) :
    bank p n x j i = x j i := by
  rw [bank, tab_at _ _ hj, tab_at _ _ hi]

def rev : ℕ → ℕ → ℕ
  | 0, _ => 0
  | h+1, j => rev h (j/2) + 2^h * (j%2)

theorem rev_lt (h j : ℕ) : rev h j < 2^h := by
  induction h generalizing j with
  | zero => simp [rev]
  | succ h ih =>
    rw [rev, pow_succ]
    have := ih (j/2)
    rcases Nat.mod_two_eq_zero_or_one j with e | e <;> rw [e] <;> simp <;> omega

/-- Source with row bit k cleared or set. -/
def src (k b j : ℕ) := (j / 2^(k+1) * 2 + b) * 2^k + j % 2^k

theorem src_eq (k b u : ℕ) {j : ℕ} (hj : j < 2^(k+1)) :
    src k b (u*2^(k+1) + j) = (u*2+b)*2^k + j%2^k := by
  unfold src
  rw [mul_comm u, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hj, add_zero,
    Nat.add_comm (2^(k+1)*u), pow_succ, mul_assoc, Nat.add_mul_mod_self_left]

/-! ## Row moves

A gate pulls from either the same row or its neighbor at the given bit.
The scan is simultaneous. Pull indices compose in reverse execution order.
-/

structure Gate where
  bit : ℕ
  mask : ℕ → Bool

def Gate.read (g : Gate) (j : ℕ) :=
  if g.mask j then j ^^^ 2^g.bit else j

def pull (gs : List Gate) (j : ℕ) := gs.foldr Gate.read j

def scan (n : ℕ) (x : ℕ → Vec R) (g : Gate) :=
  bank p (2^n) fun j => x (g.read j)

def route (n : ℕ) (gs : List Gate) (x : ℕ → Vec R) :=
  gs.foldl (scan p n) x

def Fits (n : ℕ) (gs : List Gate) := ∀ g ∈ gs, g.bit < n

theorem Gate.lt {n j : ℕ} {g : Gate} (hg : g.bit < n) (hj : j < 2^n) :
    g.read j < 2^n := by
  unfold Gate.read
  split
  · exact Nat.xor_lt_two_pow hj (Nat.pow_lt_pow_right (by decide) hg)
  · exact hj

theorem Gate.bit_read (g : Gate) (j i : ℕ) :
    (g.read j).testBit i =
      if i = g.bit then j.testBit i ^^ g.mask j else j.testBit i := by
  unfold Gate.read
  by_cases h : i = g.bit
  · subst i
    cases g.mask j <;> simp [Nat.testBit_xor]
  · simp [h, apply_ite (fun z : ℕ => z.testBit i), Nat.testBit_xor,
      Ne.symm h]

theorem pull_lt {n j : ℕ} {gs : List Gate} (hg : Fits n gs) (hj : j < 2^n) :
    pull gs j < 2^n := by
  induction gs with
  | nil => exact hj
  | cons g gs ih =>
    exact Gate.lt (hg g (by simp)) (ih fun a ha => hg a (by simp [ha]))

theorem route_at {n j i : ℕ} {gs : List Gate} (hg : Fits n gs) (x : ℕ → Vec R)
    (hj : j < 2^n) (hi : i < p.P) :
    route p n gs x j i = x (pull gs j) i := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    have h : Fits n gs := fun a ha => hg a (by simp [ha])
    change route p n gs (scan p n x g) j i = _
    rw [ih h, scan, bank_at p _ (pull_lt h hj) hi]
    rfl

theorem bit_low {k i l : ℕ} (hl : l < 2^k) (hi : i < k) (u : ℕ) :
    (u * 2^k + l).testBit i = l.testBit i := by
  have h := Nat.testBit_mod_two_pow (u * 2^k + l) k i
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hl,
    decide_eq_true hi, Bool.true_and] at h
  rw [Nat.add_comm]
  exact h.symm

theorem bit_high {k i l : ℕ} (hl : l < 2^k) (hi : k ≤ i) (u : ℕ) :
    (u * 2^k + l).testBit i = u.testBit (i-k) := by
  have h := Nat.testBit_div_two_pow (n := k) (u * 2^k + l) (i-k)
  rw [Nat.sub_add_cancel hi, mul_comm u, Nat.mul_add_div (Nat.two_pow_pos _),
    Nat.div_eq_of_lt hl, add_zero] at h
  rw [mul_comm u]
  exact h.symm

/-- A broadcast onto both outputs of a pair. -/
def broadcast (k : ℕ) (b : Bool) : Gate :=
  ⟨k, fun j => j.testBit k ^^ b⟩

theorem broadcast_eq (k j : ℕ) (b : Bool) :
    (broadcast k b).read j = src k b.toNat j := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Gate.bit_read]
  unfold broadcast src
  have hm := Nat.mod_lt j (Nat.two_pow_pos k)
  by_cases h : i < k
  · rw [bit_low hm h, Nat.testBit_mod_two_pow]
    simp [h, h.ne]
  rw [bit_high hm (le_of_not_gt h)]
  by_cases he : i = k
  · subst i
    simp only [Nat.sub_self, Nat.testBit_zero]
    cases b <;> cases j.testBit k <;> simp [Nat.add_mod]
  · have hs : i-k = (i-(k+1))+1 := by omega
    have e : (j/2^(k+1)*2+b.toNat)/2 = j/2^(k+1) := by cases b <;> simp; omega
    simp only [ite_eq_right he, hs, Nat.testBit_add_one, e, Nat.testBit_div_two_pow,
      Nat.sub_add_cancel (show k+1 ≤ i by omega)]

theorem rev_bit {n i : ℕ} (hi : i < n) (j : ℕ) :
    (rev n j).testBit i = j.testBit (n-1-i) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    rw [rev, add_comm, mul_comm (2^n)]
    by_cases h : i < n
    · rw [bit_low (rev_lt _ _) h, ih h, ← Nat.testBit_add_one]
      congr 1
      omega
    · have e : i = n := by omega
      subst i
      rw [bit_high (rev_lt _ _) le_rfl]
      simp [Nat.testBit_zero]

def controlled (d c : ℕ) : Gate := ⟨d, fun j => j.testBit c⟩

def exchange (d c : ℕ) := [controlled d c, controlled c d, controlled d c]

theorem exchange_bit {d c : ℕ} (h : d ≠ c) (j i : ℕ) :
    (pull (exchange d c) j).testBit i =
      j.testBit (if i = d then c else if i = c then d else i) := by
  simp only [exchange, pull, List.foldr_cons, List.foldr_nil, Gate.bit_read, controlled]
  by_cases h1 : i = d
  · subst i
    cases hd : j.testBit d <;> cases hc : j.testBit c <;> simp [h, Ne.symm h, hc]
  by_cases h2 : i = c
  · subst i
    cases hd : j.testBit d <;> cases hc : j.testBit c <;> simp [Ne.symm h, hd]
  simp [h1, h2]

def mirrors (n t : ℕ) := (List.range t).flatMap fun d => exchange d (n-1-d)

theorem mirrors_fits {n t : ℕ} (ht : 2*t ≤ n) : Fits n (mirrors n t) := by
  intro g hg
  obtain ⟨d, hd, hg⟩ := List.mem_flatMap.mp hg
  rw [List.mem_range] at hd
  simp only [exchange, List.mem_cons, List.not_mem_nil, or_false] at hg
  rcases hg with rfl | rfl | rfl <;> simp only [controlled] <;> omega

theorem mirrors_bit {n t i : ℕ} (ht : 2*t ≤ n) (hi : i < n) (j : ℕ) :
    (pull (mirrors n t) j).testBit i =
      j.testBit (if i < t ∨ n-t ≤ i then n-1-i else i) := by
  induction t generalizing j with
  | zero => simp [pull, mirrors, hi.not_ge]
  | succ t ih =>
    have h : mirrors n (t+1) = mirrors n t ++ exchange t (n-1-t) := by
      simp [mirrors, List.range_succ]
    rw [h, show pull (mirrors n t ++ exchange t (n-1-t)) j =
        pull (mirrors n t) (pull (exchange t (n-1-t)) j) by simp [pull],
      ih (by omega), exchange_bit (by omega)]
    congr 1
    split_ifs <;> omega

theorem mirrors_eq {n j : ℕ} (hj : j < 2^n) : pull (mirrors n (n/2)) j = rev n j := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < n
  · rw [mirrors_bit (by omega) hi, rev_bit hi]
    congr 1
    split <;> omega
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi)
  rw [Nat.testBit_lt_two_pow ((pull_lt (mirrors_fits (by omega)) hj).trans_le h),
    Nat.testBit_lt_two_pow ((rev_lt _ _).trans_le h)]

theorem low_any (j d : ℕ) :
    (List.range d).any j.testBit = decide (j%2^d ≠ 0) := by
  rw [Bool.eq_iff_iff, List.any_eq_true, decide_eq_true_eq]
  constructor
  · rintro ⟨i, hi, hb⟩ he
    have h := Nat.testBit_mod_two_pow j d i
    rw [he, Nat.zero_testBit, decide_eq_true (List.mem_range.mp hi), hb] at h
    contradiction
  · intro hn
    by_contra no
    apply hn
    refine Nat.eq_of_testBit_eq fun i => ?_
    rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
    by_cases hi : i < d
    · have e : j.testBit i ≠ true := fun he => no ⟨i, List.mem_range.mpr hi, he⟩
      simp [e]
    · simp [hi]

/-- Negating a frequency modulo 2^n toggles bit d precisely when
some lower bit is set. Execute from low to high, so that the pull
index encounters the high flips first. -/
def negateGate (d : ℕ) : Gate := ⟨d, fun j => (List.range d).any j.testBit⟩

/-- Bit zero is already correct, even at length one. -/
def negation (n : ℕ) := (List.range (n-1)).map fun d => negateGate (d+1)

theorem negation_fits (n : ℕ) : Fits n (negation n) := by
  intro g hg
  obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hg
  rw [List.mem_range] at hd
  change d+1 < n
  omega

theorem negation_bit {d n : ℕ} (hd : d < n) (j : ℕ) :
    (pull (negation n) j).testBit d = (j.testBit d ^^ decide (j%2^d ≠ 0)) := by
  induction n generalizing j with
  | zero => omega
  | succ n ih =>
    by_cases hn : n = 0
    · subst n
      have he : d = 0 := by omega
      simp [he, negation, pull, Nat.mod_one]
    let y := (negateGate n).read j
    have e : pull (negation (n+1)) j = pull (negation n) y := by
      have h : negation (n+1) = negation n ++ [negateGate n] := by
        unfold negation
        rw [show n+1-1 = n-1+1 by omega, List.range_succ, List.map_append]
        simp [Nat.sub_add_cancel (show 1 ≤ n by omega)]
      simp [h, pull, y]
    rw [e]
    by_cases h : d = n
    · subst d
      have same (gs : List Gate) (hf : Fits n gs) : (pull gs y).testBit n = y.testBit n := by
        induction gs with
        | nil => rfl
        | cons g gs ih' =>
          change (g.read (pull gs y)).testBit n = _
          rw [Gate.bit_read, ite_eq_right (hf g (by simp)).ne',
            ih' (fun a ha => hf a (by simp [ha]))]
      rw [same _ (negation_fits _)]
      simp [y, Gate.bit_read, negateGate, low_any]
    · have eq (i : ℕ) (hi : i ≤ d) : y.testBit i = j.testBit i := by
        rw [show y = (negateGate n).read j from rfl, Gate.bit_read,
          ite_eq_right (show i ≠ (negateGate n).bit by change i ≠ n; omega)]
      have hm : y%2^d = j%2^d := by
        refine Nat.eq_of_testBit_eq fun i => ?_
        rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
        by_cases hi : i < d
        · rw [eq i hi.le]
        · simp [hi]
      rw [ih (by omega), eq d le_rfl, hm]

theorem bit_threshold (j d : ℕ) :
    j.testBit d = decide (2^d ≤ j % 2^(d+1)) := by
  rw [Nat.testBit_eq_decide_div_mod_eq, pow_succ, ← Nat.mod_mul_right_div_self]
  have h := Nat.mod_lt (j / 2^d) (by decide : 0 < 2)
  rw [← Nat.mod_mul_right_div_self] at h
  have e : 1 ≤ j % (2^d*2) / 2^d ↔ 2^d ≤ j % (2^d*2) := by
    rw [Nat.le_div_iff_mul_le (Nat.two_pow_pos d), one_mul]
  apply decide_eq_decide.mpr
  rw [← e]
  omega

theorem neg_mod_bit {j n d : ℕ} (hj : j < 2^n) (hd : d < n) :
    ((2^n-j)%2^n).testBit d = (j.testBit d ^^ decide (j%2^d ≠ 0)) := by
  rw [Nat.testBit_mod_two_pow, decide_eq_true hd, Bool.true_and, bit_threshold, bit_threshold]
  let m := 2^(d+1)
  let a := j%m
  let b := (2^n-j)%m
  have hp : 0 < m := Nat.two_pow_pos _
  have ha : a < m := Nat.mod_lt _ hp
  have hb : b < m := Nat.mod_lt _ hp
  have hm : (a+b)%m = 0 := by
    unfold a b
    rw [← Nat.add_mod, Nat.add_sub_of_le hj.le]
    exact Nat.mod_eq_zero_of_dvd (pow_dvd_pow 2 hd)
  have hs : a+b = 0 ∨ a+b = m := by
    by_cases h : a+b < m
    · rw [Nat.mod_eq_of_lt h] at hm
      exact Or.inl hm
    · rw [Nat.mod_eq_sub_mod (le_of_not_gt h), Nat.mod_eq_of_lt (by omega)] at hm
      omega
  have hr : m = 2^d*2 := pow_succ _ _
  have h0 : j%2^d ≠ 0 ↔ a ≠ 0 ∧ a ≠ 2^d := by
    have h : a%2^d = j%2^d := Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega : d ≤ d+1))
    rw [← h]
    by_cases he : a < 2^d
    · rw [Nat.mod_eq_of_lt he]
      omega
    · rw [Nat.mod_eq_sub_mod (le_of_not_gt he), Nat.mod_eq_of_lt (by omega)]
      omega
  change decide (2^d ≤ b) = (decide (2^d ≤ a) ^^ decide (j%2^d ≠ 0))
  have hx (x y : Bool) : (x ^^ y) = true ↔ ¬(x = true ↔ y = true) := by
    cases x <;> cases y <;> decide
  rw [Bool.eq_iff_iff, hx]
  simp only [decide_eq_true_eq, h0]
  omega

theorem negation_eq {n j : ℕ} (hj : j < 2^n) :
    pull (negation n) j = (2^n-j)%2^n := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  by_cases hi : i < n
  · rw [negation_bit hi, neg_mod_bit hj hi]
  have h := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hi)
  rw [Nat.testBit_lt_two_pow ((pull_lt (negation_fits n) hj).trans_le h),
    Nat.testBit_lt_two_pow ((Nat.mod_lt _ (Nat.two_pow_pos n)).trans_le h)]

/-! ## Full-bank execution -/

def twiddle (n a k j : ℕ) := a * 2^(n-(k+1)) * (j % 2^(k+1))

theorem twiddle_lt {n a k : ℕ} (ha : a*2^n ≤ p.T) (hk : k < n) (j : ℕ) :
    twiddle n a k j < p.T := by
  by_cases hz : a = 0
  · simpa [twiddle, hz] using p.T_pos
  unfold twiddle
  apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left
    (Nat.mod_lt j (Nat.two_pow_pos (k+1))) (by positivity))
  rw [mul_assoc, ← pow_add, Nat.sub_add_cancel hk]
  exact ha

/-- The two scans share the old bank. Rotate the odd copy and add. -/
def stage (n a k : ℕ) (x : ℕ → Vec R) : ℕ → Vec R :=
  let even := scan p n x (broadcast k false)
  let odd := scan p n x (broadcast k true)
  let shifted := bank p (2^n) fun j => rotate p false (twiddle n a k j) (odd j)
  bank p (2^n) fun j i => even j i + shifted j i

/-- First k merges of an n-bit transform. -/
def run (n a : ℕ) (x : ℕ → Vec R) (k : ℕ) :=
  (List.range k).foldl (fun z d => stage p n a d z)
    (route p n (mirrors n (n/2)) x)

theorem run_succ (n a : ℕ) (x : ℕ → Vec R) (k : ℕ) :
    run p n a x (k+1) = stage p n a k (run p n a x k) := by
  simp [run, List.range_succ]

theorem row_lt {h k u j : ℕ} (hu : u < 2^h) (hj : j < 2^k) :
    u*2^k+j < 2^(h+k) := by
  rw [pow_add]
  have e := Nat.mul_le_mul_right (2^k) hu
  rw [Nat.succ_mul] at e
  omega

omit [CommRing R] in
theorem rotate_congr {d i : ℕ} (hd : d < p.T) (hi : i < p.P)
    {x y : Vec R} (he : ∀ t < p.P, x t = y t) :
    rotate p false d x i = rotate p false d y i := by
  have := p.shift_lt hd
  change x (if i < d*p.step then i+p.P-d*p.step else i-d*p.step) = y _
  apply he
  split <;> omega

theorem stage_at {n a k : ℕ} (ha : a*2^n ≤ p.T) (hk : k < n) (x : ℕ → Vec R)
    {j i : ℕ} (hj : j < 2^n) (hi : i < p.P) :
    stage p n a k x j i =
      x (src k 0 j) i + rotate p false (twiddle n a k j) (x (src k 1 j)) i := by
  rw [stage, bank_at p _ hj hi, bank_at p _ hj hi, scan, bank_at p _ hj hi, broadcast_eq]
  apply congrArg (_ + ·)
  apply rotate_congr p (twiddle_lt p ha hk j) hi
  intro t ht
  rw [scan, bank_at p _ hj ht, broadcast_eq]
  rfl

theorem run_zero (n a : ℕ) (x : ℕ → Vec R) {j i : ℕ} (hj : j < 2^n) (hi : i < p.P) :
    run p n a x 0 j i = x (rev n j) i := by
  change route p n (mirrors n (n/2)) x j i = _
  rw [route_at p (mirrors_fits (by omega)) x hj hi, mirrors_eq hj]

theorem run_at (n a : ℕ) (ha : a*2^n ≤ p.T) (x : ℕ → Vec R)
    (k h : ℕ) (hn : n = h+k) {u j i : ℕ}
    (hu : u < 2^h) (hj : j < 2^k) (hi : i < p.P) :
    run p n a x k (u*2^k+j) i =
      fft p k (a*2^h) (fun t => x (t*2^h + rev h u)) j i := by
  induction k generalizing h u j i with
  | zero =>
    have hj0 : j = 0 := by simp at hj; omega
    simp only [hj0, pow_zero, mul_one, add_zero, fft, run_zero p _ _ _ hu hi,
      bank_at p _ (show 0 < 1 by decide) hi, zero_mul, zero_add, hn]
  | succ k ih =>
    have hn' : n = (h+1)+k := by omega
    have hv : u*2^(k+1)+j < 2^n := hn.symm ▸ row_lt hu hj
    have hm : j%2^k < 2^k := Nat.mod_lt _ (Nat.two_pow_pos _)
    have he : u*2+0 < 2^(h+1) := by rw [pow_succ]; omega
    have ho : u*2+1 < 2^(h+1) := by rw [pow_succ]; omega
    have hd : a*2^h*j < p.T := by
      by_cases hz : a = 0
      · simpa [hz] using p.T_pos
      apply lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hj (by positivity))
      rw [mul_assoc, ← pow_add, ← hn]
      exact ha
    have ee : (fun t => x (t * 2^(h+1) + rev (h+1) (u*2+0))) =
        (fun t => x (t*2 * 2^h + rev h u)) := by
      funext t
      rw [rev, show (u*2+0)/2 = u by omega, show (u*2+0)%2 = 0 by omega, pow_succ']
      simp [mul_assoc]
    have eo : (fun t => x (t * 2^(h+1) + rev (h+1) (u*2+1))) =
        (fun t => x ((t*2+1) * 2^h + rev h u)) := by
      funext t
      rw [rev, show (u*2+1)/2 = u by omega, show (u*2+1)%2 = 1 by omega, pow_succ']
      congr 1
      ring
    rw [run_succ, stage_at p ha (by omega) _ hv hi, twiddle,
      src_eq k 0 u hj, src_eq k 1 u hj,
      show n-(k+1) = h by omega, Nat.add_comm (u*2^(k+1)), Nat.add_mul_mod_self_right,
      Nat.mod_eq_of_lt hj, fft, bank_at p _ hj hi, ih _ hn' he hm hi, ee,
      pow_succ 2 h, ← mul_assoc a]
    congr 1
    apply rotate_congr p hd hi
    intro t ht
    rw [ih _ hn' ho hm ht, eo, pow_succ 2 h, ← mul_assoc a]

theorem fft_at (n a : ℕ) (ha : a*2^n ≤ p.T) (x : ℕ → Vec R)
    {j i : ℕ} (hj : j < 2^n) (hi : i < p.P) :
    run p n a x n j i = fft p n a x j i := by
  simpa [rev] using run_at p n a ha x n 0 (by simp) (u := 0) (by simp) hj hi

def flatPass (inv : Bool) (x : ℕ → Vec R) : ℕ → Vec R :=
  let y := run p (p.l+1) 1 x (p.l+1)
  if inv then y else route p (p.l+1) (negation (p.l+1)) y

theorem pass_at (inv : Bool) (x : ℕ → Vec R) {j i : ℕ} (hj : j < p.T) (hi : i < p.P) :
    flatPass p inv x j i = CoeffFFT.pass p inv x j i := by
  have hj' : j < 2^(p.l+1) := by rwa [← p.T_eq]
  have ha : 1 * 2^(p.l+1) ≤ p.T := by rw [one_mul, p.T_eq]
  cases inv
  · simp only [flatPass, CoeffFFT.pass, Bool.false_eq_true, ite_false]
    rw [route_at p (negation_fits _) _ hj' hi, negation_eq hj', ← p.T_eq]
    exact fft_at p _ _ ha _ (by rw [← p.T_eq]; exact Nat.mod_lt _ p.T_pos) hi
  · exact fft_at p _ _ ha _ hj' hi

/-! ## Contiguous storage

The public schedule is a list of functions on two flat banks. Each
function materializes just one new bank. A row move uses one physical
address bit. The remaining operations are a within-row cyclic rotation
and a pointwise sum. No read of the initial scratch bank is required.
-/
namespace Linear

abbrev Pair (A : Type*) := Vec A × Vec A
abbrev Step (A : Type*) := Pair A → Pair A

def exec (ops : List (Step R)) (s : Pair R) := ops.foldl (fun t f => f t) s

omit [CommRing R] in
theorem exec_append (f g : List (Step R)) (s : Pair R) :
    exec (f ++ g) s = exec g (exec f s) := by simp [exec]

def liftGate (w : ℕ) (g : Gate) : Gate :=
  ⟨g.bit+w, fun z => g.mask (z / 2^w)⟩

theorem lift_read (w j : ℕ) {i : ℕ} (hi : i < 2^w) (g : Gate) :
    (liftGate w g).read (j*2^w+i) = g.read j * 2^w+i := by
  have hd : (j*2^w+i)/2^w = j := by
    rw [mul_comm, Nat.mul_add_div (Nat.two_pow_pos _), Nat.div_eq_of_lt hi, add_zero]
  refine Nat.eq_of_testBit_eq fun d => ?_
  rw [Gate.bit_read]
  by_cases h : d < w
  · rw [bit_low hi h, bit_low hi h, ite_eq_right (show d ≠ (liftGate w g).bit by
      change d ≠ g.bit+w; omega)]
  · rw [bit_high hi (le_of_not_gt h), bit_high hi (le_of_not_gt h), Gate.bit_read]
    simp only [liftGate, hd, show d = g.bit+w ↔ d-w = g.bit by omega]

def Holds (n : ℕ) (v : Vec R) (x : ℕ → Vec R) : Prop :=
  ∀ j < 2^n, ∀ i < p.P, v (j*p.P+i) = x j i

def move (w n : ℕ) (g : Gate) (v : Vec R) : Vec R :=
  tab (2^(n+w)) 0 (fun z => v ((liftGate w g).read z))

def moves (w n : ℕ) (gs : List Gate) : List (Step R) :=
  gs.map fun g s => (move w n g s.1, s.2)

def turn (n a k : ℕ) (v : Vec R) : Vec R :=
  tab (2^n*p.P) 0 fun z =>
    let j := z/p.P
    rotate p false (twiddle n a k j) (fun i => v (j*p.P+i)) (z%p.P)

def plus (n : ℕ) (s : Pair R) : Vec R :=
  tab (2^n*p.P) 0 fun z => s.1 z + s.2 z

def merge (w n a k : ℕ) : List (Step R) :=
  [fun s => (s.1, move w n (broadcast k true) s.1),
   fun s => (move w n (broadcast k false) s.1, s.2),
   fun s => (s.1, turn p n a k s.2),
   fun s => (plus p n s, s.2)]

def rounds (w n a k : ℕ) : List (Step R) :=
  moves w n (mirrors n (n/2)) ++ (List.range k).flatMap (merge p w n a)

def schedule (w : ℕ) (inv : Bool) : List (Step R) :=
  let n := p.l+1
  rounds p w n 1 n ++ if inv then [] else moves w n (negation n)

theorem move_ok {w n : ℕ} (hw : p.P = 2^w) {v : Vec R} {x : ℕ → Vec R}
    (h : Holds p n v x) {g : Gate} (hg : g.bit < n) :
    Holds p n (move w n g v) (scan p n x g) := by
  intro j hj i hi
  rw [scan, bank_at p _ hj hi, ← h _ (Gate.lt hg hj) _ hi, move, hw,
    tab_at _ _ (row_lt hj (hw ▸ hi)), lift_read _ _ (hw ▸ hi)]

theorem moves_ok {w n : ℕ} (hw : p.P = 2^w) {s : Pair R} {x : ℕ → Vec R}
    (h : Holds p n s.1 x) {gs : List Gate} (hg : Fits n gs) :
    Holds p n (exec (moves w n gs) s).1 (route p n gs x) := by
  induction gs generalizing s x with
  | nil => exact h
  | cons g gs ih =>
    change Holds p n (exec (moves w n gs) (move w n g s.1, s.2)).1
      (route p n gs (scan p n x g))
    exact ih (move_ok p hw h (hg g (by simp))) fun a ha => hg a (by simp [ha])

theorem addr_lt {n j i : ℕ} (hj : j < 2^n) (hi : i < p.P) :
    j*p.P+i < 2^n*p.P := by
  have h := Nat.mul_le_mul_right p.P hj
  rw [Nat.succ_mul] at h
  omega

theorem turn_ok {n a k : ℕ} (ha : a*2^n ≤ p.T) (hk : k < n)
    {v : Vec R} {x : ℕ → Vec R} (h : Holds p n v x) :
    Holds p n (turn p n a k v) (fun j => rotate p false (twiddle n a k j) (x j)) := by
  intro j hj i hi
  have hd : (j*p.P+i)/p.P = j := by
    rw [mul_comm, Nat.mul_add_div p.P_pos, Nat.div_eq_of_lt hi, add_zero]
  have hm : (j*p.P+i)%p.P = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  rw [turn, tab_at _ _ (addr_lt p hj hi)]
  simp only [hd, hm]
  exact rotate_congr p (twiddle_lt p ha hk j) hi (h j hj)

theorem merge_ok {w n a k : ℕ} (hw : p.P = 2^w) (ha : a*2^n ≤ p.T) (hk : k < n)
    {s : Pair R} {x : ℕ → Vec R} (h : Holds p n s.1 x) :
    Holds p n (exec (merge p w n a k) s).1 (stage p n a k x) := by
  have he := move_ok p hw h (g := broadcast k false) hk
  have ho := turn_ok p ha hk (move_ok p hw h (g := broadcast k true) hk)
  intro j hj i hi
  change plus p n (move w n (broadcast k false) s.1,
    turn p n a k (move w n (broadcast k true) s.1)) (j*p.P+i) = _
  rw [plus, tab_at _ _ (addr_lt p hj hi), stage, bank_at p _ hj hi, bank_at p _ hj hi]
  exact congrArg₂ (· + ·) (he j hj i hi) (ho j hj i hi)

theorem rounds_ok {w n a : ℕ} (hw : p.P = 2^w) (ha : a*2^n ≤ p.T)
    {s : Pair R} {x : ℕ → Vec R} (h : Holds p n s.1 x) (k : ℕ) (hk : k ≤ n) :
    Holds p n (exec (rounds p w n a k) s).1 (run p n a x k) := by
  induction k with
  | zero =>
    simp only [rounds, List.range_zero, List.flatMap_nil, List.append_nil]
    exact moves_ok p hw h (mirrors_fits (by omega : 2*(n/2) ≤ n))
  | succ k ih =>
    have e : rounds (R := R) p w n a (k+1) = rounds p w n a k ++ merge p w n a k := by
      simp [rounds, List.range_succ]
    rw [e, exec_append, run_succ]
    exact merge_ok p hw ha hk (ih (by omega))

theorem fft_ok {w n a : ℕ} (hw : p.P = 2^w) (ha : a*2^n ≤ p.T)
    {s : Pair R} {x : ℕ → Vec R} (h : Holds p n s.1 x) :
    Holds p n (exec (rounds p w n a n) s).1 (fft p n a x) := by
  intro j hj i hi
  exact (rounds_ok p hw ha h n le_rfl j hj i hi).trans (fft_at p n a ha x hj hi)

theorem pass_ok {w : ℕ} (hw : p.P = 2^w) (inv : Bool)
    {s : Pair R} {x : ℕ → Vec R} (h : Holds p (p.l+1) s.1 x) :
    Holds p (p.l+1) (exec (schedule p w inv) s).1 (CoeffFFT.pass p inv x) := by
  have ha : 1*2^(p.l+1) ≤ p.T := by rw [one_mul, p.T_eq]
  have hr := rounds_ok p hw ha h (p.l+1) le_rfl
  intro j hj i hi
  rw [← pass_at p inv x (by rwa [p.T_eq]) hi]
  cases inv
  · simp only [schedule, Bool.false_eq_true, ite_false, exec_append]
    exact moves_ok p hw hr (negation_fits _) j hj i hi
  · simp only [schedule, ite_true, List.append_nil]
    exact hr j hj i hi

theorem mirrors_length (n t : ℕ) : (mirrors n t).length = 3*t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have h : mirrors n (t+1) = mirrors n t ++ exchange t (n-1-t) := by
      simp [mirrors, List.range_succ]
    rw [h, List.length_append, ih, Nat.mul_succ]
    rfl

theorem rounds_length (w n a k : ℕ) :
    (rounds (R := R) p w n a k).length = 3*(n/2)+4*k := by
  induction k with
  | zero => simp [rounds, moves, mirrors_length]
  | succ k ih =>
    have e : rounds (R := R) p w n a (k+1) = rounds p w n a k ++ merge p w n a k := by
      simp [rounds, List.range_succ]
    rw [e, List.length_append, ih, Nat.mul_succ, ← add_assoc]
    rfl

/-- A rotation of all rows counts as one full-bank operation here. -/
theorem schedule_length (w : ℕ) (inv : Bool) :
    (schedule (R := R) p w inv).length =
      3*((p.l+1)/2)+4*(p.l+1)+(if inv then 0 else p.l) := by
  cases inv <;> simp [schedule, rounds_length, moves, negation]

theorem plan_width (r : ℕ) : (plan r).P = 2^(nextExp r+1) := by
  rw [Plan.P, child_size, pow_succ']

/-! ### Control bits and rotation offsets -/

theorem row_bits (w z d : ℕ) : (z / 2^w).testBit d = z.testBit (d+w) :=
  Nat.testBit_div_two_pow _ _

theorem width_ge {w : ℕ} (hw : p.P = 2^w) : p.l+1 ≤ w := by
  have h : 2^(p.l+1) ≤ 2^w := by
    rw [← hw, ← p.T_eq, ← p.shift_P]
    exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) p.hd)
  by_contra e
  exact h.not_gt (Nat.pow_lt_pow_right (by decide) (by omega))

/-- Physical right shift in columns, including Plan.step. -/
theorem offset {w k : ℕ} (hw : p.P = 2^w) (hk : k < p.l+1) (j : ℕ) :
    twiddle (p.l+1) 1 k j * p.step = (j%2^(k+1))*2^(w-(k+1)) := by
  have he : 2^(p.l+1-(k+1)) * p.step = 2^(w-(k+1)) := by
    apply Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos (k+1))
    rw [mul_comm _ p.step, mul_assoc, ← pow_add, Nat.sub_add_cancel hk, ← p.T_eq,
      p.shift_P, hw, ← pow_add, Nat.sub_add_cancel (hk.trans_le (width_ge p hw))]
  rw [twiddle, one_mul, mul_comm _ (j%_), mul_assoc, he]

/-- Every nonconstant offset bit is just one physical row-control bit. -/
theorem offset_bit {w k d : ℕ} (hw : p.P = 2^w) (hk : k < p.l+1) (hd : d < w)
    (z : ℕ) :
    (twiddle (p.l+1) 1 k (z/2^w) * p.step).testBit d =
      if d < w-(k+1) then false else z.testBit (d+(k+1)) := by
  rw [offset p hw hk, ← add_zero ((z / 2^w % 2^(k+1)) * _)]
  have hn := width_ge p hw
  split
  · rename_i h
    rw [bit_low (Nat.two_pow_pos _) h, Nat.zero_testBit]
  · rename_i h
    rw [bit_high (Nat.two_pow_pos _) (le_of_not_gt h), Nat.testBit_mod_two_pow,
      decide_eq_true (by omega : d-(w-(k+1)) < k+1), Bool.true_and, row_bits,
      show d-(w-(k+1))+w = d+(k+1) by omega]

/-- Interface for replacing a whole turn by a cyclic column shifter. -/
theorem turn_at {w k j i : ℕ} (hw : p.P = 2^w) (hk : k < p.l+1)
    (hj : j < p.T) (hi : i < p.P) (v : Vec R) :
    turn p (p.l+1) 1 k v (j*p.P+i) =
      v (j*p.P + (i+p.P - (j%2^(k+1))*2^(w-(k+1)))%p.P) := by
  have hd : (j*p.P+i)/p.P = j := by
    rw [mul_comm, Nat.mul_add_div p.P_pos, Nat.div_eq_of_lt hi, add_zero]
  have hm : (j*p.P+i)%p.P = i := by
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hi]
  have hs := p.shift_lt (twiddle_lt p (a := 1) (n := p.l+1)
    (by rw [one_mul, p.T_eq]) hk j)
  rw [offset p hw hk] at hs
  rw [turn, tab_at _ _ (addr_lt p (p.T_eq ▸ hj) hi)]
  simp only [hd, hm, rotate, Bool.false_eq_true, ite_false, right, offset p hw hk]
  generalize (j%2^(k+1))*2^(w-(k+1)) = delta at hs ⊢
  split
  · rw [Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
    congr 2
    omega

/-- Cell outputs across all full-bank operations, counting each
rotation as one permutation, before decomposing column shifts. -/
theorem cells_le (w : ℕ) (inv : Bool) :
    (schedule (R := R) p w inv).length * (p.T*p.P) ≤
      56*(p.l+1)*(p.B*p.m) := by
  have he : p.T*p.P = 8*(p.B*p.m) := by unfold Plan.T Plan.P Plan.M; ring
  rw [schedule_length, he]
  apply le_trans (Nat.mul_le_mul_right _ (show
    3*((p.l+1)/2)+4*(p.l+1)+(if inv then 0 else p.l) ≤ 7*(p.l+1) by split <;> omega))
  exact le_of_eq (by ring)

/-! ### Adapters with the seed's total function semantics

Pack once when the caller supplies a two-coordinate input. Clients already
holding a linear table can use pass_ok or fft_ok without this copy.
-/

def pack (n : ℕ) (x : ℕ → Vec R) : Vec R :=
  tab (2^n*p.P) 0 (fun z => x (z/p.P) (z%p.P))

theorem pack_ok (n : ℕ) (x : ℕ → Vec R) : Holds p n (pack p n x) x := by
  intro j hj i hi
  rw [pack, tab_at _ _ (addr_lt p hj hi), mul_comm j, Nat.mul_add_div p.P_pos,
    Nat.div_eq_of_lt hi, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]

def unpack (n : ℕ) (v : Vec R) (j i : ℕ) :=
  if j < 2^n ∧ i < p.P then v (j*p.P+i) else 0

theorem fft_outside {n j i : ℕ} (a : ℕ) (x : ℕ → Vec R)
    (hz : ¬(j < 2^n ∧ i < p.P)) : fft p n a x j i = 0 := by
  have hb (y : ℕ → Vec R) : bank p (2^n) y j i = 0 := by
    by_cases hj : j < 2^n
    · have hi : ¬ i < p.P := fun hi => hz ⟨hj,hi⟩
      rw [bank, tab_at _ _ hj]
      simp only [tab, dite_eq_right hi]
    · simp only [bank, tab, dite_eq_right hj]
  cases n with
  | zero => rw [fft]; exact hb _
  | succ n => rw [fft]; exact hb _

theorem unpack_fft {n a : ℕ} {v : Vec R} {x : ℕ → Vec R}
    (h : Holds p n v (fft p n a x)) : unpack p n v = fft p n a x := by
  funext j i
  unfold unpack
  split
  · rename_i hz
    exact h j hz.1 i hz.2
  · rename_i hz
    exact (fft_outside p a x hz).symm

def evalFFT (w n a : ℕ) (x : ℕ → Vec R) :=
  let y := exec (rounds p w n a n) (pack p n x, 0)
  unpack p n y.1

theorem evalFFT_eq {w n a : ℕ} (hw : p.P = 2^w) (ha : a*2^n ≤ p.T)
    (x : ℕ → Vec R) : evalFFT p w n a x = fft p n a x :=
  unpack_fft p (fft_ok p hw ha (s := (pack p n x, 0)) (pack_ok p n x))

/-- At or beyond T the seed forward pass reads row zero because
Nat subtraction saturates. The inverse pass keeps the zero padding. -/
def evalPass (w : ℕ) (inv : Bool) (x : ℕ → Vec R) : ℕ → Vec R :=
  let y := exec (schedule p w inv) (pack p (p.l+1) x, 0)
  fun j => unpack p (p.l+1) y.1 (if inv || decide (j < p.T) then j else 0)

theorem evalPass_eq {w : ℕ} (hw : p.P = 2^w) (inv : Bool) (x : ℕ → Vec R) :
    evalPass p w inv x = CoeffFFT.pass p inv x := by
  have hp := pass_ok p hw inv (s := (pack p (p.l+1) x, 0)) (pack_ok p _ x)
  cases inv
  · let v := (exec (schedule p w false) (pack p (p.l+1) x, 0)).1
    have he (j i : ℕ) (hj : j < p.T) :
        unpack p (p.l+1) v j i = CoeffFFT.pass p false x j i := by
      rw [unpack]
      have ht : j < 2^(p.l+1) := by rwa [← p.T_eq]
      by_cases hi : i < p.P
      · rw [ite_eq_left ⟨ht,hi⟩]
        exact hp _ ht _ hi
      · rw [ite_eq_right (fun h => hi h.2)]
        exact (fft_outside p (n := p.l+1) (i := i) (j := (p.T-j)%p.T) 1 x
          (fun h => hi h.2)).symm
    funext j i
    by_cases hj : j < p.T
    · simpa only [evalPass, Bool.false_or, decide_eq_true hj, ite_true] using he j i hj
    · simp only [evalPass, Bool.false_or, decide_eq_false hj, Bool.false_eq_true, ite_false]
      change unpack p (p.l+1) v 0 i = _
      rw [he _ _ p.T_pos]
      simp [CoeffFFT.pass, Nat.sub_eq_zero_of_le (le_of_not_gt hj)]
  · exact unpack_fft p (x := x) (a := 1) hp

end Linear

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.FlatFFT

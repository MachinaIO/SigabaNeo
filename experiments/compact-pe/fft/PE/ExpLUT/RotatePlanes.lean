import PE.ExpLUT.CoeffFFT

/-!
# Cyclic shifts on a flat bank

The low w address bits select a column. Each row supplies its own unsigned
shift. A carry plane at column bit j depends only on lower column bits and
the row. This allows all powers of two in a shift to share a single ripple.
A descending sequence of swaps moves each input to its sum address.
Reading with the opposite rotation uses the same swaps in reverse order.
-/

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.RotatePlanes

variable {A : Type*}

/-- Carry out of a full adder. -/
def next (x y c : Bool) := (x && y) || ((x ^^ y) && c)

/-- Carry into bit j, with the shift supplied one bit at a time. -/
def carry (x : ℕ) (y : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | j+1 => next (x.testBit j) (y j) (carry x y j)

theorem carry_div (x y j : ℕ) :
    (x+y)/2^j = x/2^j + y/2^j + (carry x y.testBit j).toNat := by
  induction j with
  | zero => simp [carry]
  | succ j ih =>
    simp only [pow_succ, ← Nat.div_div_eq_div_mul, ih, carry, Nat.testBit_eq_decide_div_mod_eq]
    cases carry x y.testBit j <;>
      (by_cases hx : x/2^j%2 = 1) <;> (by_cases hy : y/2^j%2 = 1) <;>
      simp [next, hx, hy] <;> omega

theorem add_bit (x y j : ℕ) :
    (x+y).testBit j = (x.testBit j ^^ (y.testBit j ^^ carry x y.testBit j)) := by
  simp only [Nat.testBit_eq_decide_div_mod_eq, carry_div]
  cases carry x y.testBit j <;>
    (by_cases hx : x/2^j%2 = 1) <;> (by_cases hy : y/2^j%2 = 1) <;>
    simp [hx, hy] <;> omega

/-- Shift of each row in column units. No bound on the shift is needed. -/
abbrev Shifts := ℕ → ℕ

variable (w : ℕ) (δ : Shifts)

/-- Boolean control at address n. -/
def gate (j n : ℕ) : Bool :=
  let y := δ (n / 2^w)
  y.testBit j ^^ carry n y.testBit j

def select (j n : ℕ) :=
  if gate w δ j n then n ^^^ 2^j else n

/-- Simultaneous reads of the old bank only. -/
def stage (x : Vec A) (j : ℕ) : Vec A := fun n => x (select w δ j n)

/-- The public list gives the execution order, from first scan to last. -/
def run (js : List ℕ) (x : Vec A) : Vec A := js.foldl (stage w δ) x

theorem select_bit (j n t : ℕ) :
    (select w δ j n).testBit t = (n.testBit t ^^ (decide (j = t) && gate w δ j n)) := by
  unfold select
  cases h : gate w δ j n <;> simp [Nat.testBit_xor, Nat.testBit_two_pow]

theorem select_row {j : ℕ} (hj : j < w) (n : ℕ) :
    select w δ j n / 2^w = n / 2^w := by
  apply Nat.eq_of_testBit_eq
  intro t
  simp [Nat.testBit_div_two_pow, select_bit, show j ≠ t+w by omega]

theorem select_bound {j rows n : ℕ} (hj : j < w) (hn : n < rows * 2^w) :
    select w δ j n < rows * 2^w := by
  rw [← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w), select_row w δ hj]
  exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).mpr hn

theorem gate_select {j t : ℕ} (hj : j < w) (ht : t ≤ j) (n : ℕ) :
    gate w δ t (select w δ j n) = gate w δ t n := by
  simp only [gate, select_row w δ hj]
  suffices ∀ y, carry (select w δ j n) y t = carry n y t by rw [this]
  intro y
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [carry, carry, ih (by omega)]
    simp [select_bit, show j ≠ t by omega]

theorem select_twice {j : ℕ} (hj : j < w) (n : ℕ) :
    select w δ j (select w δ j n) = n := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [select_bit, select_bit, gate_select w δ hj le_rfl]
  simp

theorem run_cancel (js : List ℕ) (hj : ∀ j ∈ js, j < w) (x : Vec A) :
    run w δ js.reverse (run w δ js x) = x := by
  unfold run
  induction js generalizing x with
  | nil => rfl
  | cons j js ih =>
    rw [List.foldl_cons, List.reverse_cons, List.foldl_append,
      ih (fun i hi => hj i (List.mem_cons_of_mem _ hi))]
    funext n
    exact congrArg x (select_twice w δ (hj j (by simp)) n)

/-- Source address for execution in increasing bit order. -/
def path : ℕ → ℕ → ℕ
  | 0, n => n
  | k+1, n => path k (select w δ k n)

theorem read_path (k : ℕ) (x : Vec A) (n : ℕ) :
    run w δ (List.range k) x n = x (path w δ k n) := by
  unfold run
  induction k generalizing n with
  | zero => rfl
  | succ k ih =>
    rw [List.range_succ, List.foldl_append, path]
    exact ih _

theorem path_bit {k : ℕ} (hk : k ≤ w) (n t : ℕ) :
    (path w δ k n).testBit t = (n.testBit t ^^ (decide (t < k) && gate w δ t n)) := by
  induction k generalizing n with
  | zero => simp [path]
  | succ k ih =>
    rw [path, ih (by omega), select_bit]
    rcases lt_trichotomy t k with h | h | h
    · rw [gate_select w δ hk h.le]
      simp [h, h.ne', show t < k+1 by omega]
    · subst t
      simp
    · simp [h.ne, show ¬ t < k by omega, show ¬ t < k+1 by omega]

theorem path_row (n : ℕ) : path w δ w n / 2^w = n / 2^w := by
  apply Nat.eq_of_testBit_eq
  intro t
  simp [Nat.testBit_div_two_pow, path_bit w δ le_rfl]

theorem path_col (n : ℕ) :
    path w δ w n % 2^w = (n + δ (n / 2^w)) % 2^w := by
  apply Nat.eq_of_testBit_eq
  intro t
  rw [Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow, path_bit w δ le_rfl, add_bit]
  by_cases ht : t < w <;> simp [ht, gate]

theorem path_eq (r i : ℕ) (hi : i < 2^w) :
    path w δ w (r*2^w+i) = r*2^w + (i + δ r) % 2^w := by
  rw [← Nat.div_add_mod' (path w δ w (r*2^w+i)) (2^w), path_row, path_col,
    Nat.mul_comm r, Nat.mul_add_div (Nat.two_pow_pos w), Nat.div_eq_of_lt hi, add_zero,
    Nat.add_assoc, Nat.mul_add_mod]
  exact congrArg (· + (i+δ r)%2^w) (Nat.mul_comm _ _)

/-- Left rotation, reading from column i + δ. -/
theorem ascending (x : Vec A) (r i : ℕ) (hi : i < 2^w) :
    run w δ (List.range w) x (r*2^w+i) = x (r*2^w+(i+δ r)%2^w) := by
  rw [read_path, path_eq w δ r i hi]

/-- Right rotation, writing to column i + δ. -/
theorem descending (x : Vec A) (r i : ℕ) (hi : i < 2^w) :
    run w δ (List.range w).reverse x (r*2^w+(i+δ r)%2^w) = x (r*2^w+i) := by
  have h := run_cancel w δ (List.range w).reverse
    (by simp only [List.mem_reverse, List.mem_range]; exact fun _ h => h) x
  rw [List.reverse_reverse] at h
  rw [← ascending w δ (run w δ (List.range w).reverse x) r i hi, h]

def order (w : ℕ) (inv : Bool) :=
  if inv then List.range w else (List.range w).reverse

theorem order_length (inv : Bool) : (order w inv).length = w := by
  cases inv <;> simp [order]

theorem order_lt (inv : Bool) {j : ℕ} (hj : j ∈ order w inv) : j < w := by
  cases inv <;> simpa [order] using hj

/-- Arbitrary right rotation, with an explicit source column. -/
theorem descending_read (x : Vec A) (r i : ℕ) (hi : i < 2^w) :
    run w δ (List.range w).reverse x (r*2^w+i) =
      x (r*2^w+(i + (2^w - δ r % 2^w)) % 2^w) := by
  let t := (i + (2^w - δ r % 2^w)) % 2^w
  have h : (t + δ r) % 2^w = i := by
    unfold t
    rw [Nat.mod_add_mod, ← Nat.add_mod_mod _ (δ r) (2^w), Nat.add_assoc,
      Nat.sub_add_cancel (Nat.mod_lt _ (Nat.two_pow_pos w)).le, Nat.add_mod_right,
      Nat.mod_eq_of_lt hi]
  have e := descending w δ x r t (Nat.mod_lt _ (Nat.two_pow_pos w))
  rwa [h] at e

variable {R : Type*}

/-- One row of the bank. The frequency k includes the FFT stride.
The shift in columns is k times the plan step. -/
theorem rotate_has (p : Plan) (hp : p.P = 2^w) (inv : Bool)
    {r k : ℕ} (hk : k ≤ p.T) (hd : δ r = k*p.step)
    {x v : Vec R} (hx : Has x (r*2^w) p.P v) :
    Has (run w δ (order w inv) x) (r*2^w) p.P (rotate p inv k v) := by
  have ha : k*p.step ≤ 2^w := by
    rw [← hp, ← p.shift_P, mul_comm p.step]
    exact Nat.mul_le_mul_right _ hk
  intro i hi
  rw [hp] at hi
  rw [hp] at hx
  cases inv
  · let t := if i < k*p.step then i+2^w-k*p.step else i-k*p.step
    have ht : t < 2^w := by unfold t; split <;> omega
    have ht' : (t+δ r)%2^w = i := by
      rw [hd]
      unfold t
      split
      · rw [Nat.sub_add_cancel (by omega), Nat.add_mod_right, Nat.mod_eq_of_lt hi]
      · rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hi]
    have h := descending w δ x r t ht
    rw [ht', hx t ht] at h
    simpa only [order, rotate, Bool.false_eq_true, ite_false, right, hp, t] using h
  · simp only [order, ite_true, rotate, left, hp]
    rw [ascending w δ x r i hi, hd, hx _ (Nat.mod_lt _ (Nat.two_pow_pos w))]
    split
    · rename_i h
      rw [Nat.mod_eq_of_lt h]
    · rename_i h
      rw [Nat.mod_eq_sub_mod (by omega : 2^w ≤ i+k*p.step), Nat.mod_eq_of_lt (by omega)]

/-! ## Building the mask stack

A shift divisible by 2^d needs only the interval [d,w). The first carry
is zero. Build masks from low to high, pushing each on a stack. -/

def aligned (d : ℕ) : Prop := ∀ r j, j < d → (δ r).testBit j = false

theorem aligned_mul (d : ℕ) (f : Shifts) : aligned (fun r => 2^d * f r) d := by
  intro r j hj
  simp [Nat.testBit_two_pow_mul, show ¬ j ≥ d by omega]

theorem carry_zero {d : ℕ} (hd : aligned δ d) {j : ℕ} (hj : j ≤ d) (n r : ℕ) :
    carry n (δ r).testBit j = false := by
  induction j with
  | zero => rfl
  | succ j ih => simp [carry, next, hd r j hj, ih (by omega)]

theorem skip_low {d : ℕ} (hd : aligned δ d) (js : List ℕ)
    (hj : ∀ j ∈ js, j < d) (x : Vec A) : run w δ js x = x := by
  unfold run
  induction js with
  | nil => rfl
  | cons j js ih =>
    have h := hj j (by simp)
    have e : stage w δ x j = x := by
      funext n
      simp [stage, select, gate, hd _ j h, carry_zero δ hd h.le]
    rw [List.foldl_cons, e]
    exact ih (fun i hi => hj i (List.mem_cons_of_mem _ hi))

/-- Bits of a flat address, supplied as Boolean planes. -/
abbrev Plane := Vec Bool
def bit (j : ℕ) : Plane := fun n => n.testBit j

def xorP (x y : Plane) : Plane := fun n => x n ^^ y n
def andP (x y : Plane) : Plane := fun n => x n && y n

/-- Four binary plane operations yield both the swap mask and the next
carry. When y and c differ, the carry out is x. Otherwise it is y. -/
theorem next_mux (x y c : Bool) : (y ^^ ((y ^^ c) && (x ^^ y))) = next x y c := by
  cases x <;> cases y <;> cases c <;> rfl

abbrev Stack := List (ℕ × Plane)

/-- After t iterations the head is the highest mask. y t supplies
shift bit d+t for each address. -/
def buildWith (save : Plane → Plane) (d : ℕ) (y : ℕ → Plane) : ℕ → Plane × Stack
  | 0 => (fun _ => false, [])
  | t+1 =>
    let (c, ms) := buildWith save d y t
    let b := y t
    let g := save (xorP b c)
    let c' := save (xorP b (andP g (xorP (bit (d+t)) b)))
    (c', (d+t, g) :: ms)

abbrev build := buildWith id

theorem build_spec {d h : ℕ} {y : ℕ → Plane} (hd : aligned δ d)
    (hy : ∀ t < h, ∀ n, y t n = (δ (n / 2^w)).testBit (d+t)) :
    build d y h =
      (fun n => carry n (δ (n / 2^w)).testBit (d+h),
       (List.range' d h).reverse.map fun j => (j, gate w δ j)) := by
  induction h with
  | zero =>
    simp [build, buildWith, carry_zero δ hd le_rfl]
  | succ h ih =>
    unfold build at ih
    rw [build, buildWith, ih (fun t ht => hy t (by omega)), List.range'_1_concat]
    simp only [id_eq, List.reverse_append, List.reverse_singleton, List.singleton_append,
      List.map_cons, Prod.mk.injEq, List.cons.injEq, true_and, and_true]
    constructor
    · funext n
      simp only [xorP, andP, bit, hy h (by omega), next_mux, carry]
      rfl
    · funext n
      simp only [xorP, gate, hy h (by omega)]

/-- Each mask controls exactly one simultaneous neighbor scan. -/
def scan (x : Vec A) (m : ℕ × Plane) : Vec A :=
  fun n => if m.2 n then x (n ^^^ 2^m.1) else x n

def masks (d h : ℕ) (inv : Bool) (y : ℕ → Plane) : Stack :=
  let ms := (build d y h).2
  if inv then ms.reverse else ms

def applyMasks (ms : Stack) (x : Vec A) := ms.foldl scan x

theorem masks_length (d h : ℕ) (inv : Bool) (y : ℕ → Plane) :
    (masks d h inv y).length = h := by
  have e : (build d y h).2.length = h := by
    induction h with
    | zero => rfl
    | succ h ih => simp [buildWith, ih]
  cases inv <;> simp [masks, e]

theorem masks_lt {d h j : ℕ} {inv : Bool} {y : ℕ → Plane} {b : Plane}
    (hm : (j,b) ∈ masks d h inv y) : d ≤ j ∧ j < d+h := by
  have hm' : (j,b) ∈ (build d y h).2 := by cases inv <;> simpa [masks] using hm
  clear hm
  induction h with
  | zero => simp [buildWith] at hm'
  | succ h ih =>
    simp only [buildWith, List.mem_cons, Prod.mk.injEq] at hm'
    rcases hm' with h1|h2
    · omega
    · have := ih h2
      omega

theorem apply_map (js : List ℕ) (x : Vec A) :
    applyMasks (js.map fun j => (j, gate w δ j)) x = run w δ js x := by
  have e : (fun (v : Vec A) j => scan v (j, gate w δ j)) = stage w δ := by
    funext v j n
    simp only [scan, stage, select]
    split <;> rfl
  rw [applyMasks, List.foldl_map, e, run]

theorem masks_eq {d h : ℕ} {y : ℕ → Plane} (hw : w = d+h) (hd : aligned δ d)
    (hy : ∀ t < h, ∀ n, y t n = (δ (n / 2^w)).testBit (d+t)) (inv : Bool) (x : Vec A) :
    applyMasks (masks d h inv y) x = run w δ (order w inv) x := by
  have ho : List.range w = List.range d ++ List.range' d h := by
    rw [hw, List.range_add, List.range'_eq_map_range]
  simp only [masks, build_spec w δ hd hy, order, ho]
  cases inv
  · simp only [Bool.false_eq_true, ite_false, List.reverse_append, apply_map]
    unfold run
    rw [List.foldl_append]
    exact (skip_low w δ hd _ (by simp) _).symm
  · simp only [ite_true, ← List.map_reverse, List.reverse_reverse, apply_map]
    unfold run
    rw [List.foldl_append]
    have e := skip_low w δ hd (List.range d) (by simp) x
    unfold run at e
    rw [e]

/-! ## FFT controls -/

/-- Both candidates are in bounds even when the swap is off. -/
theorem neighbor_row {j : ℕ} (hj : j < w) (n : ℕ) :
    (n ^^^ 2^j) / 2^w = n / 2^w := by
  apply Nat.eq_of_testBit_eq
  intro i
  simp [Nat.testBit_div_two_pow, Nat.testBit_xor,
    show j ≠ i+w by omega]

theorem neighbor_bound {d h j rows n : ℕ} {inv : Bool} {y : ℕ → Plane} {b : Plane}
    (hw : d+h ≤ w) (hm : (j,b) ∈ masks d h inv y) (hn : n < rows * 2^w) :
    n ^^^ 2^j < rows * 2^w := by
  rw [← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w), neighbor_row w ((masks_lt hm).2.trans_le hw)]
  exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).mpr hn

/-- A single conditional power of two. No dependence on any column bit
in the supplied switch. The remaining digits are all zero. -/
def single (d : ℕ) (enable : ℕ → Bool) : Shifts := fun r => 2^d * (enable r).toNat

def singleBits (w : ℕ) (enable : ℕ → Bool) (t : ℕ) : Plane :=
  if t = 0 then fun n => enable (n / 2^w) else fun _ => false

theorem single_eq {d : ℕ} (hd : d ≤ w) (enable : ℕ → Bool) (inv : Bool) (x : Vec A) :
    applyMasks (masks d (w-d) inv (singleBits w enable)) x =
      run w (single d enable) (order w inv) x := by
  apply masks_eq _ _ (Nat.add_sub_of_le hd).symm (aligned_mul d _)
  intro t _ n
  simp only [singleBits]
  cases he : enable (n / 2^w) <;> by_cases ht : t = 0 <;>
    simp [ht, he]

/-- h consecutive bits of the row starting at bit b. Use b = 0 for
frequencies in the low bits of a possibly much larger row number. -/
def field (b h r : ℕ) := r / 2^b % 2^h

def shifts (d b h : ℕ) : Shifts := fun r => 2^d * field b h r

/-- Plane t is a plain address bit, with no row arithmetic at scan time. -/
def rowBits (w b t : ℕ) := bit (t+b+w)

theorem shifts_bit (d b : ℕ) {h t : ℕ} (ht : t < h) (n : ℕ) :
    rowBits w b t n = (shifts d b h (n / 2^w)).testBit (d+t) := by
  simp [shifts, field, Nat.testBit_two_pow_mul, Nat.testBit_mod_two_pow,
    Nat.testBit_div_two_pow, ht, rowBits, bit]

/-- The actual butterfly schedule. Only h data scans are needed for
a frequency of h bits, regardless of the column width. -/
def butterfly (w b h : ℕ) (inv : Bool) := masks (w-h) h inv (rowBits w b)

theorem butterfly_length (b h : ℕ) (inv : Bool) : (butterfly w b h inv).length = h :=
  masks_length _ _ _ _

theorem butterfly_eq (b : ℕ) {h : ℕ} (hw : h ≤ w) (inv : Bool) (x : Vec A) :
    applyMasks (butterfly w b h inv) x =
      run w (shifts (w-h) b h) (order w inv) x :=
  masks_eq w _ (Nat.sub_add_cancel hw).symm (aligned_mul _ _)
    (fun _ ht => shifts_bit w _ b ht) inv x

theorem stride (p : Plan) (hp : p.P = 2^w) {a h : ℕ} (ha : a * 2^h = p.T) :
    h ≤ w ∧ a * p.step = 2^(w-h) := by
  have e : a * p.step * 2^h = 2^w := by
    rw [mul_right_comm, ha, mul_comm, p.shift_P, hp]
  have hw : h ≤ w := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    have hx : 0 < a*p.step := Nat.pos_of_mul_pos_right (e.symm ▸ Nat.two_pow_pos w)
    exact (Nat.le_mul_of_pos_left _ hx).trans_eq e
  refine ⟨hw, Nat.eq_of_mul_eq_mul_right (Nat.two_pow_pos h) ?_⟩
  rw [e, ← pow_add, Nat.sub_add_cancel hw]

/-- Exact seed interface for a merge with h frequency bits. Arbitrarily
many banks can share the same schedule. Higher row bits are ignored. -/
theorem butterfly_has (p : Plan) (hp : p.P = 2^w) {a h : ℕ} (ha : a * 2^h = p.T)
    (b r : ℕ) (inv : Bool) {x v : Vec R} (hx : Has x (r*2^w) p.P v) :
    Has (applyMasks (butterfly w b h inv) x) (r*2^w) p.P
      (rotate p inv (a * field b h r) v) := by
  obtain ⟨hw, hs⟩ := stride w p hp ha
  rw [butterfly_eq w b hw]
  apply rotate_has w _ p hp inv _ _ hx
  · rw [← ha]
    exact Nat.mul_le_mul_left _ (Nat.mod_lt _ (Nat.two_pow_pos _)).le
  · rw [shifts, ← hs, mul_right_comm]

theorem plan_width (r : ℕ) :
    (CoeffFFT.plan r).P = 2^(CoeffFFT.nextExp r + 1) := by
  rw [Plan.P, CoeffFFT.child_size, pow_succ']

/-! ## Bounded execution

Use the seed's materialization boundary for each mask, carry and data
plane. The input bit planes are public. Each step stores the new mask
first and shares it with the carry computation. -/

open CoeffFFT

def save (L : ℕ) (v : Plane) := tab L false v
def storeMask (L : ℕ) (m : ℕ × Plane) := (m.1, save L m.2)

theorem stored_build (L d : ℕ) (y : ℕ → Plane) (h : ℕ) :
    buildWith (save L) d y h =
      (save L (build d y h).1, (build d y h).2.map (storeMask L)) := by
  induction h with
  | zero =>
    simp only [buildWith, List.map_nil, Prod.mk.injEq, and_true]
    funext i
    simp [save, tab]
  | succ h ih =>
    rw [buildWith, ih]
    simp only [build, buildWith]
    simp only [id_eq, List.map_cons, storeMask, Prod.mk.injEq, List.cons.injEq,
      true_and, and_true]
    constructor <;> funext i <;> by_cases hi : i < L <;>
      simp [save, tab, hi, xorP, andP]

def storedMasks (L d h : ℕ) (inv : Bool) (y : ℕ → Plane) : Stack :=
  let ms := (buildWith (save L) d y h).2
  if inv then ms.reverse else ms

theorem stored_eq (L d h : ℕ) (inv : Bool) (y : ℕ → Plane) :
    storedMasks L d h inv y = (masks d h inv y).map (storeMask L) := by
  cases inv <;> simp [storedMasks, stored_build, masks]

/-- A whole bank is written before the next stage begins. -/
def sweep (L : ℕ) (z : A) (ms : Stack) (x : Vec A) : Vec A :=
  ms.foldl (fun v m => tab L z (scan v m)) x

theorem sweep_eq {rows : ℕ} (z : A) (ms : Stack) (hm : ∀ m ∈ ms, m.1 < w)
    (x x' : Vec A) (hx : ∀ n < rows*2^w, x' n = x n) :
    ∀ n < rows*2^w, sweep (rows*2^w) z (ms.map (storeMask (rows*2^w))) x' n =
      applyMasks ms x n := by
  induction ms generalizing x x' with
  | nil => exact hx
  | cons m ms ih =>
    apply ih (fun a ha => hm a (List.mem_cons_of_mem _ ha)) (scan x m)
      (tab (rows*2^w) z (scan x' (storeMask (rows*2^w) m)))
    intro n hn
    rw [tab_at _ _ hn]
    have hn' : n ^^^ 2^m.1 < rows*2^w := by
      rw [← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w), neighbor_row w (hm m (by simp))]
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).mpr hn
    simp only [scan, storeMask, save, tab_at _ _ hn, hx n hn, hx _ hn']

def execute (w rows b h : ℕ) (inv : Bool) (z : A) (x : Vec A) : Vec A :=
  let L := rows*2^w
  sweep L z (storedMasks L (w-h) h inv (rowBits w b)) x

theorem execute_eq (rows b : ℕ) {h : ℕ} (hw : h ≤ w) (inv : Bool) (z : A)
    (x : Vec A) {n : ℕ} (hn : n < rows*2^w) :
    execute w rows b h inv z x n = applyMasks (butterfly w b h inv) x n := by
  rw [execute, stored_eq]
  refine sweep_eq w z _ ?_ x x (fun _ _ => rfl) n hn
  rintro ⟨j,g⟩ hm
  exact (masks_lt hm).2.trans_le (Nat.sub_add_cancel hw).le

theorem execute_has (p : Plan) (hp : p.P = 2^w) {a h : ℕ} (ha : a * 2^h = p.T)
    (b : ℕ) {r rows : ℕ} (hr : r < rows) (inv : Bool) (z : R)
    {x v : Vec R} (hx : Has x (r*2^w) p.P v) :
    Has (execute w rows b h inv z x) (r*2^w) p.P (rotate p inv (a * field b h r) v) := by
  intro i hi
  have hn : r*2^w+i < rows*2^w := by
    have := Nat.mul_le_mul_right (2^w) hr
    rw [Nat.succ_mul] at this
    omega
  rw [execute_eq w rows b (stride w p hp ha).1 inv z x hn]
  exact butterfly_has w p hp ha b r inv hx i hi

/-- The rotation input to one recursive merge. E and O already contain
the two child rows at the output row's address. -/
theorem fft_merge [CommRing R] (p : Plan) (hp : p.P = 2^w)
    {a h : ℕ} (ha : a * 2^(h+1) = p.T) (b : ℕ) {r rows : ℕ} (hr : r < rows)
    (u : ℕ → Vec R) {E O : Vec R}
    (he : Has E (r*2^w) p.P
      (fft p h (a*2) (fun i => u (i*2)) (field b (h+1) r % 2^h)))
    (ho : Has O (r*2^w) p.P
      (fft p h (a*2) (fun i => u (i*2+1)) (field b (h+1) r % 2^h))) :
    Has (fun n => E n + execute w rows b (h+1) false 0 O n) (r*2^w) p.P
      (fft p (h+1) a u (field b (h+1) r)) := by
  intro i hi
  have hk : field b (h+1) r < 2^(h+1) := Nat.mod_lt _ (Nat.two_pow_pos _)
  dsimp only
  rw [he i hi, execute_has w p hp ha b hr false 0 ho i hi, fft, bank,
    tab_at _ _ hk, tab_at _ _ hi]

/-! ## Streaming alternative

Using the carry of complemented column bits gives a borrow. Either
direction can then consume the masks in increasing order as they are
generated. Reflection below is only a proof device. The implementation
reads a column bit or its negation, never a reflected data address. -/

def reflect (w : ℕ) (inv : Bool) (n : ℕ) := if inv then n else n ^^^ (2^w-1)

theorem reflect_twice (inv : Bool) (n : ℕ) : reflect w inv (reflect w inv n) = n := by
  cases inv <;> simp [reflect, Nat.xor_xor_cancel_right]

theorem reflect_flip (inv : Bool) (n j : ℕ) :
    reflect w inv (n ^^^ 2^j) = reflect w inv n ^^^ 2^j := by
  cases inv <;> simp [reflect, Nat.xor_right_comm n (2^j) (2^w-1)]

theorem reflect_at (r i : ℕ) (hi : i < 2^w) :
    reflect w false (r*2^w+i) = r*2^w+(2^w-1-i) := by
  simp only [reflect, Bool.false_eq_true, ite_false]
  induction w generalizing i with
  | zero => simp at hi; simp [hi]
  | succ w ih =>
    rw [pow_succ] at hi ⊢
    specialize ih (i/2) (by omega)
    rw [← Nat.mul_assoc]
    apply Nat.eq_of_testBit_eq
    rintro (_|j)
    · rw [Nat.testBit_xor, Nat.testBit_zero, Nat.testBit_zero, Nat.testBit_zero]
      have := Nat.two_pow_pos w
      have hm : (2^w*2-1)%2 = 1 := by omega
      by_cases h : (r*2^w*2+i)%2 = 1
      · have hl : (r*2^w*2+(2^w*2-1-i))%2 ≠ 1 := by omega
        simp only [hm, h, hl, decide_true, decide_false]
        rfl
      · have hl : (r*2^w*2+(2^w*2-1-i))%2 = 1 := by omega
        simp only [hm, h, hl, decide_true, decide_false]
        rfl
    · rw [Nat.testBit_xor, Nat.testBit_succ, Nat.testBit_succ, Nat.testBit_succ,
        show (r*2^w*2+i)/2 = r*2^w+i/2 by omega,
        show (2^w*2-1)/2 = 2^w-1 by omega,
        show (r*2^w*2+(2^w*2-1-i))/2 = r*2^w+(2^w-1-i/2) by omega,
        ← Nat.testBit_xor, ih]

def columnBit (inv : Bool) (j : ℕ) : Plane :=
  if inv then bit j else fun n => !(bit j n)

theorem reflect_col (inv : Bool) {j : ℕ} (hj : j < w) (n : ℕ) :
    bit j (reflect w inv n) = columnBit inv j n := by
  cases inv <;> simp [reflect, bit, columnBit, Nat.testBit_xor, Nat.testBit_two_pow_sub_one, hj]

theorem reflect_row (inv : Bool) (n b t : ℕ) :
    rowBits w b t (reflect w inv n) = rowBits w b t n := by
  cases inv <;> simp [rowBits, bit, reflect, Nat.testBit_xor, Nat.testBit_two_pow_sub_one]

/-- Public pairs (column bit, row bit). -/
def schedule (w d b h : ℕ) :=
  (List.range h).map fun t => (d+t, t+b+w)

theorem schedule_length (d b h : ℕ) : (schedule w d b h).length = h := by
  simp [schedule]

theorem schedule_valid {d b h s j k : ℕ} (hd : d+h ≤ w) (hb : b+h ≤ s)
    (hm : (j,k) ∈ schedule w d b h) :
    d ≤ j ∧ j < w ∧ w ≤ k ∧ k < s+w ∧
      ∀ n < 2^(s+w), n ^^^ 2^j < 2^(s+w) := by
  obtain ⟨t, ht, he⟩ := List.mem_map.mp hm
  simp only [List.mem_range, Prod.mk.injEq] at ht he
  refine ⟨by omega, by omega, by omega, by omega, fun _ hn => ?_⟩
  exact Nat.xor_lt_two_pow hn (Nat.pow_lt_pow_right (by decide) (by omega))

/-- One mask scan, one carry scan and one data scan. The scratch mask
is shared by the two updates. -/
def tick (L : ℕ) (inv : Bool) (z : A) (s : Plane × Vec A) (jk : ℕ × ℕ) :=
  let a := bit jk.2
  let g := save L (xorP a s.1)
  let c' := save L (xorP a (andP g (xorP (columnBit inv jk.1) a)))
  (c', tab L z (scan s.2 (jk.1, g)))

/-- Only a carry plane and a data bank cross each iteration boundary. -/
def stream (w L d b : ℕ) (inv : Bool) (z : A) (x : Vec A) (h : ℕ) :=
  (schedule w d b h).foldl (tick L inv z) (fun _ => false, x)

theorem stream_succ (L d b t : ℕ) (inv : Bool) (z : A) (x : Vec A) :
    stream w L d b inv z x (t+1) =
      tick L inv z (stream w L d b inv z x t) (d+t,t+b+w) := by
  simp [stream, schedule, List.range_succ]

/-- Total masked data scans across merge widths 1 through H. The field
offset may vary by merge. Each tick also tabulates two Boolean planes. -/
theorem transform_scans (H : ℕ) (base : ℕ → ℕ) :
    2 * ((List.range H).flatMap fun t =>
      schedule w (w-(t+1)) (base t) (t+1)).length = H*(H+1) := by
  induction H with
  | zero => simp
  | succ H ih =>
    rw [List.range_succ, List.flatMap_append, List.length_append, Nat.mul_add, ih]
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil, schedule_length]
    ring

theorem stream_spec (rows b : ℕ) {d t : ℕ} (ht : d+t ≤ w)
    (inv : Bool) (z : A) (x : Vec A) :
    let s := stream w (rows*2^w) d b inv z x t
    let m := build d (rowBits w b) t
    ∀ n < rows*2^w,
      s.1 n = m.1 (reflect w inv n) ∧
      s.2 n = applyMasks m.2.reverse (fun i => x (reflect w inv i)) (reflect w inv n) := by
  induction t with
  | zero =>
    intro s m n _
    exact ⟨rfl, (congrArg x (reflect_twice w inv n)).symm⟩
  | succ t ih =>
    have hj : d+t < w := by omega
    specialize ih hj.le
    intro s m n hn
    have hn' : n ^^^ 2^(d+t) < rows*2^w := by
      rw [← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w), neighbor_row w hj]
      exact (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).mpr hn
    have hc := (ih n hn).1
    have hv := (ih n hn).2
    have hv' := (ih _ hn').2
    have hb : bit (t+b+w) = rowBits w b t := rfl
    simp only [s, m, stream_succ, tick, hb, build, buildWith, id_eq, List.reverse_cons, applyMasks,
      List.foldl_append, List.foldl_cons, List.foldl_nil, scan, save, tab_at _ _ hn,
      andP, xorP, hc, hv, hv', reflect_col w inv hj, reflect_row, reflect_flip, and_self]

/-- Constant number of live planes in both directions. -/
theorem stream_has (p : Plan) (hp : p.P = 2^w) {a h : ℕ} (ha : a * 2^h = p.T)
    (b : ℕ) {r rows : ℕ} (hr : r < rows) (inv : Bool) (z : R)
    {x v : Vec R} (hx : Has x (r*2^w) p.P v) :
    Has (stream w (rows*2^w) (w-h) b inv z x h).2 (r*2^w) p.P
      (rotate p inv (a * field b h r) v) := by
  have hw := (stride w p hp ha).1
  intro i hi
  have hn : r*2^w+i < rows*2^w := by
    have := Nat.mul_le_mul_right (2^w) hr
    rw [Nat.succ_mul] at this
    omega
  have e := (stream_spec w rows b (Nat.sub_add_cancel hw).le inv z x _ hn).2
  change _ = applyMasks (butterfly w b h true) (fun j => x (reflect w inv j))
    (reflect w inv (r*2^w+i)) at e
  rw [e]
  cases inv
  · have hh : Has (fun j => x (reflect w false j)) (r*2^w) p.P
        (fun j => v (p.P-1-j)) := by
      intro j hj
      dsimp only
      rw [reflect_at w r j (by omega), hx _ (by omega), hp]
    rw [reflect_at w r i (by omega), butterfly_has w p hp ha b r true hh _ (by omega)]
    have hk : a * field b h r ≤ p.T := by
      rw [← ha]
      exact Nat.mul_le_mul_left _ (Nat.mod_lt _ (Nat.two_pow_pos _)).le
    have hs := Nat.mul_le_mul_right p.step hk
    rw [Nat.mul_comm p.T, p.shift_P] at hs
    simp only [rotate, Bool.false_eq_true, ite_false, ite_true, left, right]
    congr 1
    split_ifs <;> omega
  · exact butterfly_has w p hp ha b r true hx i hi

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.RotatePlanes

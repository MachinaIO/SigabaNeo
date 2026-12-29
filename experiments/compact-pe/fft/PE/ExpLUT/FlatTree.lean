import PE.ExpLUT.CoeffFFT

/-!
# Breadth-first auxiliary products

Each tier is a prefix of a fixed-size linear buffer. Within a parent, slot
j contains frequency 2*j+1. The inverse reads zero for all even frequencies.
The two forward folds and the reverse fold use only public descriptors.
-/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.FlatTree
open SigabaNeo SigabaNeo.Lattices Cslib Dim Finset CoeffFFT

structure Shape where
  e : ℕ
  bits : ℕ
  count : ℕ

namespace Shape
variable (s : Shape)

def n := 2^s.e
def p := plan s.e
def cells := s.count * s.n
def child : Shape :=
  ⟨nextExp s.e, s.bits + (s.p.l+2), s.count * s.p.B⟩

theorem child_n : s.child.n = s.p.M := (child_size s.e).symm

theorem twice : s.child.cells = 2*s.cells := by
  change s.count * (plan s.e).B * 2^nextExp s.e = 2*(s.count * 2^s.e)
  rw [mul_assoc, volume_eq, mul_left_comm]

theorem grid : s.count * (s.p.T * s.p.P) = 8*s.cells := by
  rw [Stripes.area, show s.p.B*s.p.m = s.n from (plan_size s.e).symm,
    mul_left_comm, cells]

end Shape

def depth (r : ℕ) := Nat.clog 2 (r-2)
def width (r : ℕ) := 2^(r + depth r)
def tier (r b i : ℕ) : Shape := Shape.child^[i] ⟨r,b,1⟩

theorem tier_step (r b i : ℕ) :
    tier r b (i+1) = (tier r b i).child := Function.iterate_succ_apply' _ _ _

theorem tier_exp (r b i k : ℕ) :
    (tier r b i).e ≤ 2^k + 2 ↔ r ≤ 2^(k+i) + 2 := by
  induction i generalizing k with
  | zero => simp [tier]
  | succ i ih =>
    rw [tier_step, show k+i.succ = k+1+i by omega, ← ih (k+1), pow_succ]
    change nextExp _ ≤ _ ↔ _
    unfold nextExp
    omega

theorem stopped (r b i : ℕ) : (tier r b i).e ≤ 3 ↔ depth r ≤ i := by
  have h := tier_exp r b i 0
  rw [pow_zero, zero_add] at h
  refine h.trans ⟨fun hh => Nat.clog_le_of_le_pow (Nat.sub_le_iff_le_add.mpr hh), fun hh => ?_⟩
  have hl := (Nat.le_pow_clog (by decide : 1 < 2) (r-2)).trans
    (Nat.pow_le_pow_right (by decide : 0 < 2) hh)
  omega

theorem leaf_width (r b : ℕ) : (tier r b (depth r)).n ≤ 8 :=
  Nat.pow_le_pow_right (by decide : 0 < 2) ((stopped r b _).mpr le_rfl)

theorem depth_le (r : ℕ) : depth r ≤ Nat.clog 2 (r+1) :=
  Nat.clog_le_of_le_pow ((show r-2 ≤ r+1 by omega).trans
    (Nat.le_pow_clog (by decide : 1 < 2) _))

theorem width_le (r : ℕ) : width r ≤ 2 * 2^r * (r+1) := by
  rw [width, pow_add, mul_assoc, mul_left_comm 2]
  exact Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right (by decide) (depth_le r)).trans
    (altPow_clog r))

theorem active (r b i : ℕ) : (tier r b i).cells = 2^(r+i) := by
  induction i with
  | zero => simp [tier, Shape.cells, Shape.n]
  | succ i ih => rw [tier_step, Shape.twice, ih, ← pow_succ', Nat.add_succ r i]

theorem fits (r b i : ℕ) (hi : i ≤ depth r) : (tier r b i).cells ≤ width r := by
  rw [active]
  exact Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hi r)

/-- Even the sum over all active tiers, including the leaves, is linear
in the fixed capacity. The temporary FFT grids cost eight times this. -/
theorem total (r b h : ℕ) :
    (∑ i ∈ range h, (tier r b i).cells) + 2^r = 2^(r+h) := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [sum_range_succ, add_right_comm, ih, active, Nat.add_succ, pow_succ, mul_two]

theorem total_le (r b : ℕ) :
    (∑ i ∈ range (depth r+1), (tier r b i).cells) ≤ 4 * 2^r * (r+1) := by
  have h := total r b (depth r+1)
  rw [Nat.add_succ r (depth r), pow_succ 2 (r + depth r), ← width] at h
  apply le_trans (Nat.le_add_right _ (2^r))
  rw [h, show 4 * 2^r * (r+1) = (2 * 2^r * (r+1))*2 by ring]
  exact Nat.mul_le_mul_right _ (width_le r)

theorem bits_exact (r b i : ℕ) :
    (tier r b i).bits + (tier r b i).e = b + r + 3*i := by
  induction i with
  | zero => simp [tier]
  | succ i ih =>
    rw [tier_step]
    change (tier r b i).bits + ((tier r b i).e/2+2) + nextExp (tier r b i).e = _
    unfold nextExp
    omega

theorem bits_le (r b i : ℕ) (hi : i ≤ depth r) :
    (tier r b i).bits ≤ b + r + 3*depth r := by
  have := bits_exact r b i
  omega

variable (D : Dims)

/-- A row is zero outside its logical length, even when other rows follow. -/
def row (n : ℕ) (x : Mem D) (j : ℕ) : Mem D :=
  fun t => if t < n then x (j*n+t) else 0

/-- Evaluate each block once, then concatenate and zero-fill to L. -/
def pack (L c n : ℕ) (f : ℕ → Mem D) : Mem D :=
  let rows := tab c (fun _ => 0) f
  tab L 0 fun i => rows (i/n) (i%n)

theorem addr_lt {j c n t : ℕ} (hj : j < c) (ht : t < n) : j*n+t < c*n := by
  have h := Nat.mul_le_mul_right n (show j+1 ≤ c from hj)
  rw [Nat.succ_mul] at h
  omega

theorem pack_at {L c n j t : ℕ} (f : ℕ → Mem D)
    (hL : c*n ≤ L) (hj : j < c) (ht : t < n) :
    pack D L c n f (j*n+t) = f j t := by
  have hn : 0 < n := by omega
  rw [pack, tab_at _ _ ((addr_lt hj ht).trans_le hL), mul_comm j,
    Nat.mul_add_div hn, Nat.div_eq_of_lt ht, add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt ht, tab_at _ _ hj]

theorem row_pack {L c n j : ℕ} (f : ℕ → Mem D) (hL : c*n ≤ L) (hj : j < c) :
    row D n (pack D L c n f) j = tab n 0 (f j) := by
  funext t
  by_cases ht : t < n
  · rw [row, ite_eq_left ht, pack_at _ _ hL hj ht, tab_at _ _ ht]
  · simp only [row, tab, ite_eq_right ht, dite_eq_right ht]

def oddRow (p : Plan) (x : Mem D) (k : ℕ) : Mem D :=
  tab p.M 0 (diff p (CoeffFFT.pass p false (chunk p x) (2*k+1)))

/-- One forward pass per parent. Keep only B folded rows in the output. -/
def expand (p : Plan) (x : Mem D) : Mem D :=
  let u := CoeffFFT.pass p false (chunk p x)
  pack D (p.B*p.M) p.B p.M fun k => diff p (u (2*k+1))

def down (L : ℕ) (s : Shape) (x : Mem D) : Mem D :=
  pack D L s.count (s.p.B*s.p.M) fun j => expand D s.p (row D s.n x j)

theorem down_row {L : ℕ} {s : Shape} (x : Mem D) (hL : s.child.cells ≤ L)
    {j k : ℕ} (hj : j < s.count) (hk : k < s.p.B) :
    row D s.child.n (down D L s x) (j*s.p.B+k) =
      oddRow D s.p (row D s.n x j) k := by
  rw [Shape.child_n]
  change s.count*s.p.B*s.child.n ≤ L at hL
  rw [Shape.child_n, mul_assoc] at hL
  funext t
  by_cases ht : t < s.p.M
  · rw [row, ite_eq_left ht, add_mul, mul_assoc, add_assoc, down,
      pack_at _ _ hL hj (addr_lt hk ht), expand, pack_at _ _ le_rfl hk ht,
      oddRow, tab_at _ _ ht]
  · simp only [row, oddRow, tab, ite_eq_right ht, dite_eq_right ht]

def bottom (L : ℕ) (s : Shape) (x y : Mem D) : Mem D :=
  pack D L s.count s.n fun j => leaf D s.n s.bits (row D s.n x j) (row D s.n y j)

/-- Insert the zeros at inverse input. No even-frequency product is read. -/
def collapse (p : Plan) (n : ℕ) (z : ℕ → Mem D) : Mem D :=
  let f := bank p p.T fun k =>
    if k%2 = 0 then fun _ => 0 else
      fun i => if i < p.M then z (k/2) i else 0
  let w := CoeffFFT.pass p true f
  tab n 0 fun i => ((2 : ZMod D.q) ^ (D.K-1)) ^ (p.l+1) * fold3 n (gather p w) i

def up (L : ℕ) (s : Shape) (z : Mem D) : Mem D :=
  pack D L s.count s.n fun j =>
    collapse D s.p s.n fun k => row D s.child.n z (j*s.p.B+k)

theorem tab_same {n : ℕ} {x y : Mem D} (h : ∀ i < n, x i = y i) :
    tab n 0 x = tab n 0 y := by
  funext i
  by_cases hi : i < n
  · rw [tab_at _ _ hi, tab_at _ _ hi, h _ hi]
  · simp only [tab, dite_eq_right hi]

theorem tab_twice (n : ℕ) (x : Mem D) : tab n 0 (tab n 0 x) = tab n 0 x :=
  tab_same D fun _ hi => tab_at _ _ hi

theorem bank_same (p : Plan) {u v : ℕ → Mem D} (h : ∀ k < p.T, u k = v k) :
    bank p p.T u = bank p p.T v := by
  funext k
  by_cases hk : k < p.T
  · rw [bank, bank, tab_at _ _ hk, tab_at _ _ hk, h k hk]
  · simp only [bank, tab, dite_eq_right hk]

/-- The compressed children suffice to reconstruct the full level exactly,
including the original normalization and out-of-range behavior. -/
theorem collapse_eq (p : Plan) (n : ℕ) (x y : Mem D)
    (mul : Mem D → Mem D → Mem D) (z : ℕ → Mem D)
    (hz : ∀ k < p.B, z k = mul (oddRow D p x k) (oddRow D p y k)) :
    collapse D p n z = CoeffFFT.level p D mul n x y := by
  have hw :
      bank p p.T (fun k => if k%2 = 0 then fun _ => 0 else
        fun i => if i < p.M then z (k/2) i else 0) =
      bank p p.T (fun k => if k%2 = 0 then fun _ => 0 else
        fun i => if i < p.M then
          mul (tab p.M 0 (diff p (CoeffFFT.pass p false (chunk p x) k)))
              (tab p.M 0 (diff p (CoeffFFT.pass p false (chunk p y) k))) i else 0) := by
    apply bank_same
    intro k hk
    by_cases he : k%2 = 0
    · simp only [he, ite_true]
    · change k < 2*p.B at hk
      simp only [ite_eq_right he, hz (k/2) (by omega), oddRow,
        show 2*(k/2)+1 = k by omega]
  unfold collapse CoeffFFT.level
  rw [hw]

theorem tab_leaf (n b : ℕ) (x y : Mem D) :
    tab n 0 (leaf D n b x y) = leaf D n b x y := by
  unfold leaf
  apply tab_twice

theorem tab_collapse (p : Plan) (n : ℕ) (z : ℕ → Mem D) :
    tab n 0 (collapse D p n z) = collapse D p n z := by
  unfold collapse
  apply tab_twice

/-- Bounded products for all parents in a linear bank. -/
def Realizes (s : Shape) (x y z : Mem D) : Prop :=
  ∀ j < s.count, row D s.n z j =
    CoeffFFT.product D s.e s.bits (row D s.n x j) (row D s.n y j)

theorem bottom_ok {s : Shape} {L : ℕ} (hL : s.cells ≤ L) (he : s.e ≤ 3)
    (x y : Mem D) : Realizes D s x y (bottom D L s x y) := by
  intro j hj
  rw [bottom, row_pack D _ hL hj, tab_leaf, CoeffFFT.product, dite_eq_left he]
  rfl

theorem up_ok {s : Shape} {L : ℕ} (hL : s.cells ≤ L) (hC : s.child.cells ≤ L)
    (he : ¬ s.e ≤ 3) {x y z : Mem D}
    (hz : Realizes D s.child (down D L s x) (down D L s y) z) :
    Realizes D s x y (up D L s z) := by
  intro j hj
  rw [up, row_pack D _ hL hj, tab_collapse, CoeffFFT.product, dite_eq_right he]
  apply collapse_eq
  intro k hk
  rw [hz _ (addr_lt hj hk), down_row _ _ hC hj hk, down_row _ _ hC hj hk]
  rfl

def ShortLeft (s : Shape) (x : Mem D) : Prop :=
  ∀ j < s.count, ∀ t < s.n, zabs (row D s.n x j t) < 2^s.bits

theorem down_short {s : Shape} {L : ℕ} (hC : s.child.cells ≤ L)
    {x : Mem D} (hx : ShortLeft D s x) : ShortLeft D s.child (down D L s x) := by
  intro a ha t ht
  have hj : a/s.p.B < s.count :=
    (Nat.div_lt_iff_lt_mul s.p.B_pos).mpr ha
  have hk := Nat.mod_lt a s.p.B_pos
  rw [← Nat.div_add_mod' a s.p.B, down_row _ _ hC hj hk]
  rw [Shape.child_n] at ht
  apply short_child s.p D (b := s.bits) (k := 2*(a%s.p.B)+1) _ _ _ _ ht
  · change _ < 2*s.p.B
    omega
  · rw [show s.p.B*s.p.m = s.n from (plan_size s.e).symm]
    exact hx _ hj

theorem root_row (n : ℕ) (x : Mem D) : row D n x 0 = tab n 0 x := by
  funext t
  by_cases h : t < n <;> simp [row, tab, h]

theorem clip_chunk (p : Plan) (x : Mem D) :
    chunk p (tab (p.B*p.m) 0 x) = chunk p x := by
  funext j t
  by_cases h : j < p.B ∧ t < p.m
  · rw [chunk, chunk, ite_eq_left h, ite_eq_left h, tab_at _ _ (addr_lt h.1 h.2)]
  · simp [chunk, h]

theorem clip_leaf (n b : ℕ) (x y : Mem D) :
    leaf D n b (tab n 0 x) (tab n 0 y) = leaf D n b x y := by
  unfold leaf
  dsimp only
  have h (k : ℕ) :
      (∑ i ∈ range n, ∑ j ∈ range n,
        if i+j = k then scalar D b (tab n 0 x i) (tab n 0 y j) else 0) =
      ∑ i ∈ range n, ∑ j ∈ range n, if i+j = k then scalar D b (x i) (y j) else 0 := by
    refine sum_congr rfl fun i hi => sum_congr rfl fun j hj => ?_
    rw [tab_at _ _ (mem_range.mp hi), tab_at _ _ (mem_range.mp hj)]
  simp only [h]

theorem clip_product (r b : ℕ) (x y : Mem D) :
    CoeffFFT.product D r b (tab (2^r) 0 x) (tab (2^r) 0 y) =
    CoeffFFT.product D r b x y := by
  rw [CoeffFFT.product, CoeffFFT.product]
  split
  · exact clip_leaf _ _ _ _ _
  · unfold CoeffFFT.level
    rw [plan_size r, clip_chunk, clip_chunk]

/-- Prefix of the forward schedule, useful for addressing intermediate tiers. -/
def front (r b i : ℕ) (x : Mem D) : Mem D :=
  (List.range i).foldl (fun a k => down D (width r) (tier r b k) a) x

def back (r b i : ℕ) (z : Mem D) : Mem D :=
  (List.range i).foldr (fun k a => up D (width r) (tier r b k) a) z

def run (r b : ℕ) (x y : Mem D) : Mem D :=
  let h := depth r
  let u := front D r b h x
  let v := front D r b h y
  let z := bottom D (width r) (tier r b h) u v
  row D (2^r) (back D r b h z) 0

theorem front_step (r b i : ℕ) (x : Mem D) :
    front D r b (i+1) x = down D (width r) (tier r b i) (front D r b i x) := by
  simp only [front, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem back_step (r b i : ℕ) (z : Mem D) :
    back D r b (i+1) z = back D r b i (up D (width r) (tier r b i) z) := by
  simp only [back, List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil]

theorem front_short (r b i : ℕ) (hi : i ≤ depth r) (x : Mem D)
    (hx : ∀ t < 2^r, zabs (x t) < 2^b) :
    ShortLeft D (tier r b i) (front D r b i x) := by
  induction i with
  | zero =>
    change ShortLeft D ⟨r,b,1⟩ x
    intro j hj t ht
    change j < 1 at hj
    change t < 2^r at ht
    change zabs (row D (2^r) x j t) < 2^b
    rw [show j = 0 by omega, root_row, tab_at _ _ ht]
    exact hx _ ht
  | succ i ih =>
    have hC := fits r b (i+1) hi
    rw [tier_step] at hC ⊢
    rw [front_step]
    exact down_short D hC (ih (by omega))

theorem back_ok (r b i : ℕ) (hi : i ≤ depth r) (x y z : Mem D)
    (hz : Realizes D (tier r b i) (front D r b i x) (front D r b i y) z) :
    Realizes D (tier r b 0) x y (back D r b i z) := by
  induction i generalizing z with
  | zero => exact hz
  | succ i ih =>
    have hC := fits r b (i+1) hi
    rw [tier_step] at hC hz
    rw [front_step, front_step] at hz
    rw [back_step]
    apply ih (by omega)
    exact up_ok D (fits r b i (by omega)) hC
      (fun h => by have := (stopped r b i).mp h; omega) hz

theorem run_eq (r b : ℕ) (x y : Mem D) :
    run D r b x y = CoeffFFT.product D r b x y := by
  have h := back_ok D r b (depth r) le_rfl x y _
    (bottom_ok D (fits r b _ le_rfl) ((stopped r b _).mpr le_rfl) _ _)
  have h0 := h 0 (show 0 < 1 by decide)
  change run D r b x y =
    CoeffFFT.product D r b (row D (2^r) x 0) (row D (2^r) y 0) at h0
  rw [root_row, root_row, clip_product] at h0
  exact h0

theorem column (x y : Rg D) (hx : cnorm x ≤ 16) :
    embed D.N D.N (run D D.e 5 (Schoolbook.coeff x) (Schoolbook.coeff y)) = x*y := by
  rw [run_eq]
  exact CoeffFFT.column D x y hx

/-! ## One linear output scan at the leaves

At output address a, the two source addresses share its block prefix.
The inner loop has at most eight iterations and only changes the low
three bits or fewer. Each iteration uses the existing loaded tape kernel.
-/
namespace Scan

def mulWord (b : ℕ) (x y : ZMod D.q) : ZMod D.q :=
  (Circuit.Ops.ofBits (Tape.Prog.run LogHalf.mulMain
    (Kernel.loaded D.K b x.val y.val) 1) : ℕ)

theorem mulWord_eq (b : ℕ) (x y : ZMod D.q) (hx : zabs x < 2^b) :
    mulWord D b x y = scalar D b x y := by
  rw [mulWord, Kernel.run_scalar D b x y hx]
  change (Circuit.Ops.ofBits (Circuit.Component.bitsBE D.K (scalar D b x y).val) : ZMod D.q) = _
  rw [Circuit.Ops.ofBits_bitsBE_of_lt ((ZMod.val_lt _).trans_le D.q_le),
    ZMod.natCast_zmod_val]

def rhs (n k i : ℕ) := if i ≤ k then k-i else n+k-i

theorem rhs_lt {n k i : ℕ} (hk : k < n) (hi : i < n) : rhs n k i < n := by
  unfold rhs
  split <;> omega

theorem diagonal {n k i : ℕ} (hk : k < n) (hi : i < n) (f : Mem D) :
    (∑ j ∈ range n, if i+j = k then f j else 0) -
    (∑ j ∈ range n, if i+j = n+k then f j else 0) =
      if i ≤ k then f (rhs n k i) else -f (rhs n k i) := by
  rw [← sum_sub_distrib, sum_eq_single_of_mem _ (mem_range.mpr (rhs_lt hk hi))]
  · unfold rhs
    split
    · rename_i h
      simp only [ite_eq_left (show i+(k-i) = k by omega),
        ite_eq_right (show i+(k-i) ≠ n+k by omega), sub_zero]
    · rename_i h
      simp only [ite_eq_right (show i+(n+k-i) ≠ k by omega),
        ite_eq_left (show i+(n+k-i) = n+k by omega), zero_sub]
  · intro j hj hne
    rw [mem_range] at hj
    unfold rhs at hne
    rw [ite_eq_right (by split at hne <;> omega),
      ite_eq_right (by split at hne <;> omega), sub_zero]

def cell (n b : ℕ) (x y : Mem D) (a : ℕ) : ZMod D.q :=
  let k := a%n
  let base := a/n*n
  ∑ i ∈ range n,
    let t := mulWord D b (x (base+i)) (y (base+rhs n k i))
    if i ≤ k then t else -t

theorem cell_eq {s : Shape} {x : Mem D} (hx : ShortLeft D s x) (y : Mem D)
    {j k : ℕ} (hj : j < s.count) (hk : k < s.n) :
    cell D s.n s.bits x y (j*s.n+k) =
      leaf D s.n s.bits (row D s.n x j) (row D s.n y j) k := by
  have hn : 0 < s.n := Nat.two_pow_pos _
  have hd : (j*s.n+k)/s.n = j := by
    rw [mul_comm j, Nat.mul_add_div hn, Nat.div_eq_of_lt hk, add_zero]
  have hm : (j*s.n+k)%s.n = k := by
    rw [mul_comm j, Nat.mul_add_mod, Nat.mod_eq_of_lt hk]
  rw [cell, hd, hm, leaf, tab_at _ _ hk, tab_at _ _ (by omega), tab_at _ _ (by omega),
    ← sum_sub_distrib]
  refine sum_congr rfl fun i hi => ?_
  rw [mem_range] at hi
  have h := hx j hj i hi
  rw [row, ite_eq_left hi] at h
  have e := diagonal D hk hi (fun t =>
    scalar D s.bits (row D s.n x j i) (row D s.n y j t))
  simp only [row, ite_eq_left hi, ite_eq_left (rhs_lt hk hi)] at e
  simp only [row, ite_eq_left hi, mulWord_eq D _ _ _ h]
  exact e.symm

def leaves (L : ℕ) (s : Shape) (x y : Mem D) : Mem D :=
  tab L 0 (cell D s.n s.bits x y)

theorem leaves_eq {s : Shape} {L : ℕ} (hL : s.cells = L)
    {x : Mem D} (hx : ShortLeft D s x) (y : Mem D) :
    leaves D L s x y = bottom D L s x y := by
  funext a
  by_cases ha : a < L
  · have hn : 0 < s.n := Nat.two_pow_pos _
    have hj : a/s.n < s.count := (Nat.div_lt_iff_lt_mul hn).mpr (ha.trans_eq hL.symm)
    have hk := Nat.mod_lt a hn
    rw [leaves, tab_at _ _ ha, bottom, ← Nat.div_add_mod' a s.n,
      pack_at D _ hL.le hj hk, cell_eq D hx y hj hk]
  · simp only [leaves, bottom, pack, tab, dite_eq_right ha]

def compute (r b : ℕ) (x y : Mem D) : Mem D :=
  let h := depth r
  let u := front D r b h x
  let v := front D r b h y
  let z := leaves D (width r) (tier r b h) u v
  row D (2^r) (back D r b h z) 0

theorem compute_eq (r b : ℕ) (x y : Mem D) (hx : ∀ t < 2^r, zabs (x t) < 2^b) :
    compute D r b x y = CoeffFFT.product D r b x y := by
  rw [← run_eq, compute, run]
  rw [leaves_eq D (L := width r) (active r b (depth r)) (front_short D r b _ le_rfl x hx)]

theorem column (x y : Rg D) (hx : cnorm x ≤ 16) :
    embed D.N D.N (compute D D.e 5 (Schoolbook.coeff x) (Schoolbook.coeff y)) = x*y := by
  have hb (i : ℕ) (hi : i < D.N) : zabs (Schoolbook.coeff x i) < 2^5 := by
    rw [Schoolbook.coeff, dite_eq_left hi]
    exact ((zabs_coeffs_le_cnorm _ _).trans hx).trans_lt (by decide)
  rw [compute_eq D _ _ _ _ hb]
  exact CoeffFFT.column D x y hx

theorem reads {s : Shape} {a i : ℕ} (ha : a < s.cells) (hi : i < s.n) :
    a/s.n*s.n+i < s.cells ∧ a/s.n*s.n+rhs s.n (a%s.n) i < s.cells := by
  have hn : 0 < s.n := Nat.two_pow_pos _
  have hj : a/s.n < s.count := (Nat.div_lt_iff_lt_mul hn).mpr ha
  exact ⟨addr_lt hj hi, addr_lt hj (rhs_lt (Nat.mod_lt a hn) hi)⟩

/-- Sum of the loaded tape times in the single leaf scan. -/
def time (s : Shape) (x y : Mem D) :=
  ∑ a ∈ range s.cells, ∑ i ∈ range s.n,
    let base := a/s.n*s.n
    Tape.Prog.exactTime LogHalf.mulMain (Kernel.loaded D.K s.bits
      (x (base+i)).val (y (base+rhs s.n (a%s.n) i)).val)

theorem time_le (s : Shape) (x y : Mem D) :
    time D s x y ≤ 10000*(D.K+1)*(s.count * leafCost s.n s.bits) := by
  calc
    _ ≤ ∑ _a ∈ range s.cells, ∑ _i ∈ range s.n, 10000*(D.K+1)*(s.bits+1) :=
      sum_le_sum fun _ _ => sum_le_sum fun _ _ => Kernel.time _ _ _ _
    _ = 10000*(D.K+1)*(s.count * (s.n^2*(s.bits+1))) := by
      simp only [sum_const, card_range, smul_eq_mul, Shape.cells]
      ring
    _ ≤ _ := by
      apply Nat.mul_le_mul_left
      apply Nat.mul_le_mul_left
      unfold leafCost
      rw [mul_assoc 16 (s.n^2)]
      omega

end Scan

/-! ## Work on the linear buffers

The existing local charge includes two forward transforms and one inverse
transform per parent. Count outer linear concatenation and padding separately.
-/
def stageWork (s : Shape) := s.count * localCost s.p
def pending (s : Shape) := s.count * CoeffFFT.work s.e s.bits

theorem charge (s : Shape) (he : ¬ s.e ≤ 3) :
    stageWork s + pending s.child = pending s := by
  unfold pending
  conv_rhs => rw [CoeffFFT.work, dite_eq_right he, mul_add, ← mul_assoc]
  rfl

theorem balance (r b i : ℕ) (hi : i ≤ depth r) :
    (∑ j ∈ range i, stageWork (tier r b j)) + pending (tier r b i) =
      CoeffFFT.work r b := by
  induction i with
  | zero => simp [pending, tier]
  | succ i ih =>
    have he : ¬ (tier r b i).e ≤ 3 := fun h => by have := (stopped r b i).mp h; omega
    rw [sum_range_succ, tier_step, add_assoc, charge _ he, ih (by omega)]

def levels (r b : ℕ) := ∑ i ∈ range (depth r), stageWork (tier r b i)

theorem levels_eq (r b : ℕ) :
    let s := tier r b (depth r)
    levels r b + s.count * leafCost s.n s.bits = CoeffFFT.work r b := by
  have h := balance r b (depth r) le_rfl
  rw [pending, CoeffFFT.work,
    dite_eq_left ((stopped r b _).mpr le_rfl)] at h
  exact h

/-- Outer full-width writes in the two forward folds, leaf scan and reverse fold. -/
def writes (r : ℕ) := (3*depth r+1)*width r

theorem writes_le (r : ℕ) :
    writes r ≤ 2*2^r*(r+1)*(3*depth r+1) := by
  rw [writes, mul_comm]
  exact Nat.mul_le_mul_right _ (width_le r)

/-- Mixed accounting in the seed word model with actual loaded leaf times.
Allow eight word units per outer packed cell for indexing, reading, padding,
and writing. The public schedule and the scalar tapes are supplied. -/
def cost (r b : ℕ) (x y : Mem D) :=
  let h := depth r
  10000*(D.K+1)*(levels r b + 8*writes r) +
    Scan.time D (tier r b h) (front D r b h x) (front D r b h y)

theorem cost_le (r b : ℕ) (x y : Mem D) :
    cost D r b x y ≤ 10000*(D.K+1)*(CoeffFFT.work r b + 8*writes r) := by
  apply le_trans (Nat.add_le_add_left (Scan.time_le D (tier r b (depth r))
    (front D r b (depth r) x) (front D r b (depth r) y)) _)
  rw [← mul_add, add_right_comm, levels_eq]

theorem cost_bound (r b : ℕ) (x y : Mem D) :
    cost D r b x y ≤ 10000*(D.K+1)*(2112*2^r*(r+1)*(b+5*r+1)) := by
  apply (cost_le D r b x y).trans
  apply Nat.mul_le_mul_left
  apply (Nat.add_le_add (work_bound r b) (Nat.mul_le_mul_left 8 (writes_le r))).trans
  have hd : depth r ≤ r := Nat.clog_le_of_le_pow
    ((Nat.sub_le r 2).trans Nat.lt_two_pow_self.le)
  calc
    _ = 2^r*(r+1)*(2048*(b+5*r+1)+16*(3*depth r+1)) := by ring
    _ ≤ 2^r*(r+1)*(2112*(b+5*r+1)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

/-! ## Interface for a separate full-grid implementation of pass

The same 8*L scratch width works at every tier. Only values inside
the active grid are required of the transform. In particular, it need
not provide a zero tail or a zero high half on the inverse output.
-/
namespace Grid

def atCell (p : Plan) (j k t : ℕ) := (j*p.T+k)*p.P+t

def get (p : Plan) (g : Mem D) (j k : ℕ) : Mem D :=
  fun t => g (atCell p j k t)

def Holds (s : Shape) (g : Mem D) (f : ℕ → ℕ → Mem D) : Prop :=
  ∀ j < s.count, ∀ k < s.p.T, ∀ t < s.p.P, get D s.p g j k t = f j k t

def put (L : ℕ) (s : Shape) (f : ℕ → ℕ → Mem D) : Mem D :=
  pack D (8*L) (s.count*s.p.T) s.p.P fun a => f (a/s.p.T) (a%s.p.T)

theorem capacity {s : Shape} {L : ℕ} (hL : s.cells ≤ L) :
    s.count*s.p.T*s.p.P ≤ 8*L := by
  rw [mul_assoc, Shape.grid]
  exact Nat.mul_le_mul_left 8 hL

theorem inside {s : Shape} {L j k t : ℕ} (hL : s.cells ≤ L)
    (hj : j < s.count) (hk : k < s.p.T) (ht : t < s.p.P) :
    atCell s.p j k t < 8*L :=
  (addr_lt (addr_lt hj hk) ht).trans_le (capacity hL)

theorem put_ok {s : Shape} {L : ℕ} (hL : s.cells ≤ L) (f : ℕ → ℕ → Mem D) :
    Holds D s (put D L s f) f := by
  intro j hj k hk t ht
  rw [get, atCell, put, pack_at D _ (capacity hL) (addr_lt hj hk) ht, mul_comm j,
    Nat.mul_add_div s.p.T_pos, Nat.div_eq_of_lt hk, add_zero, Nat.mul_add_mod,
    Nat.mod_eq_of_lt hk]

theorem pack_same {L c n : ℕ} {u v : ℕ → Mem D} (hn : 0 < n)
    (h : ∀ j < c, ∀ i < n, u j i = v j i) :
    pack D L c n u = pack D L c n v := by
  unfold pack
  apply tab_same D
  intro a _
  by_cases hj : a/n < c
  · rw [tab_at _ _ hj, tab_at _ _ hj]
    exact h _ hj _ (Nat.mod_lt _ hn)
  · simp only [tab, dite_eq_right hj]

/-- Contract for a batched transform. The number of batches is s.count. -/
def Implements (s : Shape) (inv : Bool) (op : Mem D → Mem D) : Prop :=
  ∀ (a : Mem D) (f : ℕ → ℕ → Mem D), Holds D s a f →
    Holds D s (op a) (fun j => CoeffFFT.pass s.p inv (f j))

def encode (L : ℕ) (s : Shape) (x : Mem D) :=
  put D L s fun j => chunk s.p (row D s.n x j)

def compress (L : ℕ) (s : Shape) (g : Mem D) :=
  pack D L s.count (s.p.B*s.p.M) fun j =>
    pack D (s.p.B*s.p.M) s.p.B s.p.M fun k => diff s.p (get D s.p g j (2*k+1))

theorem forward {L : ℕ} {s : Shape} (hL : s.cells ≤ L) {op : Mem D → Mem D}
    (hop : Implements D s false op) (x : Mem D) :
    compress D L s (op (encode D L s x)) = down D L s x := by
  have h := hop _ _ (put_ok D hL (fun j => chunk s.p (row D s.n x j)))
  apply pack_same D (Nat.mul_pos s.p.B_pos s.p.M_pos)
  intro j hj a _
  refine congrFun (pack_same D s.p.M_pos ?_) a
  intro k hk t ht
  have ho : 2*k+1 < s.p.T := by unfold Plan.T; omega
  have hp : t < s.p.P := by unfold Plan.P; omega
  have hq : s.p.M+t < s.p.P := by unfold Plan.P; omega
  simp only [encode, diff, h j hj _ ho t hp, h j hj _ ho _ hq]

def inject (L : ℕ) (s : Shape) (z : Mem D) :=
  put D L s fun j k t =>
    if k%2 = 0 then 0 else if t < s.p.M then
      z ((j*s.p.B+k/2)*s.p.M+t) else 0

/-- The full inverse bank before the transform, as used in collapse. -/
def inverseRows (s : Shape) (z : Mem D) (j : ℕ) :=
  bank s.p s.p.T fun k =>
    if k%2 = 0 then fun _ => 0 else
      fun t => if t < s.p.M then row D s.child.n z (j*s.p.B+k/2) t else 0

theorem inject_ok {L : ℕ} {s : Shape} (hL : s.cells ≤ L) (z : Mem D) :
    Holds D s (inject D L s z) (inverseRows D s z) := by
  intro j hj k hk t ht
  rw [inject, put_ok D hL _ j hj k hk t ht, inverseRows, bank,
    tab_at _ _ hk, tab_at _ _ ht, Shape.child_n]
  by_cases he : k%2 = 0 <;> by_cases hm : t < s.p.M <;> simp [he, hm, row]

theorem gather_same (p : Plan) {u v : ℕ → Mem D}
    (h : ∀ k < p.T, ∀ t < p.P, u k t = v k t) :
    gather p u = gather p v := by
  rw [gather_eq, gather_eq]
  funext i
  refine sum_congr rfl fun k hk => sum_congr rfl fun t ht => ?_
  rw [mem_range] at hk ht
  rw [diff, diff, h k hk t (by unfold Plan.P; omega),
    h k hk (p.M+t) (by unfold Plan.P; omega)]

def decode (L : ℕ) (s : Shape) (g : Mem D) :=
  pack D L s.count s.n fun j i =>
    ((2 : ZMod D.q) ^ (D.K-1)) ^ (s.p.l+1) *
      fold3 s.n (gather s.p (get D s.p g j)) i

theorem backward {L : ℕ} {s : Shape} (hL : s.cells ≤ L) {op : Mem D → Mem D}
    (hop : Implements D s true op) (z : Mem D) :
    decode D L s (op (inject D L s z)) = up D L s z := by
  have h := hop _ _ (inject_ok D hL z)
  apply pack_same D (show 0 < s.n from Nat.two_pow_pos _)
  intro j hj i hi
  rw [gather_same D s.p (h j hj), collapse, tab_at _ _ hi]
  rfl

theorem fft_same (p : Plan) (h a : ℕ) (u v : ℕ → Mem D)
    (hu : ∀ k < 2^h, ∀ t < p.P, u k t = v k t) :
    fft p h a u = fft p h a v := by
  induction h generalizing a u v with
  | zero =>
    rw [fft, fft]
    funext k
    by_cases hk : k < 1
    · rw [bank, bank, tab_at _ _ hk, tab_at _ _ hk]
      exact tab_same D (hu k hk)
    · simp only [bank, tab, dite_eq_right hk]
  | succ h ih =>
    rw [pow_succ] at hu
    have he := ih (a*2) (fun i => u (i*2)) (fun i => v (i*2))
      (fun i hi => hu _ (by omega))
    have ho := ih (a*2) (fun i => u (i*2+1)) (fun i => v (i*2+1))
      (fun i hi => hu _ (by omega))
    rw [fft, fft, he, ho]

/-- Reference implementation for the transform parameter. -/
def batched (L : ℕ) (s : Shape) (inv : Bool) (a : Mem D) : Mem D :=
  let blocks := tab s.count (fun _ _ => 0) fun j => CoeffFFT.pass s.p inv (get D s.p a j)
  put D L s blocks

theorem batched_ok {L : ℕ} {s : Shape} (hL : s.cells ≤ L) (inv : Bool) :
    Implements D s inv (batched D L s inv) := by
  intro a f ha j hj k hk t ht
  have h := fft_same D s.p (s.p.l+1) 1 (get D s.p a j) (f j)
    (by rw [← s.p.T_eq]; exact ha j hj)
  have he : CoeffFFT.pass s.p inv (get D s.p a j) = CoeffFFT.pass s.p inv (f j) := by
    unfold CoeffFFT.pass
    rw [h]
  rw [batched, put_ok D hL _ j hj k hk t ht, tab_at _ _ hj, he]

variable (op : Shape → Bool → Mem D → Mem D)

/-- Require the transform contract only for the public tiers actually used. -/
def Ready (r b : ℕ) : Prop :=
  ∀ i < depth r, ∀ inv, Implements D (tier r b i) inv (op (tier r b i) inv)

def descend (r b i : ℕ) (x : Mem D) : Mem D :=
  (List.range i).foldl (fun a k =>
    let s := tier r b k
    compress D (width r) s (op s false (encode D (width r) s a))) x

def ascend (r b i : ℕ) (z : Mem D) : Mem D :=
  (List.range i).foldr (fun k a =>
    let s := tier r b k
    decode D (width r) s (op s true (inject D (width r) s a))) z

def evaluate (r b : ℕ) (x y : Mem D) : Mem D :=
  let h := depth r
  let u := descend D op r b h x
  let v := descend D op r b h y
  let z := Scan.leaves D (width r) (tier r b h) u v
  row D (2^r) (ascend D op r b h z) 0

theorem descend_step (r b i : ℕ) (x : Mem D) :
    descend D op r b (i+1) x = compress D (width r) (tier r b i)
      (op (tier r b i) false (encode D (width r) (tier r b i) (descend D op r b i x))) := by
  simp only [descend, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem ascend_step (r b i : ℕ) (z : Mem D) :
    ascend D op r b (i+1) z = ascend D op r b i (decode D (width r) (tier r b i)
      (op (tier r b i) true (inject D (width r) (tier r b i) z))) := by
  simp only [ascend, List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil]

theorem descend_eq {r b i : ℕ} (hop : Ready D op r b) (hi : i ≤ depth r) (x : Mem D) :
    descend D op r b i x = front D r b i x := by
  induction i with
  | zero => exact Eq.refl x
  | succ i ih =>
    have hs : i ≤ depth r := by omega
    rw [descend_step, ih hs, front_step]
    exact forward D (fits r b i hs) (hop i hi false) (front D r b i x)

theorem ascend_eq {r b i : ℕ} (hop : Ready D op r b) (hi : i ≤ depth r) (z : Mem D) :
    ascend D op r b i z = back D r b i z := by
  induction i generalizing z with
  | zero => exact Eq.refl z
  | succ i ih =>
    have hs : i ≤ depth r := by omega
    rw [ascend_step, ih hs, back_step, backward D (fits r b i hs) (hop i hi true) z]

theorem evaluate_eq {r b : ℕ} (hop : Ready D op r b) (x y : Mem D)
    (hx : ∀ t < 2^r, zabs (x t) < 2^b) :
    evaluate D op r b x y = CoeffFFT.product D r b x y := by
  rw [← Scan.compute_eq D r b x y hx, evaluate, descend_eq D op hop le_rfl,
    descend_eq D op hop le_rfl, ascend_eq D op hop le_rfl]
  rfl

theorem ready_batched (r b : ℕ) : Ready D (batched D (width r)) r b :=
  fun i hi inv => batched_ok D (fits r b i hi.le) inv

theorem column (hop : Ready D op D.e 5) (x y : Rg D) (hx : cnorm x ≤ 16) :
    embed D.N D.N (evaluate D op D.e 5 (Schoolbook.coeff x) (Schoolbook.coeff y)) = x*y := by
  have hb (i : ℕ) (hi : i < D.N) : zabs (Schoolbook.coeff x i) < 2^5 := by
    rw [Schoolbook.coeff, dite_eq_left hi]
    exact ((zabs_coeffs_le_cnorm _ _).trans hx).trans_lt (by decide)
  rw [evaluate_eq D op hop _ _ hb]
  exact CoeffFFT.column D x y hx

/-- Two forward calls and one inverse call each write one input grid
and one output grid per tier. Each has 8L slots, including padding. -/
def gridWrites (r : ℕ) := 6*depth r*(8*width r)

/-- Reference batch accounting, including the transfers across the grid
interface. This does not assign a cost to an arbitrary replacement op. -/
def model (r b : ℕ) (x y : Mem D) :=
  let h := depth r
  let op := batched D (width r)
  10000*(D.K+1)*(levels r b + 8*writes r + 8*gridWrites r) +
    Scan.time D (tier r b h) (descend D op r b h x) (descend D op r b h y)

theorem model_eq (r b : ℕ) (x y : Mem D) :
    model D r b x y = cost D r b x y + 10000*(D.K+1)*(8*gridWrites r) := by
  have h := descend_eq D _ (ready_batched D r b) le_rfl
  rw [model, h x, h y, mul_add (10000*(D.K+1)), add_right_comm]
  rfl

theorem model_bound (r b : ℕ) (x y : Mem D) :
    model D r b x y ≤ 10000*(D.K+1)*(4096*2^r*(r+1)*(b+5*r+1)) := by
  rw [model_eq]
  apply (Nat.add_le_add (cost_bound D r b x y) (le_refl _)).trans
  rw [← mul_add]
  apply Nat.mul_le_mul_left
  have hd : depth r ≤ r := Nat.clog_le_of_le_pow
    ((Nat.sub_le r 2).trans Nat.lt_two_pow_self.le)
  have hg := Nat.mul_le_mul_left 8
    (Nat.mul_le_mul_left (6*depth r) (Nat.mul_le_mul_left 8 (width_le r)))
  apply (Nat.add_le_add (le_refl _) hg).trans
  calc
    _ = 2^r*(r+1)*(2112*(b+5*r+1)+768*depth r) := by ring
    _ ≤ 2^r*(r+1)*(4096*(b+5*r+1)) := Nat.mul_le_mul_left _ (by omega)
    _ = _ := by ring

open SigabaNeo.Circuit

/-- Upper envelope in the larger application, without changing Dims. -/
def envelope (S : ℕ) : Size := 2 * Budget.larger S

theorem larger_bound (S κ : ℕ) (hk : D.K = (dims S κ).K)
    (he : D.e = ringExp S κ) (x y : Mem D) :
    model D D.e 5 x y ≤ (envelope S).evalK κ := by
  let l := Nat.clog 2 (κ+1)
  let r := addr S + 1 + 2*l
  have he' : D.e = r + Nat.clog 2 (l+1) := he
  have hn : 2^D.e ≤ 2^r * (2*(l+1)) := by
    rw [he', pow_add]
    exact Nat.mul_le_mul_left _ (altPow_clog l)
  have hl : Nat.clog 2 (l+1) ≤ l+1 := Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le
  have hr : D.e ≤ r+(l+1) := he'.le.trans (Nat.add_le_add_left hl _)
  apply (model_bound D D.e 5 x y).trans
  rw [hk]
  change _ ≤ 2 * (10000*((dims S κ).K+1) *
    (2048*(2^r*(2*(l+1)))*(r+(l+1)+1)*(5+5*(r+(l+1))+1)))
  rw [mul_left_comm 2, ← mul_assoc 2, ← mul_assoc 2, ← mul_assoc 2]
  apply Nat.mul_le_mul_left
  exact Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 4096 hn) (by omega)) (by omega)

theorem envelope_order (S : ℕ) : IsTheta (envelope S).evalK ⟨3,4⟩ :=
  Size.order_sound (e := envelope S) rfl

end Grid
end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.FlatTree

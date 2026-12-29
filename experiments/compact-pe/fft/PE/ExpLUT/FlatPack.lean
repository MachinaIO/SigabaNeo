import PE.ExpLUT.FlatTree
import PE.ExpLUT.FlatFFT
import PE.ExpLUT.BitStage
import PE.ExpLUT.FFTShape
import PE.ExpLUT.BitPlanes
import PE.ExpLUT.FFTScan

/-!
# Moving between packed tiers and FFT grids

A slide trades each data bit with a known zero a fixed distance away.
Two controlled flips suffice on that domain. Both flips are permutations
on the whole allocation, even on arbitrary padding. Schedules are listed
in execution order, so the corresponding read addresses compose right to left.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.FlatPack
open SigabaNeo SigabaNeo.Lattices Cslib Dim CoeffFFT FlatTree FlatFFT

variable {D : Dims} {R d c k n t u : ℕ}

def toggle (d : ℕ) : Gate := ⟨d, fun _ => true⟩

/-- Each switch needs only direction and a single address plane or a unit. -/
def Legal (R : ℕ) (gs : List Gate) : Prop :=
  ∀ g ∈ gs, g.bit < R ∧ (g = toggle g.bit ∨
    ∃ c < R, c ≠ g.bit ∧ g = controlled g.bit c)

theorem Legal.fits {gs : List Gate} (h : Legal R gs) : FlatFFT.Fits R gs :=
  fun g hg => (h g hg).1

theorem Legal.rev {gs : List Gate} (h : Legal R gs) : Legal R gs.reverse :=
  fun g hg => h g (List.mem_reverse.mp hg)

theorem Legal.join {gs hs : List Gate} (h : Legal R gs) (f : Legal R hs) :
    Legal R (gs ++ hs) := fun g hg => (List.mem_append.mp hg).elim (h g) (f g)

theorem pull_append (gs hs : List Gate) (i : ℕ) :
    FlatFFT.pull (gs ++ hs) i = FlatFFT.pull gs (FlatFFT.pull hs i) := by simp [FlatFFT.pull]

theorem Legal.undo {gs : List Gate} (h : Legal R gs) (i : ℕ) :
    FlatFFT.pull gs.reverse (FlatFFT.pull gs i) = i := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have e : ∀ j, g.read (g.read j) = j := by
      intro j
      rcases (h g (by simp)).2 with a | ⟨b,_,hb,a⟩
      · conv_lhs => rw [a]
        simp [toggle, Gate.read]
      · conv_lhs => rw [a]
        apply Nat.eq_of_testBit_eq
        intro l
        by_cases hl : l = g.bit <;> simp [Gate.bit_read, controlled, hb, hl]
    rw [List.reverse_cons, pull_append]
    change FlatFFT.pull gs.reverse (g.read (g.read (FlatFFT.pull gs i))) = _
    rw [e]
    exact ih (fun g hg => h g (by simp [hg]))

/-- Every stage materializes exactly F words using the existing one-bit switch. -/
def moves (R : ℕ) (gs : List Gate) (x : Mem D) : Mem D :=
  gs.foldl (fun v g => tab (2^R) 0 (BitStage.stage .route g.bit g.mask v)) x

theorem moves_at {gs : List Gate} (h : Legal R gs) (x : Mem D) {i : ℕ}
    (hi : i < 2^R) : moves R gs x i = x (FlatFFT.pull gs i) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih =>
    have ht : Legal R gs := fun a ha => h a (by simp [ha])
    change moves R gs (tab (2^R) 0 (BitStage.stage .route g.bit g.mask x)) i = _
    rw [ih ht, tab_at _ _ (pull_lt ht.fits hi), BitStage.stage_route]
    change _ = x (g.read (FlatFFT.pull gs i))
    simp [Gate.read, apply_ite x]

def trade (d c : ℕ) := [controlled c d, controlled d c]

theorem trade_at (h : d < c) (ht : t < 2^d) (v b : ℕ) (hb : b < 2) :
    FlatFFT.pull (trade d c) ((v*2+b)*2^c+t) = v*2^(c+1)+(b*2^d+t) := by
  let i := (v*2+b)*2^c+t
  have ht' := ht.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) h.le)
  have hd : i.testBit d = false := (bit_low ht' h _).trans (Nat.testBit_lt_two_pow ht)
  have hc : i.testBit c = decide (b%2 = 1) := by
    dsimp only [i]
    rw [bit_high ht' le_rfl]
    simp [Nat.testBit_zero, Nat.add_mod]
  change (controlled c d).read ((controlled d c).read i) = _
  have hm : ((controlled d c).read i).testBit d = i.testBit c := by
    simp [Gate.bit_read, controlled, hd]
  unfold Gate.read
  unfold Gate.read at hm
  simp only [controlled] at hm ⊢
  simp only [hm]
  rcases (show b = 0 ∨ b = 1 by omega) with rfl | rfl
  · simp at hc
    simp only [hc, Bool.false_eq_true, ite_false]
    simp [i, pow_succ, mul_assoc, mul_comm]
  · simp at hc
    simp only [hc, ite_true]
    have hu := BitStage.flip_up hd
    have he : (i ^^^ 2^d).testBit c = true := by
      simp [Nat.testBit_xor, h.ne, hc]
    have hf := BitStage.flip_down he
    rw [hu] at hf ⊢
    dsimp [i] at hf ⊢
    rw [pow_succ]
    ring_nf at hf ⊢
    omega

/-- The data field has n bits, the gap has k bits, and d low bits pass through. -/
def slide (d k : ℕ) : ℕ → List Gate
  | 0 => []
  | n+1 => slide (d+1) k n ++ trade d (d+k)

theorem slide_length (d k n : ℕ) : (slide d k n).length = 2*n := by
  induction n generalizing d with
  | zero => rfl
  | succ n ih => simp [slide, trade, ih, Nat.mul_succ]

theorem slide_legal (hk : 0 < k) (hn : d+k+n ≤ R) : Legal R (slide d k n) := by
  induction n generalizing d with
  | zero => simp [slide, Legal]
  | succ n ih =>
    rw [slide]
    refine (ih (d := d+1) (by omega)).join ?_
    intro g hg
    simp only [trade, List.mem_cons, List.not_mem_nil, or_false] at hg
    rcases hg with rfl | rfl
    · exact ⟨by change d+k < R; omega, Or.inr ⟨d, by omega, by change d ≠ d+k; omega, rfl⟩⟩
    · exact ⟨by change d < R; omega, Or.inr ⟨d+k, by omega, by change d+k ≠ d; omega, rfl⟩⟩

theorem slide_at (hk : 0 < k) (ht : t < 2^d) (hu : u < 2^n) (a : ℕ) :
    FlatFFT.pull (slide d k n) ((a*2^n+u)*2^(d+k)+t) =
      a*2^(d+k+n)+(u*2^d+t) := by
  induction n generalizing d t u with
  | zero =>
    simp only [pow_zero] at hu
    simp [show u = 0 by omega, slide, FlatFFT.pull]
  | succ n ih =>
    rw [pow_succ] at hu
    have hu' : u/2 < 2^n := by omega
    have hb : u%2 < 2 := by omega
    have hl : u%2*2^d+t < 2^(d+1) := by
      rw [pow_succ']
      exact FlatTree.addr_lt hb ht
    have he : a*2^(n+1)+u = (a*2^n+u/2)*2+u%2 := by
      rw [pow_succ, ← mul_assoc, add_mul]
      omega
    rw [slide, pull_append, he, trade_at (by omega) ht _ _ hb,
      show d+k+1 = d+1+k by omega, ih hl hu',
      show d+1+k+n = d+k+(n+1) by omega, pow_succ 2 d]
    conv_rhs => arg 2; arg 1; lhs; rw [show u = u/2*2+u%2 by omega]
    ring

/-! ## Layout -/

def mu (s : Shape) := s.e - s.p.l

theorem columns (s : Shape) : s.p.m = 2^mu s := by
  simp only [Shape.p, Plan.m, Plan.B, plan, ← pow_add, mu]
  congr 1
  omega

theorem half (s : Shape) : s.p.M = 2^(mu s+1) := by
  rw [Plan.M, columns, pow_succ']

theorem pitch (s : Shape) : s.p.P = 2^(mu s+2) := by
  rw [Plan.P, half, pow_succ' 2 (mu s+1)]

theorem split (s : Shape) : mu s + s.p.l = s.e := by
  change s.e - s.e/2 + s.e/2 = _
  omega

structure Room (R : ℕ) (s : Shape) : Prop where
  size : s.e + 3 ≤ R
  count : s.count ≤ 2^(R-(s.e+3))

variable {s : Shape}

theorem Room.of_grid (he : s.e+3 ≤ R) (hc : s.count*(s.p.T*s.p.P) ≤ 2^R) :
    Room R s := by
  refine ⟨he, ?_⟩
  apply Nat.le_of_mul_le_mul_right _ (Nat.two_pow_pos (s.e+3))
  rw [← pow_add, Nat.sub_add_cancel he]
  rw [Shape.grid, Shape.cells, Shape.n] at hc
  rw [pow_add]
  convert hc using 1
  ring

def toGrid (R : ℕ) (s : Shape) :=
  slide s.e 3 (R-(s.e+3)) ++ slide (mu s) 2 s.p.l

def toOdd (R : ℕ) (s : Shape) :=
  slide (mu s+1) 2 (R-(mu s+3)) ++ [toggle (mu s+2)]

theorem grid_legal (h : Room R s) : Legal R (toGrid R s) := by
  have := h.size
  have := split s
  exact (slide_legal (by decide) (by omega)).join (slide_legal (by decide) (by omega))

theorem odd_legal (h : Room R s) : Legal R (toOdd R s) := by
  have := h.size
  have := split s
  apply (slide_legal (by decide) (by omega)).join
  intro g hg
  simp only [List.mem_singleton] at hg
  subst g
  exact ⟨by change mu s+2 < R; omega, Or.inl rfl⟩

theorem grid_length (h : Room R s) : (toGrid R s).length = 2*(R-(mu s+3)) := by
  have := h.size
  have := split s
  rw [toGrid, List.length_append, slide_length, slide_length]
  omega

theorem odd_length (R : ℕ) (s : Shape) :
    (toOdd R s).length = 2*(R-(mu s+3))+1 := by
  simp [toOdd, slide_length]

variable {j : ℕ}

theorem grid_at (h : Room R s) (hj : j < s.count) (hk : k < s.p.B) (ht : t < s.p.m) :
    FlatFFT.pull (toGrid R s) (Grid.atCell s.p j k t) = j*s.n+(k*s.p.m+t) := by
  have hm := split s
  have hl : k*2^mu s+t < 2^s.e := by
    rw [← columns, plan_size]
    exact FlatTree.addr_lt hk ht
  rw [columns] at ht
  rw [toGrid, pull_append, Grid.atCell, Plan.T, ← mul_assoc, Plan.B, pitch,
    slide_at (by decide) ht hk, show mu s + 2 + s.p.l = s.e+2 by omega,
    show j*2*2^(s.e+2) = (0*2^(R-(s.e+3))+j)*2^(s.e+3) by
      simp only [zero_mul, zero_add, pow_succ' 2 (s.e+2), mul_assoc],
    slide_at (by decide) hl (hj.trans_le h.count), zero_mul, zero_add, columns]
  rfl

theorem child_bound (h : Room R s) (hj : j < s.count) (hk : k < s.p.B) :
    j*s.p.B+k < 2^(R-(mu s+3)) := by
  have := split s
  have := h.size
  rw [show R-(mu s+3) = R-(s.e+3)+s.p.l by omega, pow_add]
  exact FlatTree.addr_lt (hj.trans_le h.count) hk

theorem odd_at (h : Room R s) (hj : j < s.count) (hk : k < s.p.B) (ht : t < s.p.M) :
    FlatFFT.pull (toOdd R s) (Grid.atCell s.p j (2*k+1) t) =
      (j*s.p.B+k)*s.p.M+t := by
  let v := j*s.p.B+k
  have hp := ht.trans_le (show s.p.M ≤ s.p.P by unfold Plan.P; omega)
  rw [pitch] at hp
  have hi : (v*2*2^(mu s+2)+t).testBit (mu s+2) = false := by
    rw [bit_high hp le_rfl]
    simp [Nat.testBit_zero]
  have he : Grid.atCell s.p j (2*k+1) t = (v*2*2^(mu s+2)+t) ^^^ 2^(mu s+2) := by
    rw [BitStage.flip_up hi, Grid.atCell, pitch, Plan.T]
    unfold v
    ring
  rw [half] at ht
  rw [toOdd, pull_append, he]
  simp only [FlatFFT.pull, List.foldr_cons, List.foldr_nil, toggle, Gate.read,
    ite_true, Nat.xor_xor_cancel_right]
  have ha := slide_at (k := 2) (by decide) ht (child_bound h hj hk) 0
  simp only [zero_mul, zero_add, pow_succ' 2 (mu s+2), ← mul_assoc] at ha
  rw [half]
  exact ha

theorem compact_at (h : Room R s) (hj : j < s.count) (hk : k < s.p.B) (ht : t < s.p.M) :
    FlatFFT.pull (toOdd R s).reverse ((j*s.p.B+k)*s.p.M+t) =
      Grid.atCell s.p j (2*k+1) t := by
  rw [← odd_at h hj hk ht, (odd_legal h).undo]

/-! ## Pointwise padding and the odd-row difference -/

theorem Room.capacity (h : Room R s) : s.count*s.p.T*s.p.P ≤ 2^R := by
  rw [mul_assoc, Shape.grid, Shape.cells, Shape.n, mul_left_comm, ← mul_assoc,
    show 8 = 2^3 by decide, mul_assoc, mul_comm (2^3), ← pow_add]
  apply (Nat.mul_le_mul_right _ h.count).trans
  rw [← pow_add, Nat.sub_add_cancel h.size]

theorem Room.inside (h : Room R s) (hj : j < s.count) (hk : k < s.p.T)
    (ht : t < s.p.P) : Grid.atCell s.p j k t < 2^R :=
  (FlatTree.addr_lt (FlatTree.addr_lt hj hk) ht).trans_le h.capacity

theorem top_false (ht : t < 2^(d+1)) : t.testBit d = false ↔ t < 2^d := by
  refine ⟨fun h => ?_, Nat.testBit_lt_two_pow⟩
  have e := BitStage.flip_lt (Nat.lt_succ_self d) ht
  rw [BitStage.flip_up h, pow_succ] at e
  omega

theorem column_bit (hd : d < mu s+2) (ht : t < s.p.P) (j k : ℕ) :
    (Grid.atCell s.p j k t).testBit d = t.testBit d := by
  rw [Grid.atCell, pitch]
  rw [pitch] at ht
  exact bit_low ht hd _

theorem top_row (hk : k < s.p.T) (ht : t < s.p.P) (j : ℕ) :
    (Grid.atCell s.p j k t).testBit (s.e+2) = false ↔ k < s.p.B := by
  have he := split s
  rw [pitch] at ht
  rw [s.p.T_eq] at hk
  rw [Grid.atCell, pitch, bit_high ht (by omega), show s.e+2-(mu s+2) = s.p.l by omega,
    s.p.T_eq, bit_low hk (by omega), top_false hk]
  rfl

theorem odd_bit (ht : t < s.p.P) (j k : ℕ) :
    (Grid.atCell s.p j k t).testBit (mu s+2) = true ↔ k%2 ≠ 0 := by
  rw [pitch] at ht
  rw [Grid.atCell, pitch, bit_high ht le_rfl, Nat.sub_self, Nat.testBit_zero,
    decide_eq_true_eq, Plan.T, ← mul_assoc, mul_comm j 2, mul_assoc, Nat.mul_add_mod]
  omega

/-- A single address plane controls a pointwise select against zero. -/
def keep (R d : ℕ) (b : Bool) (x : Mem D) : Mem D :=
  tab (2^R) 0 fun i => if i.testBit d = b then x i else 0

def encode (R : ℕ) (s : Shape) (x : Mem D) : Mem D :=
  keep R (s.e+2) false (keep R (mu s+1) false (keep R (mu s) false
    (moves R (toGrid R s) x)))

def inject (R : ℕ) (s : Shape) (x : Mem D) : Mem D :=
  keep R (mu s+2) true (keep R (mu s+1) false (moves R (toOdd R s) x))

def subtract (R : ℕ) (s : Shape) (x : Mem D) : Mem D :=
  tab (2^R) 0 (BitStage.stage .minus (mu s+1) (fun _ => true) x)

def compress (R : ℕ) (s : Shape) (x : Mem D) : Mem D :=
  moves R (toOdd R s).reverse (subtract R s x)

theorem encode_ok (h : Room R s) (x : Mem D) :
    Grid.Holds D s (encode R s x) (fun j => chunk s.p (row D s.n x j)) := by
  intro j hj k hk t ht
  have hi := h.inside hj hk ht
  have hp := ht
  rw [pitch] at hp
  have hm : t.testBit (mu s+1) = false ↔ t < s.p.M := by rw [half, top_false hp]
  simp only [Grid.get, encode, keep, tab_at _ _ hi, top_row hk ht,
    column_bit (show mu s+1 < mu s+2 by omega) ht,
    column_bit (show mu s < mu s+2 by omega) ht, hm, chunk]
  by_cases hb : k < s.p.B
  · simp only [hb, ite_true, true_and]
    by_cases hl : t < s.p.M
    · have hl' := hl
      rw [half] at hl'
      have hm' : t.testBit (mu s) = false ↔ t < s.p.m := by rw [columns, top_false hl']
      simp only [hl, ite_true, hm']
      split
      · rename_i ha
        have hn : k*s.p.m+t < s.n := by
          rw [Shape.n, plan_size]
          exact FlatTree.addr_lt hb ha
        rw [moves_at (grid_legal h) _ hi, grid_at h hj hb ha, row, ite_eq_left hn]
      · rfl
    · have hn : ¬ t < s.p.m := by unfold Plan.M at hl; omega
      simp [hl, hn]
  · simp [hb]

theorem inject_ok (h : Room R s) (x : Mem D) :
    Grid.Holds D s (inject R s x) (Grid.inverseRows D s x) := by
  intro j hj k hk t ht
  have hi := h.inside hj hk ht
  have hp := ht
  rw [pitch] at hp
  have hm : t.testBit (mu s+1) = false ↔ t < s.p.M := by rw [half, top_false hp]
  rw [Grid.inverseRows, bank, tab_at _ _ hk, tab_at _ _ ht]
  simp only [Grid.get, inject, keep, tab_at _ _ hi, odd_bit ht,
    column_bit (show mu s+1 < mu s+2 by omega) ht, hm, Shape.child_n]
  by_cases he : k%2 = 0
  · simp [he]
  by_cases hl : t < s.p.M
  · have hb : k/2 < s.p.B := by unfold Plan.T at hk; omega
    have ha := odd_at h hj hb hl
    rw [show 2*(k/2)+1 = k by omega] at ha
    simp [he, hl, row, moves_at (odd_legal h) _ hi, ha]
  · simp [he, hl]

theorem subtract_ok (h : Room R s) (x : Mem D) (hj : j < s.count)
    (hk : k < s.p.T) (ht : t < s.p.M) :
    subtract R s x (Grid.atCell s.p j k t) = diff s.p (Grid.get D s.p x j k) t := by
  have hp : t < s.p.P := by unfold Plan.P; omega
  have hb : (Grid.atCell s.p j k t).testBit (mu s+1) = false := by
    rw [column_bit (by omega) hp]
    rw [half] at ht
    exact Nat.testBit_lt_two_pow ht
  rw [subtract, tab_at _ _ (h.inside hj hk hp)]
  simp only [BitStage.stage, ite_true, BitStage.combine, BitStage.flip_up hb]
  rw [← half, diff, Grid.get, Grid.get, Grid.atCell, Grid.atCell, add_assoc, add_comm t]

theorem compress_at (h : Room R s) (x : Mem D) (hj : j < s.count)
    (hk : k < s.p.B) (ht : t < s.p.M) :
    compress R s x ((j*s.p.B+k)*s.p.M+t) =
      diff s.p (Grid.get D s.p x j (2*k+1)) t := by
  have ho : 2*k+1 < s.p.T := by unfold Plan.T; omega
  have hp : t < s.p.P := by unfold Plan.P; omega
  have hi := pull_lt (odd_legal h).fits (h.inside hj ho hp)
  rw [odd_at h hj hk ht] at hi
  rw [compress, moves_at (odd_legal h).rev _ hi, compact_at h hj hk ht,
    subtract_ok h x hj ho ht]

/-! ## Prefix interface and composition with an arbitrary batched transform -/

theorem row_same {x y : Mem D} (hx : Has x 0 s.cells y) (hj : j < s.count) :
    row D s.n x j = row D s.n y j := by
  funext a
  by_cases ha : a < s.n
  · simpa [row, ha] using hx _ (FlatTree.addr_lt hj ha)
  · simp [row, ha]

theorem encode_eq (h : Room R s) {L : ℕ} (hL : s.cells ≤ L) {x y : Mem D}
    (hx : Has x 0 s.cells y) :
    Grid.Holds D s (encode R s x) (Grid.get D s.p (Grid.encode D L s y)) := by
  intro j hj k hk t ht
  rw [encode_ok h x j hj k hk t ht, Grid.encode, Grid.put_ok D hL _ j hj k hk t ht]
  simp only [row_same hx hj]

theorem inject_eq (h : Room R s) {L : ℕ} (hL : s.cells ≤ L) {x y : Mem D}
    (hx : Has x 0 s.child.cells y) :
    Grid.Holds D s (inject R s x) (Grid.get D s.p (Grid.inject D L s y)) := by
  intro j hj k hk t ht
  rw [inject_ok h x j hj k hk t ht, Grid.inject_ok D hL y j hj k hk t ht]
  have hb : k/2 < s.p.B := by unfold Plan.T at hk; omega
  have he := row_same (s := s.child) hx (FlatTree.addr_lt hj hb)
  rw [Grid.inverseRows, Grid.inverseRows, bank, bank, tab_at _ _ hk, tab_at _ _ hk, he]

theorem compress_eq (h : Room R s) {L : ℕ} (hL : s.child.cells ≤ L)
    {x y : Mem D} (hx : Grid.Holds D s x (Grid.get D s.p y)) :
    Has (compress R s x) 0 s.child.cells (Grid.compress D L s y) := by
  intro i hi
  change s.count*s.p.B*s.child.n ≤ L at hL
  change i < s.count*s.p.B*s.child.n at hi
  rw [Shape.child_n, mul_assoc] at hL hi
  have hj := (Nat.div_lt_iff_lt_mul (Nat.mul_pos s.p.B_pos s.p.M_pos)).mpr hi
  have ha := Nat.mod_lt i (Nat.mul_pos s.p.B_pos s.p.M_pos)
  generalize hu : i / (s.p.B*s.p.M) = u at hj
  generalize hv : i % (s.p.B*s.p.M) = v at ha
  have hk := (Nat.div_lt_iff_lt_mul s.p.M_pos).mpr ha
  have ht := Nat.mod_lt v s.p.M_pos
  have hi' : i = u*(s.p.B*s.p.M)+(v/s.p.M*s.p.M+v%s.p.M) := by
    rw [Nat.div_add_mod', ← hu, ← hv, Nat.div_add_mod']
  rw [zero_add, hi', Grid.compress, pack_at D _ hL hj (FlatTree.addr_lt hk ht),
    pack_at D _ le_rfl hk ht, ← add_assoc, ← mul_assoc, ← add_mul, compress_at h x hj hk ht]
  have ho : 2*(v/s.p.M)+1 < s.p.T := by unfold Plan.T; omega
  rw [diff, diff, hx u hj _ ho _ (show v%s.p.M < s.p.P by unfold Plan.P; omega),
    hx u hj _ ho _ (show s.p.M+v%s.p.M < s.p.P by unfold Plan.P; omega)]

theorem compress_ok (h : Room R s) {L : ℕ} (hL : s.child.cells ≤ L) (x : Mem D) :
    Has (compress R s x) 0 s.child.cells (Grid.compress D L s x) :=
  compress_eq h hL (fun _ _ _ _ _ _ => rfl)

theorem forward (h : Room R s) {L : ℕ} (hL : s.child.cells ≤ L)
    {op : Mem D → Mem D} (hop : Grid.Implements D s false op) {x y : Mem D}
    (hx : Has x 0 s.cells y) :
    Has (compress R s (op (encode R s x))) 0 s.child.cells (down D L s y) := by
  have hl : s.cells ≤ L := by rw [Shape.twice] at hL; omega
  have ha := hop _ _ (encode_eq h hl hx)
  have hb := hop (Grid.encode D L s y) (Grid.get D s.p (Grid.encode D L s y))
    (fun _ _ _ _ _ _ => rfl)
  rw [← Grid.forward D hl hop y]
  apply compress_eq h hL
  intro j hj k hk t ht
  rw [ha j hj k hk t ht, hb j hj k hk t ht]

theorem backward (h : Room R s) {L : ℕ} (hL : s.cells ≤ L)
    {op : Mem D → Mem D} (hop : Grid.Implements D s true op) {x y : Mem D}
    (hx : Has x 0 s.child.cells y) :
    Grid.decode D L s (op (inject R s x)) = up D L s y := by
  have ha := hop _ _ (inject_eq h hL hx)
  have hb := hop (Grid.inject D L s y) (Grid.get D s.p (Grid.inject D L s y))
    (fun _ _ _ _ _ _ => rfl)
  rw [← Grid.backward D hL hop y]
  apply Grid.pack_same D (show 0 < s.n from Nat.two_pow_pos _)
  intro j hj i _
  have he := Grid.gather_same D s.p (u := Grid.get D s.p (op (inject R s x)) j)
    (v := Grid.get D s.p (op (Grid.inject D L s y)) j)
    (fun k hk t ht => (ha j hj k hk t ht).trans (hb j hj k hk t ht).symm)
  rw [he]

/-! ## Full-buffer data scan counts

Each list element is a call of BitStage.stage or a pointwise select. The
counts exclude control generation and the internal snapshots in BitStage.
-/

def routes (D : Dims) (R : ℕ) (gs : List Gate) : List (Mem D → Mem D) :=
  gs.map fun g x => tab (2^R) 0 (BitStage.stage .route g.bit g.mask x)

def encoding (D : Dims) (R : ℕ) (s : Shape) :=
  routes D R (toGrid R s) ++
    [keep R (mu s) false, keep R (mu s+1) false, keep R (s.e+2) false]

def injection (D : Dims) (R : ℕ) (s : Shape) :=
  routes D R (toOdd R s) ++ [keep R (mu s+1) false, keep R (mu s+2) true]

def compression (D : Dims) (R : ℕ) (s : Shape) :=
  subtract R s :: routes D R (toOdd R s).reverse

theorem scans_eq (R : ℕ) (s : Shape) (x : Mem D) :
    (encoding D R s).foldl (fun a f => f a) x = encode R s x ∧
    (injection D R s).foldl (fun a f => f a) x = inject R s x ∧
    (compression D R s).foldl (fun a f => f a) x = compress R s x := by
  simp [encoding, injection, compression, routes, encode, inject, compress, moves,
    List.foldl_map, List.foldr_map]

theorem scans_length (D : Dims) (h : Room R s) :
    (encoding D R s).length = 2*(R-(mu s+3))+3 ∧
    (injection D R s).length = 2*(R-(mu s+3))+3 ∧
    (compression D R s).length = 2*(R-(mu s+3))+2 := by
  simp [encoding, injection, compression, routes, grid_length h, odd_length]

theorem extra_bits (h : Room R s) :
    mu s < R ∧ mu s+1 < R ∧ mu s+2 < R ∧ s.e+2 < R := by
  have := split s
  have := h.size
  omega

def tierScans (D : Dims) (R : ℕ) (s : Shape) :=
  2 * ((encoding D R s).length + (compression D R s).length) + (injection D R s).length

theorem tierScans_eq (D : Dims) (h : Room R s) :
    tierScans D R s = 10*(R-(mu s+3))+13 := by
  obtain ⟨a,b,c⟩ := scans_length D h
  rw [tierScans, a, b, c]
  omega

variable {r b i : ℕ}

theorem room_tier (hr : r+depth r+3 ≤ R) (hi : i ≤ depth r) :
    Room R (tier r b i) := by
  have hm := active r b i
  have hp : 0 < (tier r b i).count := by
    have : 0 < (tier r b i).count * (tier r b i).n := (Nat.two_pow_pos _).trans_eq hm.symm
    exact Nat.pos_of_mul_pos_right this
  have he : (tier r b i).e ≤ r+i := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [← hm]
    exact Nat.le_mul_of_pos_left _ hp
  apply Room.of_grid (by omega)
  rw [Shape.grid, hm, mul_comm, show 8 = 2^3 by decide, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem sweep_room (S κ : ℕ) (hi : i ≤ depth (ringExp S κ)) :
    Room (Sweep.R S κ) (tier (ringExp S κ) b i) :=
  room_tier (by have := Sweep.capacity S κ; have := depth_le (ringExp S κ); omega) hi

open Finset in
theorem total_writes (D : Dims) (hr : r+depth r+3 ≤ R) (b : ℕ) :
    (∑ i ∈ range (depth r), tierScans D R (tier r b i) * 2^R) ≤
      depth r * ((10*R+13)*2^R) := by
  apply le_trans (b := ∑ _i ∈ range (depth r), (10*R+13)*2^R)
  · refine sum_le_sum fun i hi => Nat.mul_le_mul_right _ ?_
    rw [tierScans_eq D (room_tier hr (mem_range.mp hi).le)]
    omega
  · simp

/-! ## Composition across tiers

The transform and decoder need only their active-grid contracts. The
leaf driver may return any bank realizing the short products on its prefix.
-/

variable (op : Shape → Bool → Mem D → Mem D) (decode : Shape → Mem D → Mem D)

def descend (R r b i : ℕ) (x : Mem D) :=
  (List.range i).foldl (fun a k =>
    let s := tier r b k
    compress R s (op s false (encode R s a))) x

def ascend (R r b i : ℕ) (z : Mem D) :=
  (List.range i).foldr (fun k a =>
    let s := tier r b k
    decode s (op s true (inject R s a))) z

def Decodes (r b : ℕ) : Prop :=
  ∀ i < depth r, ∀ g, let s := tier r b i
    Has (decode s g) 0 s.cells (Grid.decode D (width r) s g)

theorem descend_ok (hr : r+depth r+3 ≤ R) (hop : Grid.Ready D op r b)
    (hi : i ≤ depth r) (x : Mem D) :
    Has (descend op R r b i x) 0 (tier r b i).cells (front D r b i x) := by
  induction i with
  | zero => intro j _; rw [zero_add]; rfl
  | succ i ih =>
    have hc := FlatTree.fits r b (i+1) hi
    rw [tier_step] at hc
    rw [front_step, tier_step]
    simp only [descend, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact forward (room_tier hr (by omega : i ≤ depth r)) hc (hop i hi false)
      (ih (by omega))

theorem ascend_ok (hr : r+depth r+3 ≤ R) (hop : Grid.Ready D op r b)
    (hd : Decodes decode r b) (hi : i ≤ depth r) {x y : Mem D}
    (hx : Has x 0 (tier r b i).cells y) :
    Has (ascend op decode R r b i x) 0 (2^r) (back D r b i y) := by
  induction i generalizing x y with
  | zero => rw [active, Nat.add_zero] at hx; exact hx
  | succ i ih =>
    have hl : i ≤ depth r := by omega
    rw [tier_step] at hx
    rw [back_step]
    simp only [ascend, List.range_succ, List.foldr_append, List.foldr_cons, List.foldr_nil]
    apply ih hl
    rw [← backward (room_tier hr hl) (FlatTree.fits r b i hl) (hop i hi true) hx]
    exact hd i hi _

def evaluate (leafOp : Mem D → Mem D → Mem D) (R r b : ℕ) (x y : Mem D) :=
  let f := descend op R r b (depth r)
  ascend op decode R r b (depth r) (leafOp (f x) (f y))

theorem evaluate_ok (hr : r+depth r+3 ≤ R) (hop : Grid.Ready D op r b)
    (hd : Decodes decode r b) (leafOp : Mem D → Mem D → Mem D)
    (hl : ∀ u v, ShortLeft D (tier r b (depth r)) u →
      Realizes D (tier r b (depth r)) u v (leafOp u v))
    (x y : Mem D) (hx : ∀ t < 2^r, zabs (x t) < 2^b) :
    Has (evaluate op decode leafOp R r b x y) 0 (2^r) (CoeffFFT.product D r b x y) := by
  let f := descend op R r b (depth r)
  let z := leafOp (f x) (f y)
  have ha := descend_ok op hr hop le_rfl
  have hs : ShortLeft D (tier r b (depth r)) (f x) := by
    intro j hj
    rw [show row D (tier r b (depth r)).n (f x) j = _ from row_same (ha x) hj]
    exact front_short D r b _ le_rfl x hx j hj
  have hz : Realizes D (tier r b (depth r)) (front D r b (depth r) x)
      (front D r b (depth r) y) z := by
    intro j hj
    rw [← row_same (ha x) hj, ← row_same (ha y) hj]
    exact hl _ _ hs j hj
  have hb := back_ok D r b _ le_rfl x y z hz 0 (show 0 < 1 by decide)
  change row D (2^r) (back D r b (depth r) z) 0 =
    CoeffFFT.product D r b (row D (2^r) x 0) (row D (2^r) y 0) at hb
  rw [root_row, root_row, root_row, clip_product] at hb
  intro t ht
  rw [← hb, tab_at _ _ ht]
  exact ascend_ok op decode hr hop hd le_rfl (x := z) (y := z)
    (fun i _ => by rw [zero_add]) t ht

/-! ## Individual physical scans

The driver supplies moveBit for each scan. A controlled flip also needs
the other digit, specified here as a public constant. No control bank is
assumed initialized, apart from the unit at U[0].
-/

namespace Wire
open SigabaNeo.Circuit Stripes

variable {κ : ℕ} {p : Plan} {e : Env} {a : Bank D}

def scratch := ["X","B","Dg","H","direct","wrap","digitBit"]

def Physical (R : ℕ) (f : Mem D → Mem D) : Prop :=
  ∃ d < R, ∃ code : Node, ∀ (κ : ℕ) (p : Plan) (e : Env) (a : Bank D) (x : Mem D),
    BitStage.Ready D p e R d → 2^R < D.q → a "U" 0 = 1 → Has (a "X") 0 (2^R) x →
    ∃ out, Runs D κ p e code a out ∧ Preserves a out scratch ∧
      Has (out "X") 0 (2^R) (f x) ∧ ∀ i, 2^R ≤ i → out "X" i = a "X" i

theorem room (h : BitStage.Ready D p e R d) : Sweep.Room D p e (2^R) :=
  ⟨h.width, h.length, (Nat.le_add_right _ _).trans h.room⟩

theorem direction (h : BitStage.Ready D p e R d) (hq : 2^R < D.q) (hu : a "U" 0 = 1) :
    ∃ v, Runs D κ p e (BitPlanes.generate "H" "F" "moveBit") a v ∧
      Preserves a v ["B","H"] ∧
      Has (v "H") 0 (2^R) (fun i => BitStage.bit (i.testBit d)) := by
  obtain ⟨v,r,z⟩ := BitPlanes.run (κ := κ) (s := a) (p := p) (dst := "H")
    (len := "F") (bit := "moveBit") (d := d) h.width hu h.length hq
    ((room h).fits (by decide)) (by decide) (by decide)
    (by intro j _; exact h.shift)
  refine ⟨v,r,z.frame,fun i hi => (z.data i hi).trans ?_⟩
  cases hbit : i.testBit d <;> simp [BitPlanes.plane, BitPlanes.mask, BitStage.bit, hbit]

def enable : Option ℕ → Node
  | none => Sweep.scanTo "Dg" .unit
  | some c => BitPlanes.generate "Dg" "F" (.const c)

def flag : Option ℕ → ℕ → Bool
  | none => fun _ => true
  | some c => fun i => i.testBit c

theorem enable_run (b : Option ℕ) (h : BitStage.Ready D p e R d) (hq : 2^R < D.q)
    (hu : a "U" 0 = 1) :
    ∃ v, Runs D κ p e (enable b) a v ∧ Preserves a v ["B","Dg"] ∧
      Has (v "Dg") 0 (2^R) (fun i => BitStage.bit (flag b i)) := by
  cases b with
  | none =>
    refine ⟨_, Sweep.scan_run (s := a) (z := "Dg") .unit (room h) (by decide) (by decide)
      (by simp [Sweep.LaneOp.sources]), (Sweep.writes_frame _ _).more (by simp), ?_⟩
    intro i hi
    rw [zero_add, Sweep.writes_before _ hi]
    exact hu
  | some c =>
    obtain ⟨v,r,z⟩ := BitPlanes.run (κ := κ) (s := a) (p := p) (dst := "Dg")
      (len := "F") (bit := .const c) (d := c) h.width hu h.length hq
      ((room h).fits (by decide)) (by decide) (by decide) (fun _ _ => rfl)
    refine ⟨v,r,z.frame,fun i hi => (z.data i hi).trans ?_⟩
    cases hbit : i.testBit c <;>
      simp [flag, BitPlanes.plane, BitPlanes.mask, BitStage.bit, hbit]

theorem switch (D : Dims) (hd : d < R) (mode : BitStage.Mode) (b : Option ℕ) :
    Physical (D := D) R (fun x => tab (2^R) 0 (BitStage.stage mode d (flag b) x)) := by
  refine ⟨d,hd,.seq [BitPlanes.generate "H" "F" "moveBit", enable b, BitStage.node mode], ?_⟩
  intro κ p e a x h hq hu hx
  obtain ⟨v,rv,fv,hv⟩ := direction (κ := κ) h hq hu
  obtain ⟨w,rw',fw,hw⟩ := enable_run (κ := κ) b h hq ((congrFun (fv "U" (by decide)) 0).trans hu)
  have fx : w "X" = a "X" := (fw "X" (by decide)).trans (fv "X" (by decide))
  obtain ⟨y,ry,hy⟩ := BitStage.runs (κ := κ) (s := w) mode h (fx.symm ▸ hx)
    (by rw [fw "H" (by decide)]; exact hv) (gate := flag b) hw
  refine ⟨y,.cons rv (.cons rw' (.cons ry .nil)), ((fv.chain fw).chain hy.frame).more ?_,
    ?_, fun i hi => (hy.tail i hi).trans (congrFun fx i)⟩
  · simp [scratch, BitStage.changes]
  · intro i hi
    simp only [tab_at _ _ hi]
    exact hy.out i hi

theorem padding (D : Dims) (hd : d < R) (b : Bool) :
    Physical (D := D) R (keep R d b) := by
  refine ⟨d,hd,.seq [BitPlanes.generate "H" "F" "moveBit", Sweep.scanTo "Dg" (.sub "X" "X"),
    Sweep.scanTo "X" (pick b)], ?_⟩
  intro κ p e a x h hq hu hx
  obtain ⟨v,rv,fv,hv⟩ := direction (κ := κ) h hq hu
  let w := Sweep.writes v "Dg" (2^R) (fun i => v "X" i - v "X" i)
  have rw' : Runs D κ p e (Sweep.scanTo "Dg" (.sub "X" "X")) v w :=
    Sweep.scan_run _ (room h) (by decide) (by decide)
      (by decide)
  have ry := Sweep.scan_run (κ := κ) (s := w) (z := "X") (pick b) (room h)
    (by decide) (by decide) (by cases b <;> decide)
  have fw : Preserves v w ["Dg"] := Sweep.writes_frame _ _
  have fx : w "X" = a "X" := (fw "X" (by decide)).trans (fv "X" (by decide))
  refine ⟨_,.cons rv (.cons rw' (.cons ry .nil)),
    ((fv.chain fw).chain (Sweep.writes_frame _ _)).more (by simp [scratch]), ?_, ?_⟩
  · intro i hi
    have hz : w "Dg" i = 0 := (Sweep.writes_before _ hi).trans (sub_self _)
    have hh := hv i hi
    have ha := hx i hi
    rw [zero_add] at hh ha
    rw [zero_add, Sweep.writes_before _ hi, keep, tab_at _ _ hi]
    have : Fact (1 < D.q) := ⟨D.one_lt_q⟩
    cases b <;> cases hb : i.testBit d <;>
      simp [pick, Sweep.LaneOp.val, fw "H" (by decide), hh, hb, BitStage.bit, hz, fx, ha]
  · intro i hi
    simp [Sweep.writes, hi.not_gt, fx]

theorem routes_physical (D : Dims) {gs : List Gate} (h : Legal R gs) :
    ∀ f ∈ routes D R gs, Physical R f := by
  intro f hf
  obtain ⟨g,hg,rfl⟩ := List.mem_map.mp hf
  obtain ⟨hd,ha⟩ := h g hg
  rcases ha with he | ⟨c,_,_,he⟩
  · have hm : g.mask = flag none := congrArg Gate.mask he
    rw [hm]
    exact switch D hd .route none
  · have hm : g.mask = flag (some c) := congrArg Gate.mask he
    rw [hm]
    exact switch D hd .route (some c)

/-- All three lists consist entirely of realizable scans with the same frame. -/
theorem physical (D : Dims) (h : Room R s) :
    (∀ f ∈ encoding D R s, Physical R f) ∧
    (∀ f ∈ injection D R s, Physical R f) ∧
    (∀ f ∈ compression D R s, Physical R f) := by
  obtain ⟨h0,h1,h2,h3⟩ := extra_bits h
  refine ⟨?_,?_,?_⟩
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact routes_physical D (grid_legal h) f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl | rfl
    · exact padding D h0 false
    · exact padding D h1 false
    · exact padding D h3 false
  · intro f hf
    rcases List.mem_append.mp hf with hf | hf
    · exact routes_physical D (odd_legal h) f hf
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
    rcases hf with rfl | rfl
    · exact padding D h1 false
    · exact padding D h2 true
  · intro f hf
    rcases List.mem_cons.mp hf with rfl | hf
    · exact switch D h1 .minus none
    · exact routes_physical D (odd_legal h).rev f hf

end Wire
end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.FlatPack

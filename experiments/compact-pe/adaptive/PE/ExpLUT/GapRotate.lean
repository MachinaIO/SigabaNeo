import PE.ExpLUT.FlatPack
import PE.ExpLUT.FlatPass
import PE.ExpLUT.FFTPlace
import PE.ExpLUT.MergeScan
import PE.ExpLUT.NegateScan

/-!
# Moving packed FFT fields with two interval reversals

The data occupy the low end of a field before placement. Reverse the field,
then reverse its upper data portion. The gap remains reversed. On the
addresses read after padding, every gap bit is zero. No claim about two
controlled flips exchanging arbitrary bits is needed.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.GapRotate
open SigabaNeo Cslib Dim CoeffFFT FlatTree FlatFFT
open FlatPack (Room Legal mu columns pitch toggle keep subtract moves moves_at pull_append)

variable {D : Dims} {R l h d k n j t u : ℕ} {s : Shape}

/-- The physical bit interval is [l,h). -/
def mirror (l h : ℕ) : List Gate :=
  (mirrors (h-l) ((h-l)/2)).map (Linear.liftGate l)

theorem mirror_length (l h : ℕ) :
    (mirror l h).length = 3*((h-l)/2) := by
  rw [mirror, List.length_map, Linear.mirrors_length]

theorem mirror_legal (hh : h ≤ R) : Legal R (mirror l h) := by
  intro g hg
  obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hg
  obtain ⟨i,hi,ha⟩ := List.mem_flatMap.mp ha
  rw [List.mem_range] at hi
  have lift (b c : ℕ) : Linear.liftGate l (controlled b c) = controlled (b+l) (c+l) := by
    simp only [Linear.liftGate, controlled, Linear.row_bits]
  simp only [exchange, List.mem_cons, List.not_mem_nil, or_false] at ha
  rcases ha with rfl | rfl | rfl <;> rw [lift] <;>
    refine ⟨?_, Or.inr ⟨_, ?_, ?_, rfl⟩⟩ <;> first | omega | (simp only [controlled]; omega)

theorem mirror_pull (l h j : ℕ) :
    FlatFFT.pull (mirror l h) j =
      FlatFFT.pull (mirrors (h-l) ((h-l)/2)) (j/2^l) * 2^l + j%2^l := by
  have lift (gs : List Gate) :
      FlatFFT.pull (gs.map (Linear.liftGate l)) j = FlatFFT.pull gs (j/2^l)*2^l + j%2^l := by
    induction gs with
    | nil => exact (Nat.div_add_mod' j _).symm
    | cons g gs ih =>
      change (Linear.liftGate l g).read (FlatFFT.pull (gs.map (Linear.liftGate l)) j) = _
      rw [ih, Linear.lift_read _ _ (Nat.mod_lt j (Nat.two_pow_pos l))]
      rfl
  exact lift _

private theorem outside {gs : List Gate} (hg : FlatFFT.Fits n gs) {i : ℕ}
    (hi : n ≤ i) (j : ℕ) : (FlatFFT.pull gs j).testBit i = j.testBit i := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have hd := hg g (by simp)
    change (g.read (FlatFFT.pull gs j)).testBit i = _
    rw [Gate.bit_read, ite_eq_right (by omega)]
    exact ih fun a ha => hg a (by simp [ha])

/-- Bit specification including arbitrary upper address bits and empty fields. -/
theorem mirror_bit (l h j i : ℕ) :
    (FlatFFT.pull (mirror l h) j).testBit i =
      j.testBit (if l ≤ i ∧ i < h then l+h-1-i else i) := by
  rw [mirror_pull]
  have hm := Nat.mod_lt j (Nat.two_pow_pos l)
  by_cases hl : i < l
  · rw [bit_low hm hl, Nat.testBit_mod_two_pow]
    simp [hl, hl.not_ge]
  rw [bit_high hm (by omega)]
  by_cases hh : i < h
  · rw [mirrors_bit (by omega) (by omega), Linear.row_bits]
    congr 1
    split_ifs <;> omega
  rw [outside (mirrors_fits (by omega)) (by omega), Linear.row_bits,
    Nat.sub_add_cancel (by omega), ite_eq_right (by omega)]

/-- Row/column form of the same permutation. The parent is unrestricted. -/
theorem mirror_cell (j : ℕ) (hk : k < 2^n) (ht : t < 2^l) :
    FlatFFT.pull (mirror l (l+n)) ((j*2^n+k)*2^l+t) =
      (j*2^n+rev n k)*2^l+t := by
  have localRead : FlatFFT.pull (mirrors n (n/2)) (j*2^n+k) = j*2^n+rev n k := by
    apply Nat.eq_of_testBit_eq
    intro i
    by_cases hi : i < n
    · rw [mirrors_bit (by omega) hi, bit_low hk (by split <;> omega),
        bit_low (rev_lt _ _) hi, rev_bit hi]
      congr 1
      split <;> omega
    · rw [outside (mirrors_fits (by omega)) (by omega), bit_high hk (by omega),
        bit_high (rev_lt _ _) (by omega)]
  rw [mirror_pull, Nat.add_sub_cancel_left, mul_comm (j*2^n+k),
    Nat.mul_add_div (Nat.two_pow_pos l), Nat.div_eq_of_lt ht, add_zero,
    Nat.mul_add_mod, Nat.mod_eq_of_lt ht, localRead]

/-- Execution order. Both intervals end at the same public upper bound. -/
def shift (d k h : ℕ) := mirror d h ++ mirror (d+k) h

theorem shift_legal (hh : h ≤ R) : Legal R (shift d k h) :=
  (mirror_legal hh).join (mirror_legal hh)

theorem shift_length (d k h : ℕ) :
    (shift d k h).length = 3*((h-d)/2) + 3*((h-(d+k))/2) := by
  rw [shift, List.length_append, mirror_length, mirror_length]

theorem shift_bit (hd : d+k ≤ h) (j i : ℕ) :
    (FlatFFT.pull (shift d k h) j).testBit i = j.testBit
      (if i < d ∨ h ≤ i then i else if i < h-k then i+k else d+h-1-i) := by
  rw [shift, pull_append, mirror_bit, mirror_bit]
  congr 1
  split_ifs <;> omega

theorem shift_at (ht : t < 2^d) (hu : u < 2^n) (a : ℕ) :
    FlatFFT.pull (shift d k (d+k+n)) ((a*2^n+u)*2^(d+k)+t) =
      a*2^(d+k+n)+(u*2^d+t) := by
  have ht' := ht.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.le_add_right d k))
  have hu' : u*2^d+t < 2^(d+k+n) := by
    apply lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 2)
      (show n+d ≤ d+k+n by omega))
    rw [pow_add]
    exact addr_lt hu ht
  apply Nat.eq_of_testBit_eq
  intro i
  rw [shift_bit (by omega)]
  by_cases ha : d+k+n ≤ i
  · rw [ite_eq_left (Or.inr ha), bit_high ht' (by omega), bit_high hu (by omega),
      bit_high hu' ha, show i-(d+k)-n = i-(d+k+n) by omega]
  rw [bit_low hu' (by omega)]
  by_cases hl : i < d
  · rw [ite_eq_left (Or.inl hl), bit_low ht' (by omega), bit_low ht hl]
  rw [ite_eq_right (by omega), bit_high ht (by omega)]
  split
  · rw [bit_high ht' (by omega), bit_low hu (by omega), show i+k-(d+k) = i-d by omega]
  · rw [bit_low ht' (by omega),
      Nat.testBit_lt_two_pow (ht.trans_le (Nat.pow_le_pow_right (by decide) (by omega))),
      Nat.testBit_lt_two_pow (hu.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))]

theorem mirror_twice (l h j : ℕ) :
    FlatFFT.pull (mirror l h) (FlatFFT.pull (mirror l h) j) = j := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [mirror_bit, mirror_bit]
  congr 1
  split_ifs <;> omega

/-- Run each mirror in its usual order even on the return trip. -/
def unshift (d k h : ℕ) := mirror (d+k) h ++ mirror d h

theorem unshift_shift (d k h j : ℕ) :
    FlatFFT.pull (unshift d k h) (FlatFFT.pull (shift d k h) j) = j := by
  rw [unshift, shift, pull_append, pull_append, mirror_twice, mirror_twice]

/-! ## Physical placements

Every endpoint uses addition only. The high field opens three padding
bits. The row field uses the first two of those bits to open the column
padding, leaving the third bit for the row padding.
-/

def toGrid (R : ℕ) (s : Shape) :=
  shift s.e 3 R ++ shift (mu s) 2 (s.e+2)

def toOdd (R : ℕ) (s : Shape) :=
  shift (mu s+1) 2 R ++ [toggle (mu s+2)]

def fromOdd (R : ℕ) (s : Shape) :=
  [toggle (mu s+2)] ++ unshift (mu s+1) 2 R

theorem endpoints (h : Room R s) :
    s.e+3 ≤ R ∧ mu s+2 ≤ s.e+2 ∧ s.e+2 ≤ R ∧ mu s+1+2 ≤ R := by
  have := h.size
  have := FlatPack.split s
  omega

theorem grid_legal (h : Room R s) : Legal R (toGrid R s) :=
  (shift_legal le_rfl).join (shift_legal (endpoints h).2.2.1)

private theorem flip_legal (h : Room R s) : Legal R [toggle (mu s+2)] := by
  intro g hg
  obtain rfl := List.mem_singleton.mp hg
  exact ⟨(FlatPack.extra_bits h).2.2.1, Or.inl rfl⟩

theorem odd_legal (h : Room R s) : Legal R (toOdd R s) :=
  (shift_legal le_rfl).join (flip_legal h)

theorem compact_legal (h : Room R s) : Legal R (fromOdd R s) :=
  (flip_legal h).join ((mirror_legal le_rfl).join (mirror_legal le_rfl))

theorem undo_odd (R : ℕ) (s : Shape) (i : ℕ) :
    FlatFFT.pull (fromOdd R s) (FlatFFT.pull (toOdd R s) i) = i := by
  rw [fromOdd, toOdd, pull_append, pull_append, unshift_shift]
  simp [FlatFFT.pull, toggle, Gate.read]

private theorem high_at (hd : d+k ≤ R) (ht : t < 2^d) (hu : u < 2^(R-(d+k))) :
    FlatFFT.pull (shift d k R) (u*2^(d+k)+t) = u*2^d+t := by
  simpa only [Nat.add_sub_of_le hd, zero_mul, zero_add] using shift_at (k := k) ht hu 0

theorem grid_at (h : Room R s) (hj : j < s.count) (hk : k < s.p.B) (ht : t < s.p.m) :
    FlatFFT.pull (toGrid R s) (Grid.atCell s.p j k t) = j*s.n+(k*s.p.m+t) := by
  have hm := FlatPack.split s
  have hl : k*2^mu s+t < 2^s.e := by
    rw [← columns, plan_size]
    exact addr_lt hk ht
  rw [columns] at ht
  have hc := shift_at (k := 2) ht (show k < 2^s.p.l from hk) (j*2)
  rw [show mu s+2+s.p.l = s.e+2 by omega] at hc
  rw [toGrid, pull_append, Grid.atCell, Plan.T, ← mul_assoc, Plan.B, pitch, hc,
    show j*2*2^(s.e+2) = j*2^(s.e+3) by rw [mul_assoc, pow_succ' 2 (s.e+2)],
    high_at h.size hl (hj.trans_le h.count), columns]
  rfl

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
  rw [FlatPack.half] at ht
  rw [toOdd, pull_append, he, FlatPack.half]
  have ha := high_at (endpoints h).2.2.2 ht (FlatPack.child_bound h hj hk)
  rw [show mu s+1+2 = mu s+2+1 by omega, pow_succ' 2 (mu s+2), ← mul_assoc] at ha
  simpa only [FlatFFT.pull, List.foldr_cons, List.foldr_nil, toggle, Gate.read,
    ite_true, Nat.xor_xor_cancel_right] using ha

theorem compact_at (h : Room R s) (hj : j < s.count) (hk : k < s.p.B) (ht : t < s.p.M) :
    FlatFFT.pull (fromOdd R s) ((j*s.p.B+k)*s.p.M+t) =
      Grid.atCell s.p j (2*k+1) t := by
  rw [← odd_at h hj hk ht, undo_odd]

/-! ## Padding and the active grid -/

open FlatPack (top_false top_row column_bit odd_bit subtract_ok)

def encode (R : ℕ) (s : Shape) (x : Mem D) : Mem D :=
  keep R (s.e+2) false (keep R (mu s+1) false (keep R (mu s) false
    (moves R (toGrid R s) x)))

def inject (R : ℕ) (s : Shape) (x : Mem D) : Mem D :=
  keep R (mu s+2) true (keep R (mu s+1) false (moves R (toOdd R s) x))

def compress (R : ℕ) (s : Shape) (x : Mem D) : Mem D :=
  moves R (fromOdd R s) (subtract R s x)

theorem encode_ok (h : Room R s) (x : Mem D) :
    Grid.Holds D s (encode R s x) (fun j => chunk s.p (row D s.n x j)) := by
  intro j hj k hk t ht
  have hi := h.inside hj hk ht
  have hp := ht
  rw [pitch] at hp
  have hm : t.testBit (mu s+1) = false ↔ t < s.p.M := by rw [FlatPack.half, top_false hp]
  simp only [Grid.get, encode, keep, tab_at _ _ hi, top_row hk ht,
    column_bit (show mu s+1 < mu s+2 by omega) ht,
    column_bit (show mu s < mu s+2 by omega) ht, hm, chunk]
  by_cases hb : k < s.p.B
  · simp only [hb, ite_true, true_and]
    by_cases hl : t < s.p.M
    · have hl' := hl
      rw [FlatPack.half] at hl'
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
  have hm : t.testBit (mu s+1) = false ↔ t < s.p.M := by rw [FlatPack.half, top_false hp]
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

theorem compress_at (h : Room R s) (x : Mem D) (hj : j < s.count)
    (hk : k < s.p.B) (ht : t < s.p.M) :
    compress R s x ((j*s.p.B+k)*s.p.M+t) =
      diff s.p (Grid.get D s.p x j (2*k+1)) t := by
  have ho : 2*k+1 < s.p.T := by unfold Plan.T; omega
  have hp : t < s.p.P := by unfold Plan.P; omega
  have hi := pull_lt (odd_legal h).fits (h.inside hj ho hp)
  rw [odd_at h hj hk ht] at hi
  rw [compress, moves_at (compact_legal h) _ hi, compact_at h hj hk ht,
    subtract_ok h x hj ho ht]

/-! ## Compatibility with the original layouts

The schedules depend only on the exponent. Fill the arena with as many
parents as fit to prove equality after masking even beyond the active grid.
Only the packed prefix is observable after compression.
-/

private theorem factor {i a b : ℕ} (hi : i < a*b) :
    ∃ j < a, ∃ t < b, i = j*b+t := by
  have hb := Nat.pos_of_mul_pos_left (Nat.zero_le i |>.trans_lt hi)
  exact ⟨i/b, (Nat.div_lt_iff_lt_mul hb).mpr hi, i%b, Nat.mod_lt _ hb,
    (Nat.div_add_mod' _ _).symm⟩

private def full (R : ℕ) (s : Shape) : Shape := {s with count := 2^(R-(s.e+3))}

private theorem full_room (he : s.e+3 ≤ R) : Room R (full R s) := ⟨he, le_rfl⟩

private theorem full_size (he : s.e+3 ≤ R) :
    (full R s).count*s.p.T*s.p.P = 2^R := by
  rw [mul_assoc, FlatPass.grid_size]
  change 2^(R-(s.e+3))*2^(s.e+3) = _
  rw [← pow_add, Nat.sub_add_cancel he]

private theorem agree (he : s.e+3 ≤ R) {x y : Mem D} {f : ℕ → ℕ → Mem D}
    (hx : Grid.Holds D (full R s) x f) (hy : Grid.Holds D (full R s) y f)
    {i : ℕ} (hi : i < 2^R) : x i = y i := by
  rw [← full_size he] at hi
  obtain ⟨v,hv,t,ht,rfl⟩ := factor hi
  obtain ⟨j,hj,k,hk,rfl⟩ := factor hv
  exact (hx j hj k hk t ht).trans (hy j hj k hk t ht).symm

theorem encode_same (h : Room R s) (x : Mem D) :
    encode R s x = FlatPack.encode R s x := by
  funext i
  by_cases hi : i < 2^R
  · exact agree h.size (encode_ok (full_room h.size) x)
      (FlatPack.encode_ok (full_room h.size) x) hi
  · simp [encode, FlatPack.encode, keep, tab, hi]

theorem inject_same (h : Room R s) (x : Mem D) :
    inject R s x = FlatPack.inject R s x := by
  funext i
  by_cases hi : i < 2^R
  · exact agree h.size (inject_ok (full_room h.size) x)
      (FlatPack.inject_ok (full_room h.size) x) hi
  · simp [inject, FlatPack.inject, keep, tab, hi]

theorem compress_same (h : Room R s) (x : Mem D) :
    Has (compress R s x) 0 s.child.cells (FlatPack.compress R s x) := by
  intro i hi
  change i < s.count*s.p.B*s.child.n at hi
  rw [Shape.child_n] at hi
  obtain ⟨v,hv,t,ht,rfl⟩ := factor hi
  obtain ⟨j,hj,k,hk,rfl⟩ := factor hv
  rw [zero_add, compress_at h x hj hk ht, FlatPack.compress_at h x hj hk ht]

theorem compress_eq (h : Room R s) {L : ℕ} (hL : s.child.cells ≤ L)
    {x y : Mem D} (hx : Grid.Holds D s x (Grid.get D s.p y)) :
    Has (compress R s x) 0 s.child.cells (Grid.compress D L s y) := by
  intro i hi
  rw [compress_same h x i hi]
  simpa only [zero_add] using FlatPack.compress_eq h hL hx i hi

theorem forward (h : Room R s) {L : ℕ} (hL : s.child.cells ≤ L)
    {op : Mem D → Mem D} (hop : Grid.Implements D s false op) {x y : Mem D}
    (hx : Has x 0 s.cells y) :
    Has (compress R s (op (encode R s x))) 0 s.child.cells (down D L s y) := by
  rw [encode_same h]
  intro i hi
  rw [compress_same h _ i hi]
  simpa only [zero_add] using FlatPack.forward h hL hop hx i hi

theorem backward (h : Room R s) {L : ℕ} (hL : s.cells ≤ L)
    {op : Mem D → Mem D} (hop : Grid.Implements D s true op) {x y : Mem D}
    (hx : Has x 0 s.child.cells y) :
    Grid.decode D L s (op (inject R s x)) = up D L s y := by
  rw [inject_same h]
  exact FlatPack.backward h hL hop hx

/-! ## Physical data scans

The counts charge one materialized bank per gate, subtraction or keep.
They exclude the internal control and snapshot work of a physical scan.
-/

open FlatPack (routes extra_bits)
open FlatPack.Wire (Physical padding switch routes_physical)

def encoding (D : Dims) (R : ℕ) (s : Shape) :=
  routes D R (toGrid R s) ++
    [keep R (mu s) false, keep R (mu s+1) false, keep R (s.e+2) false]

def injection (D : Dims) (R : ℕ) (s : Shape) :=
  routes D R (toOdd R s) ++ [keep R (mu s+1) false, keep R (mu s+2) true]

def compression (D : Dims) (R : ℕ) (s : Shape) :=
  subtract R s :: routes D R (fromOdd R s)

theorem scans_eq (R : ℕ) (s : Shape) (x : Mem D) :
    (encoding D R s).foldl (fun a f => f a) x = encode R s x ∧
    (injection D R s).foldl (fun a f => f a) x = inject R s x ∧
    (compression D R s).foldl (fun a f => f a) x = compress R s x := by
  simp [encoding, injection, compression, routes, encode, inject, compress, moves,
    List.foldl_map]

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
    · exact routes_physical D (compact_legal h) f hf

theorem lengths (D : Dims) (R : ℕ) (s : Shape) :
    (encoding D R s).length =
      3*((R-s.e)/2 + (R-(s.e+3))/2 + (s.e+2-mu s)/2 + (s.e+2-(mu s+2))/2) + 3 ∧
    (injection D R s).length = 3*((R-(mu s+1))/2 + (R-(mu s+3))/2) + 3 ∧
    (compression D R s).length = 3*((R-(mu s+1))/2 + (R-(mu s+3))/2) + 2 := by
  simp only [encoding, injection, compression, routes, toGrid, toOdd, fromOdd,
    shift_length, unshift, mirror_length, List.length_append, List.length_map,
    List.length_cons, List.length_nil]
  omega

def tierScans (D : Dims) (R : ℕ) (s : Shape) :=
  2*((encoding D R s).length + (compression D R s).length) + (injection D R s).length

theorem tier_bound (D : Dims) (h : Room R s) :
    tierScans D R s ≤ 15*(R-mu s) := by
  obtain ⟨a,b,c⟩ := lengths D R s
  have := FlatPack.split s
  have := h.size
  rw [tierScans, a, b, c]
  omega

open Finset in
theorem total_writes (D : Dims) {r : ℕ} (hr : r+depth r+3 ≤ R) (b : ℕ) :
    (∑ i ∈ range (depth r), tierScans D R (tier r b i) * 2^R) ≤
      depth r * (15*R*2^R) := by
  apply le_trans (b := ∑ _i ∈ range (depth r), 15*R*2^R)
  · refine sum_le_sum fun i hi => Nat.mul_le_mul_right _ ?_
    exact (tier_bound D (FlatPack.room_tier hr (mem_range.mp hi).le)).trans
      (Nat.mul_le_mul_left _ (Nat.sub_le _ _))
  · simp

/-! ## Placement directly into the first butterfly

The ordinary path uses two reversals to place the row field and another
to reverse the FFT rows. A single reversal of the row field together with
all three padding bits gives exactly the same masked bank.
-/

def toButterfly (R : ℕ) (s : Shape) :=
  shift s.e 3 R ++ mirror (mu s) (s.e+3)

def prepare (R : ℕ) (s : Shape) (x : Mem D) :=
  keep R (mu s+2) false (keep R (mu s+1) false (keep R (mu s) false
    (moves R (toButterfly R s) x)))

theorem butterfly_legal (h : Room R s) : Legal R (toButterfly R s) :=
  (shift_legal le_rfl).join (mirror_legal h.size)

def preparation (D : Dims) (R : ℕ) (s : Shape) :=
  routes D R (toButterfly R s) ++
    [keep R (mu s) false, keep R (mu s+1) false, keep R (mu s+2) false]

theorem preparation_eq (R : ℕ) (s : Shape) (x : Mem D) :
    (preparation D R s).foldl (fun a f => f a) x = prepare R s x := by
  simp [preparation, routes, prepare, moves, List.foldl_map]

theorem preparation_physical (D : Dims) (h : Room R s) :
    ∀ f ∈ preparation D R s, Physical R f := by
  obtain ⟨h0,h1,h2,_⟩ := extra_bits h
  intro f hf
  rcases List.mem_append.mp hf with hf | hf
  · exact routes_physical D (butterfly_legal h) f hf
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact padding D h0 false
  · exact padding D h1 false
  · exact padding D h2 false

/-- Exact saving compared with encoding followed by a separate FFT mirror. -/
theorem preparation_length (D : Dims) (R : ℕ) (s : Shape) :
    (preparation D R s).length + 6*(s.p.l/2) =
      (encoding D R s).length + (mirrors (FlatPass.rows s) (FlatPass.rows s/2)).length := by
  have := FlatPack.split s
  simp only [preparation, encoding, routes, toGrid, toButterfly, shift_length, mirror_length,
    List.length_append, List.length_map, List.length_cons, List.length_nil, FlatPass.rows,
    Linear.mirrors_length]
  omega

private theorem fused_address {m e i : ℕ} (he : m ≤ e)
    (h0 : i.testBit m = false) (h1 : i.testBit (m+1) = false)
    (h2 : i.testBit (m+2) = false) :
    FlatFFT.pull (shift m 2 (e+2)) (FlatFFT.pull (mirror (m+2) (e+3)) i) =
      FlatFFT.pull (mirror m (e+3)) i := by
  apply Nat.eq_of_testBit_eq
  intro b
  rw [shift_bit (by omega), mirror_bit, mirror_bit]
  have hz (a : ℕ) (ha : m ≤ a ∧ a ≤ m+2) : i.testBit a = false := by
    rcases (show a = m ∨ a = m+1 ∨ a = m+2 by omega) with rfl | rfl | rfl <;> assumption
  split_ifs <;> first | rfl | (congr 1; omega) | exact (hz _ (by omega)).trans (hz _ (by omega)).symm

private theorem moves_outside {i : ℕ} (hi : ¬ i < 2^R) (gs : List Gate) (x : Mem D)
    (hx : x i = 0) : moves R gs x i = 0 := by
  induction gs generalizing x with
  | nil => exact hx
  | cons g gs ih =>
    apply ih
    simp [tab, hi]

theorem prepare_eq (h : Room R s) (x : Mem D) :
    prepare R s x = moves R (mirror (mu s+2) (s.e+3)) (encode R s x) := by
  funext i
  by_cases hi : i < 2^R
  · have hm := FlatPack.split s
    have hg := mirror_legal (l := mu s+2) h.size
    have hp := pull_lt hg.fits hi
    rw [moves_at hg _ hi]
    simp only [prepare, encode, keep, tab_at _ _ hi, tab_at _ _ hp,
      mirror_bit, show ¬ (mu s+2 ≤ mu s ∧ mu s < s.e+3) by omega,
      show ¬ (mu s+2 ≤ mu s+1 ∧ mu s+1 < s.e+3) by omega,
      show mu s+2 ≤ s.e+2 ∧ s.e+2 < s.e+3 by omega, true_and, ite_true, ite_false,
      show mu s+2+(s.e+3)-1-(s.e+2) = mu s+2 by omega]
    split <;> [skip; rfl]
    split <;> [skip; rfl]
    split <;> [skip; rfl]
    rename_i h2 h1 h0
    rw [moves_at (butterfly_legal h) _ hi, moves_at (grid_legal h) _ hp,
      toGrid, toButterfly, pull_append, pull_append, fused_address (by omega) h0 h1 h2]
  · rw [moves_outside hi _ _ (by simp [encode, keep, tab, hi])]
    simp [prepare, keep, tab, hi]

/-- Bridge from the row-relative gate API to physical address intervals. -/
theorem pass_moves (R l : ℕ) (gs : List Gate) (c : RotatePlanes.Plane) (x y : Mem D) :
    FlatPass.exec (FlatPass.moves (2^R) l gs) ((c,x),y) =
      ((c,moves R (gs.map (Linear.liftGate l)) x),y) := by
  induction gs generalizing x with
  | nil => rfl
  | cons g gs ih => exact ih (FlatPass.rowMove (2^R) l g x)

theorem pass_mirror (R l n : ℕ) (c : RotatePlanes.Plane) (x y : Mem D) :
    FlatPass.exec (FlatPass.moves (2^R) l (mirrors n (n/2))) ((c,x),y) =
      ((c,moves R (mirror l (l+n)) x),y) := by
  rw [pass_moves, mirror, Nat.add_sub_cancel_left]

def butterflies (R : ℕ) (s : Shape) (c : RotatePlanes.Plane) (y x : Mem D) : Mem D :=
  let n := FlatPass.rows s
  let w := FlatPass.cols s
  (FlatPass.exec (((List.range n).flatMap (FlatPass.merge (2^R) w)) ++
    FlatPass.negations (2^R) w (n-1)) ((c,x),y)).1.2

theorem butterflies_eq (h : Room R s) (c : RotatePlanes.Plane) (y x : Mem D) :
    butterflies R s c y (prepare R s x) =
      FlatPass.applyPass D R c y s false (encode R s x) := by
  have hw : FlatPass.cols s = mu s+2 := rfl
  have he : mu s+2+FlatPass.rows s = s.e+3 := by
    have := FlatPass.bits s
    omega
  simp only [FlatPass.applyPass, FlatPass.schedule, FlatPass.rounds, Bool.false_eq_true,
    ite_false, List.append_assoc, FlatPass.exec_append, pass_mirror, butterflies,
    prepare_eq h, hw, he]

theorem fused_forward (h : Room R s) {L : ℕ} (hL : s.child.cells ≤ L)
    (c : RotatePlanes.Plane) (y : Mem D) {x z : Mem D} (hx : Has x 0 s.cells z) :
    Has (compress R s (butterflies R s c y (prepare R s x))) 0 s.child.cells
      (down D L s z) := by
  rw [butterflies_eq h]
  exact forward h hL (FlatPass.implements D (by rw [← mul_assoc]; exact h.capacity) c y false) hx

/-! ## Forward circuit composition

This adapter accepts three interval circuits. The return to packed memory
can reuse the existing ascending inverse loop. No descending clock occurs
in this composition. The purely functional compression above gives an
alternative for drivers using only mirrors.
-/

namespace Driver
open SigabaNeo.Circuit Stripes
open Sweep (Bounds Choice Kept degree)
open Sweep.Router (Range pad pad_run lowBits wire_kept)

variable {κ r v z a : ℕ} {p : Plan} {e : Env} {b : Bank D} {x : Mem D}

def frontChanges (scratch : List String) := scratch ++ FlatPack.Wire.scratch

def Reflects (D : Dims) (κ : ℕ) (p : Plan) (e : Env) (R l h : ℕ)
    (scratch : List String) (code : Node) : Prop :=
  ∀ {b : Bank D} {x : Mem D}, b "U" 0 = 1 → Has (b "X") 0 (2^R) x →
    ∃ t, Runs D κ p e code b t ∧ Preserves b t scratch ∧
      Has (t "X") 0 (2^R) (moves R (mirror l h) x)

/-- Adapter for a circuit proved in the style of MirrorScan.runs_rows. -/
theorem reflects_of_cells {scratch : List String} {code : Node} (hh : l+n ≤ R)
    (run : ∀ {b : Bank D} {x : Mem D}, b "U" 0 = 1 → Has (b "X") 0 (2^R) x →
      ∃ t, Runs D κ p e code b t ∧ Preserves b t scratch ∧
        ∀ j k i, k < 2^n → i < 2^l → (j*2^n+k)*2^l+i < 2^R →
          t "X" ((j*2^n+k)*2^l+i) = x ((j*2^n+rev n k)*2^l+i)) :
    Reflects D κ p e R l (l+n) scratch code := by
  intro b x hu hx
  obtain ⟨t,rt,ft,out⟩ := run hu hx
  refine ⟨t,rt,ft,?_⟩
  intro i hi
  rw [zero_add, moves_at (mirror_legal hh) _ hi]
  have decomp : (i/2^l/2^n*2^n+i/2^l%2^n)*2^l+i%2^l = i := by
    rw [Nat.div_add_mod', Nat.div_add_mod']
  have hk := Nat.mod_lt (i/2^l) (Nat.two_pow_pos n)
  have ht := Nat.mod_lt i (Nat.two_pow_pos l)
  have eq := out (i/2^l/2^n) _ _ hk ht (by rwa [decomp])
  rw [← decomp, mirror_cell _ hk ht]
  exact eq

structure Ready (D : Dims) (κ : ℕ) (p : Plan) (e : Env) (R : ℕ) (s : Shape)
    (scratch : List String) (q : Intervals) : Prop where
  frame : ∀ j ∈ scratch, j ∈ localNames ∧ j ∉ ["U","spread","input","part"]
  batches : Reflects D κ p e R s.e R scratch q.batches
  restore : Reflects D κ p e R (s.e+3) R scratch q.restore
  rows : Reflects D κ p e R (mu s) (s.e+3) scratch q.rows

variable {scratch : List String} {q : Intervals}

theorem front_run (g : Range D κ p e R s) (ok : Ready D κ p e R s scratch q)
    (hu : b "U" 0 = 1) (hx : Has (b "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (frontNode q) b t ∧ Preserves b t (frontChanges scratch) ∧
      Kept b t ∧ Has (t "X") 0 (2^R) (prepare R s x) := by
  have keepFrame {u w : Bank D} (f : Preserves u w scratch) : Kept u w :=
    wire_kept f (fun h => (ok.frame _ h).2 (by decide)) (fun h => (ok.frame _ h).2 (by decide))
      (fun h => (ok.frame _ h).2 (by decide)) (fun h => (ok.frame _ h).2 (by decide))
  obtain ⟨u,ru,fu,xu⟩ := ok.batches hu hx
  have uu := (keepFrame fu).unit.trans hu
  obtain ⟨w,rw',fw,xw⟩ := ok.restore uu xu
  have uw := (keepFrame fw).unit.trans uu
  obtain ⟨a,ra,fa,xa⟩ := ok.rows uw xw
  have ua := (keepFrame fa).unit.trans uw
  obtain ⟨c,rc,fc,xc⟩ := pad_run false g.toContext ua g.low xa
  have uc := (wire_kept fc).unit.trans ua
  obtain ⟨d,rd,fd,xd⟩ := pad_run false g.toContext uc (g.low.inc 1) xc
  obtain ⟨t,rt,ft,xt⟩ := pad_run false g.toContext ((wire_kept fd).unit.trans uc)
    (g.low.inc 2) xd
  have f := (fu.again fw).again fa
  have z := (fc.again fd).again ft
  refine ⟨t,.cons ru (.cons rw' (.cons ra (.cons rc (.cons rd (.cons rt .nil))))),
    f.chain z,(keepFrame f).trans (wire_kept z),?_⟩
  rw [prepare,toButterfly,shift,Sweep.Router.moves_append,Sweep.Router.moves_append]
  exact xt

def mergeNode : Node := .seq [MergeScan.node,NegateScan.node]
def mergeChanges := MergeScan.changes ++ NegateScan.changes

theorem merge_run (h : Bounds D p e r R v) (hc : Choice e v z a)
    (alloc : 2^R ≤ span p) (he : s.e = degree z a)
    (hu : b "U" 0 = 1) (hx : Has (b "X") 0 (2^R) x)
    (c : RotatePlanes.Plane) (y : Mem D) :
    ∃ t, Runs D κ p e mergeNode b t ∧ Preserves b t mergeChanges ∧
      Has (t "X") 0 (2^R) (butterflies R s c y x) := by
  obtain ⟨hl,hm⟩ := Sweep.Router.coordinates hc he
  have hw : FlatPass.cols s = z+2+a+2 := congrArg (· + 2) hm
  have hn : FlatPass.rows s = z+2+1 := congrArg (· + 1) hl
  let mid := FlatPass.exec ((List.range (z+2+1)).flatMap (FlatPass.merge (2^R) (z+2+a+2)))
    ((c,x),y)
  obtain ⟨u,ru,fu,xu⟩ := MergeScan.runs (κ := κ) h hc alloc hu hx c y
  obtain ⟨t,rt,ft,xt⟩ := NegateScan.runs (κ := κ) h hc alloc
    ((wire_kept fu).unit.trans hu) xu mid.1.1 mid.2
  refine ⟨t,.cons ru (.cons rt .nil),fu.chain ft,?_⟩
  rw [butterflies,hw,hn,FlatPass.exec_append,Nat.add_sub_cancel]
  exact xt

def node (q : Intervals) : Node := .seq [frontNode q,mergeNode,Sweep.Router.toChild]

theorem level (hr : R = 2*v+6) (alloc : 2^R ≤ span p)
    (ok : ∀ {e : Env} {z a : ℕ} (s : Shape),
      Bounds D p e r R v → Choice e v z a → s.e = degree z a → Ready D κ p e R s scratch q) :
    Sweep.LevelSpec D κ p r R v false (node q) := by
  intro e b z a s x h hc he fit hu hx
  have g := Sweep.Router.ranges (κ := κ) h hc hr alloc he
  have hl : s.cells ≤ FlatTree.width r := by rw [Shape.twice] at fit; omega
  have ho : s.count*(s.p.T*s.p.P) ≤ 2^R := by
    rw [Shape.grid]
    exact (Nat.mul_le_mul_left 8 hl).trans h.active
  have room := FlatPack.Room.of_grid g.size ho
  have allX : Has (b "X") 0 (2^R) (b "X") := by intro i _; rw [zero_add]
  obtain ⟨u,ru,_,ku,xu⟩ := front_run g (ok s h hc he) hu allX
  let c : RotatePlanes.Plane := fun _ => false
  obtain ⟨w,rw',fw,xw⟩ := merge_run (κ := κ) h hc alloc he (ku.unit.trans hu) xu c (b "Y")
  have kw := ku.trans (wire_kept fw)
  obtain ⟨t,rt,kt,xt⟩ := Sweep.Router.reduce_run g (kw.unit.trans hu) xw
  refine ⟨t,.cons ru (.cons rw' (.cons rt .nil)),kw.trans kt,?_⟩
  rw [butterflies_eq room,encode_same room] at xt
  have result := FlatPack.forward room fit (FlatPass.implements D ho c (b "Y") false)
    (x := b "X") (y := x) hx
  intro i hi
  change i < s.child.cells at hi
  have bound := fit.trans (show FlatTree.width r ≤ 2^R by have := h.active; omega)
  rw [xt i (hi.trans_le bound)]
  simpa only [zero_add, Sweep.changeLevel, Bool.false_eq_true, ite_false] using result i hi

end Driver
end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.GapRotate

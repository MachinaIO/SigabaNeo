import PE.ExpLUT.FFTPulse
import PE.ExpLUT.StreamRoute
import PE.ExpLUT.GapRotate
import PE.ExpLUT.FlatFold

/-!
# Tier layouts by stable selection

Inserting a fixed field enumerates exactly the matching addresses in increasing
order. The index before insertion is therefore the rank for either direction
of a stable route. The fold uses the composition of two such enumerations.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.StreamGap
open SigabaNeo Cslib Dim CoeffFFT FlatTree
open StreamRoute (Matching rank route route_rank route_off)
open FlatPack (Room mu moves moves_at)
open GapRotate (mirror shift)
open FlatFFT (pull_lt bit_high)

variable {A : Type*} {D : Dims} {g : Shape} {d k a i j n R : ℕ}
  {f : ℕ → Bool} {p : ℕ → ℕ}

/-- A bank-independent enumeration of the selected addresses. -/
structure Enumerates (f : ℕ → Bool) (p : ℕ → ℕ) : Prop where
  mono : StrictMono p
  hit : ∀ i, f (p i) = true
  cover : ∀ j, f j = true → ∃ i, p i = j

theorem Enumerates.le (h : Enumerates f p) (i : ℕ) : i ≤ p i := by
  induction i with
  | zero => exact Nat.zero_le _
  | succ i ih => exact Nat.succ_le_of_lt (ih.trans_lt (h.mono (Nat.lt_succ_self i)))

theorem Enumerates.index (h : Enumerates f p) (i : ℕ) : rank f (p i) = i := by
  let prefixMask := fun j : ℕ => decide (j ≤ i)
  have m : Matching (p i + 1) f prefixMask p := by
    constructor
    · intro j _ hj
      exact ⟨Nat.lt_succ_of_le (h.mono.monotone (of_decide_eq_true hj)), h.hit j⟩
    · intro j hj hf
      obtain ⟨u,rfl⟩ := h.cover j hf
      have hu : u ≤ i := h.mono.le_iff_le.mp (Nat.le_of_lt_succ hj)
      exact ⟨u,(h.le u).trans_lt hj,decide_eq_true hu,rfl⟩
    · exact fun _ _ _ _ _ _ hij => h.mono hij
  rw [← m.rank_eq (i := i) (Nat.lt_succ_of_le (h.le i)) (decide_eq_true le_rfl), rank,
    List.filter_eq_self.mpr (fun j hj => decide_eq_true (List.mem_range.mp hj).le),
    List.length_range]

theorem rank_true (i : ℕ) : rank (fun _ => true) i = i := by simp [rank]

theorem Enumerates.expand (h : Enumerates f p) (z : A) (x : ℕ → A) (hi : p i < n) :
    route z n (fun _ => true) f x (p i) = x i :=
  route_rank z x (h.hit i) ((h.le i).trans_lt hi) rfl ((h.index i).trans (rank_true i).symm)

theorem Enumerates.filter (h : Enumerates f p) (z : A) (x : ℕ → A) (hi : p i < n) :
    route z n f (fun _ => true) x i = x (p i) :=
  route_rank z x rfl hi (h.hit i) ((rank_true i).trans (h.index i).symm)

/-- Insert the k-bit value a just above the low d bits. -/
def spread (d k a i : ℕ) := (i / 2^d * 2^k + a) * 2^d + i % 2^d

theorem spread_at (k a u : ℕ) (ht : j < 2^d) :
    spread d k a (u*2^d+j) = (u*2^k+a)*2^d+j := by
  rw [spread, mul_comm u (2^d), Nat.mul_add_div (Nat.two_pow_pos d),
    Nat.div_eq_of_lt ht, add_zero, Nat.mul_add_mod, Nat.mod_eq_of_lt ht]

theorem spread_mono (d k a : ℕ) : StrictMono (spread d k a) := by
  intro i j hij
  have hi := Nat.div_add_mod' i (2^d)
  have hj := Nat.div_add_mod' j (2^d)
  unfold spread
  rcases (show i / 2^d ≤ j / 2^d from Nat.div_le_div_right hij.le).eq_or_lt with he | he
  · rw [he] at hi ⊢
    omega
  · have h := Nat.mul_lt_mul_of_pos_right he (Nat.two_pow_pos k)
    exact (FlatTree.addr_lt (Nat.add_lt_add_right h a) (Nat.mod_lt i (Nat.two_pow_pos d))).trans_le
      (Nat.le_add_right _ _)

/-- Characterize a field mask on whole rows. The low bits are arbitrary. -/
theorem enumerates (ha : a < 2^k)
    (hf : ∀ q t, t < 2^d → (f (q*2^d+t) = true ↔ q % 2^k = a)) :
    Enumerates f (spread d k a) := by
  refine ⟨spread_mono d k a, ?_, ?_⟩
  · intro i
    rw [spread, hf _ _ (Nat.mod_lt _ (Nat.two_pow_pos d)), mul_comm _ (2^k),
      Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
  · intro j hj
    let q := j / 2^d
    have ht := Nat.mod_lt j (Nat.two_pow_pos d)
    have hq : q % 2^k = a := (hf q _ ht).mp (by rw [Nat.div_add_mod']; exact hj)
    refine ⟨q/2^k*2^d + j%2^d, ?_⟩
    rw [spread_at _ _ _ ht, ← hq, Nat.div_add_mod', Nat.div_add_mod']

private theorem div_row (u : ℕ) (ht : j < 2^d) : (u*2^d+j)/2^d = u := by
  rw [mul_comm u, Nat.mul_add_div (Nat.two_pow_pos d), Nat.div_eq_of_lt ht, add_zero]

theorem spread_lt (hd : d+k ≤ R) (ha : a < 2^k) :
    spread d k a i < 2^R ↔ i < 2^(R-k) := by
  have hR : 2^R = 2^(R-k-d)*2^k*2^d := by
    rw [← pow_add, ← pow_add, show R-k-d+k+d = R by omega]
  have hK : 2^(R-k) = 2^(R-k-d)*2^d := by
    rw [← pow_add, Nat.sub_add_cancel (by omega)]
  rw [hR, hK, spread, ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d),
    div_row _ (Nat.mod_lt _ (Nat.two_pow_pos d)),
    ← Nat.div_lt_iff_lt_mul (Nat.two_pow_pos k), div_row _ ha,
    Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d)]

/-- With the inserted bits clear the long shift reads the original index. -/
theorem shift_spread (hd : d+k ≤ R) (hi : i < 2^(R-k)) :
    FlatFFT.pull (shift d k R) (spread d k 0 i) = i := by
  have hu : i / 2^d < 2^(R-(d+k)) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos d), ← pow_add,
      show R-(d+k)+d = R-k by omega]
    exact hi
  have ht := Nat.mod_lt i (Nat.two_pow_pos d)
  have hs := GapRotate.shift_at (k := k) ht hu 0
  simp only [Nat.add_sub_of_le hd, zero_mul, zero_add, Nat.div_add_mod'] at hs
  rw [spread, add_zero, mul_assoc, ← pow_add, Nat.add_comm k d]
  exact hs

/-- Odd rows in the low half of the column field. -/
def oddMask (g : Shape) (i : ℕ) :=
  !i.testBit (mu g+1) && i.testBit (mu g+2)

/-- Three zero bits above the parent's packed index. -/
def zeroMask (d i : ℕ) :=
  !i.testBit d && !i.testBit (d+1) && !i.testBit (d+2)

theorem odd_enum (g : Shape) : Enumerates (oddMask g) (spread (mu g+1) 2 2) := by
  apply enumerates (by decide)
  intro q t ht
  simp only [oddMask, bit_high ht (by omega : mu g+1 ≤ mu g+2), bit_high ht le_rfl,
    Nat.sub_self, show mu g+2-(mu g+1) = 1 by omega, Bool.and_eq_true, Bool.not_eq_true',
    Nat.testBit_eq_decide_div_mod_eq, decide_eq_true_eq, decide_eq_false_iff_not,
    pow_zero, pow_one, Nat.div_one]
  omega

theorem zero_enum (d : ℕ) : Enumerates (zeroMask d) (spread d 3 0) := by
  apply enumerates (by decide)
  intro q t ht
  simp only [zeroMask, bit_high ht (by omega : d ≤ d+2), bit_high ht (by omega : d ≤ d+1),
    bit_high ht le_rfl, Nat.sub_self, Nat.add_sub_cancel_left, Bool.and_eq_true,
    Bool.not_eq_true', Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not, pow_zero,
    pow_one, Nat.div_one]
  omega

/-! ## Injection and compression -/

private theorem spread_toggle (d i : ℕ) :
    spread d 2 2 i = spread d 2 0 i ^^^ 2^(d+1) := by
  have hb : (spread d 2 0 i).testBit (d+1) = false := by
    rw [spread, bit_high (Nat.mod_lt _ (Nat.two_pow_pos d)) (by omega),
      Nat.add_sub_cancel_left, FlatFFT.bit_low (by decide : 0 < 2^2) (by decide)]
    rfl
  rw [BitStage.flip_up hb, spread, spread, pow_succ]
  ring

theorem odd_read (h : Room R g) (hi : i < 2^(R-2)) :
    FlatFFT.pull (GapRotate.toOdd R g) (spread (mu g+1) 2 2 i) = i := by
  rw [GapRotate.toOdd, FlatPack.pull_append, spread_toggle]
  simp only [FlatFFT.pull, List.foldr_cons, List.foldr_nil, FlatPack.toggle, FlatFFT.Gate.read,
    ite_true, Nat.xor_xor_cancel_right]
  exact shift_spread (GapRotate.endpoints h).2.2.2 hi

theorem inject_eq (h : Room R g) (x : Mem D) (hi : i < 2^R) :
    GapRotate.inject R g x i =
      route 0 (2^R) (fun _ => true) (oddMask g) x i := by
  have he : GapRotate.inject R g x i =
      if oddMask g i then x (FlatFFT.pull (GapRotate.toOdd R g) i) else 0 := by
    simp only [GapRotate.inject, FlatPack.keep, tab_at _ _ hi,
      moves_at (GapRotate.odd_legal h) _ hi, oddMask, Bool.and_eq_true, Bool.not_eq_true']
    split_ifs <;> first | rfl | grind
  rw [he]
  cases hf : oddMask g i with
  | false => exact (route_off 0 _ _ _ hf).symm
  | true =>
    obtain ⟨j,rfl⟩ := (odd_enum g).cover _ hf
    have hj := (spread_lt (GapRotate.endpoints h).2.2.2 (by decide : 2 < 2^2)).mp hi
    rw [ite_eq_left rfl, odd_read h hj, (odd_enum g).expand 0 x hi]

/-- All selected sources can be recovered, including unused parents. -/
theorem compress_full (h : Room R g) (x : Mem D) (hi : i < 2^(R-2)) :
    GapRotate.compress R g x i =
      route 0 (2^R) (oddMask g) (fun _ => true) (FlatPack.subtract R g x) i := by
  have hj := (spread_lt (GapRotate.endpoints h).2.2.2 (by decide : 2 < 2^2)).mpr hi
  have hp := GapRotate.undo_odd R g (spread (mu g+1) 2 2 i)
  rw [odd_read h hi] at hp
  rw [GapRotate.compress, moves_at (GapRotate.compact_legal h) _ (((odd_enum g).le i).trans_lt hj),
    hp, (odd_enum g).filter 0 _ hj]

theorem compress_eq (h : Room R g) (x : Mem D) (hi : i < g.child.cells) :
    GapRotate.compress R g x i =
      route 0 (2^R) (oddMask g) (fun _ => true) (FlatPack.subtract R g x) i := by
  have hc := h.capacity
  rw [mul_assoc, Shape.grid] at hc
  have hR := h.size
  have he : 2^(R-2)*4 = 2^R := by
    rw [show 4 = 2^2 by decide, ← pow_add, Nat.sub_add_cancel (by omega)]
  rw [Shape.twice] at hi
  apply compress_full h
  omega

/-! ## Placement before the forward butterflies -/

theorem expand_zero (hd : d+3 ≤ R) (x : ℕ → A) (z : A) (hi : i < 2^R) :
    route z (2^R) (fun _ => true) (zeroMask d) x i =
      if zeroMask d i then x (FlatFFT.pull (shift d 3 R) i) else z := by
  cases hf : zeroMask d i with
  | false => exact route_off z _ _ _ hf
  | true =>
    obtain ⟨j,rfl⟩ := (zero_enum d).cover _ hf
    have hj := (spread_lt hd (by decide : 0 < 2^3)).mp hi
    rw [ite_eq_left rfl, shift_spread hd hj, (zero_enum d).expand z x hi]

theorem zero_mirror (hm : d ≤ k) (i : ℕ) :
    zeroMask k (FlatFFT.pull (mirror d (k+3)) i) = zeroMask d i := by
  simp only [zeroMask, GapRotate.mirror_bit,
    show d ≤ k ∧ k < k+3 by omega,
    show d ≤ k+1 ∧ k+1 < k+3 by omega,
    show d ≤ k+2 ∧ k+2 < k+3 by omega, true_and, ite_true,
    show d+(k+3)-1-k = d+2 by omega,
    show d+(k+3)-1-(k+1) = d+1 by omega,
    show d+(k+3)-1-(k+2) = d by omega]
  simp only [Bool.and_assoc, Bool.and_comm]

theorem prepare_eq (h : Room R g) (x : Mem D) (hi : i < 2^R) :
    GapRotate.prepare R g x i =
      moves R (mirror (mu g) (g.e+3))
        (route 0 (2^R) (fun _ => true) (zeroMask g.e) x) i := by
  have hm : mu g ≤ g.e := by have := FlatPack.split g; omega
  have legal := GapRotate.mirror_legal (l := mu g) h.size
  rw [moves_at legal _ hi, expand_zero h.size _ _ (pull_lt legal.fits hi), zero_mirror hm]
  simp only [GapRotate.prepare, FlatPack.keep, tab_at _ _ hi,
    moves_at (GapRotate.butterfly_legal h) _ hi, zeroMask, Bool.and_eq_true, Bool.not_eq_true']
  rw [GapRotate.toButterfly, FlatPack.pull_append]
  split_ifs <;> first | rfl | grind

/-! ## Inverse fold

Insert the high row bit first, then the two low column bits. Their
composition is increasing, so only one stable filter is needed.
-/

def foldMask (g : Shape) (i : ℕ) :=
  !i.testBit (mu g) && !i.testBit (mu g+1) && !i.testBit (g.e+2)

def foldAddr (g : Shape) := spread (mu g) 2 0 ∘ spread g.e 1 0

theorem spread_high (hd : d ≤ j) (ha : a < 2^k) (i : ℕ) :
    (spread d k a i).testBit (j+k) = i.testBit j := by
  have ht := Nat.mod_lt i (Nat.two_pow_pos d)
  rw [spread, bit_high ht (by omega), bit_high ha (by omega), Nat.testBit_div_two_pow,
    show j+k-d-k+d = j by omega]

theorem fold_enum (g : Shape) : Enumerates (foldMask g) (foldAddr g) := by
  let low := fun i : ℕ => !i.testBit (mu g) && !i.testBit (mu g+1)
  let high := fun i : ℕ => !i.testBit g.e
  have lo : Enumerates low (spread (mu g) 2 0) := by
    apply enumerates (by decide)
    intro q t ht
    unfold low
    rw [bit_high ht (by omega : mu g ≤ mu g+1), bit_high ht le_rfl,
      Nat.sub_self, Nat.add_sub_cancel_left]
    simp only [Bool.and_eq_true, Bool.not_eq_true',
      Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not, pow_zero, pow_one, Nat.div_one]
    omega
  have hi : Enumerates high (spread g.e 1 0) := by
    apply enumerates (by decide)
    intro q t ht
    unfold high
    rw [bit_high ht le_rfl, Nat.sub_self]
    simp only [Bool.not_eq_true',
      Nat.testBit_eq_decide_div_mod_eq, decide_eq_false_iff_not, pow_zero, pow_one, Nat.div_one]
    omega
  have hm : mu g ≤ g.e := by have := FlatPack.split g; omega
  have he (j : ℕ) : foldMask g (spread (mu g) 2 0 j) = high j := by
    change (low _ && !(_ : ℕ).testBit (g.e+2)) = _
    rw [lo.hit, Bool.true_and, spread_high hm (by decide)]
  refine ⟨lo.mono.comp hi.mono, fun i => (he _).trans (hi.hit i), ?_⟩
  intro j hj
  have hl : low j = true := (Bool.and_eq_true _ _ |>.mp hj).1
  obtain ⟨u,rfl⟩ := lo.cover _ hl
  rw [he] at hj
  obtain ⟨v,rfl⟩ := hi.cover _ hj
  exact ⟨v,rfl⟩

theorem fold_cell (g : Shape) (j : ℕ) {t : ℕ} (hk : k < g.p.B) (ht : t < g.p.m) :
    foldAddr g ((j*g.p.B+k)*g.p.m+t) = Grid.atCell g.p j k t := by
  have hn : g.p.B*g.p.m = 2^g.e := (plan_size g.e).symm
  have hc := (FlatTree.addr_lt hk ht).trans_eq hn
  have hc' := ht.trans_eq (FlatPack.columns g)
  have hp : (j*2^1+0)*2^g.e+(k*g.p.m+t) = (j*g.p.T+k)*2^mu g+t := by
    rw [← hn, ← FlatPack.columns, Plan.T, pow_one, add_zero]
    ring
  rw [foldAddr, Function.comp_apply, add_mul, mul_assoc, hn, add_assoc,
    spread_at _ _ _ hc, hp, spread_at _ _ _ hc', Grid.atCell, FlatPack.pitch,
    add_zero, mul_assoc, ← pow_add, Nat.add_comm 2 (mu g)]

theorem fold_lt (hd : g.e+3 ≤ R) : foldAddr g i < 2^R ↔ i < 2^(R-3) := by
  have := FlatPack.split g
  rw [foldAddr, Function.comp_apply,
    spread_lt (by omega : mu g + 2 ≤ R) (by decide),
    spread_lt (by omega : g.e + 1 ≤ R-2) (by decide), show R-2-1 = R-3 by omega]

/-- The filter agrees even for an arena filled to its parent capacity. -/
theorem packed_full (hd : g.e+3 ≤ R) (x : Mem D) (hi : i < 2^(R-3)) :
    FlatFold.packed D R g x i =
      route 0 (2^R) (foldMask g) (fun _ => true) (FlatFold.folded D R g x) i := by
  have hf := (fold_lt hd).mpr hi
  rw [(fold_enum g).filter 0 _ hf]
  let j := i / g.p.m / g.p.B
  let k := i / g.p.m % g.p.B
  let t := i % g.p.m
  have hk : k < g.p.B := Nat.mod_lt _ g.p.B_pos
  have ht : t < g.p.m := Nat.mod_lt _ g.p.m_pos
  have he : (j*g.p.B+k)*g.p.m+t = i := by
    unfold j k t
    rw [Nat.div_add_mod', Nat.div_add_mod']
  rw [← he, fold_cell g j hk ht] at hf ⊢
  have hm := FlatFold.layout g
  exact FlatFold.compact_at g.p hm.1 (by omega) _ j hk ht hf

theorem packed_eq (h : Room R g) (x : Mem D) (hi : i < g.cells) :
    FlatFold.packed D R g x i =
      route 0 (2^R) (foldMask g) (fun _ => true) (FlatFold.folded D R g x) i := by
  have hc := h.capacity
  rw [mul_assoc, Shape.grid] at hc
  have hR := h.size
  have he : 2^(R-3)*8 = 2^R := by
    rw [show 8 = 2^3 by decide, ← pow_add, Nat.sub_add_cancel (by omega)]
  apply packed_full hR
  omega

/-! ## Full-bank compression

Some callers retain padding in their invariants. Move a single bit to
the high end with a stable partition, optionally exchanging its two
classes. Moving the two odd-row bits in order also restores the exact
values on the three discarded quarters of the bank.
-/

open StreamRoute (mask weave fan)

theorem bit_enum (d : ℕ) (b : Bool) : Enumerates (mask d b) (spread d 1 b.toNat) := by
  apply enumerates (by cases b <;> decide)
  intro q t ht
  rw [StreamRoute.mask_eq, bit_high ht le_rfl, Nat.sub_self, Nat.testBit_zero]
  cases b <;> simp

private theorem top_index (hr : 0 < R) (hi : i < 2^R) (b : Bool)
    (hb : mask (R-1) b i = true) :
    spread (R-1) 1 b.toNat (i % 2^(R-1)) = i := by
  obtain ⟨u,rfl⟩ := (bit_enum _ _).cover _ hb
  have hu := (spread_lt (by omega : R-1+1 ≤ R) (by cases b <;> decide : b.toNat < 2^1)).mp hi
  have hm : spread (R-1) 1 b.toNat u % 2^(R-1) = u := by
    rw [spread, Nat.div_eq_of_lt hu, zero_mul, zero_add, Nat.mod_eq_of_lt hu,
      Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hu]
  rw [hm]

theorem route_bit (z : A) (x : ℕ → A) (hd : d < R) (hi : i < 2^R)
    (a b : Bool) (hb : mask (R-1) b i = true) :
    route z (2^R) (mask d a) (mask (R-1) b) x i =
      x (spread d 1 a.toNat (i % 2^(R-1))) := by
  have hj := (spread_lt hd (by cases a <;> decide : a.toNat < 2^1)).mpr
    (Nat.mod_lt i (Nat.two_pow_pos (R-1)))
  apply route_rank z x hb hj ((bit_enum d a).hit _)
  rw [(bit_enum d a).index]
  have h := (bit_enum (R-1) b).index (i % 2^(R-1))
  rwa [top_index (by omega) hi b hb] at h

def liftBit (R d : ℕ) (inv : Bool) (z : A) (x : ℕ → A) :=
  weave z (2^R) (mask d inv) (mask (R-1) false) x

def liftRead (R d : ℕ) (inv : Bool) (i : ℕ) :=
  spread d 1 (i.testBit (R-1) ^^ inv).toNat (i % 2^(R-1))

theorem liftRead_lt (hd : d < R) (inv : Bool) (i : ℕ) : liftRead R d inv i < 2^R := by
  unfold liftRead
  exact (spread_lt hd (by cases i.testBit (R-1) ^^ inv <;> decide :
    (i.testBit (R-1) ^^ inv).toNat < 2^1)).mpr (Nat.mod_lt i (Nat.two_pow_pos (R-1)))

theorem liftBit_at (z : A) (x : ℕ → A) (hd : d < R) (hi : i < 2^R) (inv : Bool) :
    liftBit R d inv z x i = x (liftRead R d inv i) := by
  rw [liftBit, weave, StreamRoute.other_mask, StreamRoute.other_mask, liftRead]
  cases h : i.testBit (R-1) with
  | false =>
    have hb := StreamRoute.mask_eq.mpr h
    rw [ite_eq_left hb, Bool.false_xor, route_bit z x hd hi inv false hb]
  | true =>
    rw [ite_eq_right (by simp [h]), Bool.true_xor]
    exact route_bit z x hd hi _ _ (StreamRoute.mask_eq.mpr h)

theorem liftRead_bit (hd : d < R) (hj : j < R) (inv : Bool) (i : ℕ) :
    (liftRead R d inv i).testBit j =
      if j < d then i.testBit j else if j = d then i.testBit (R-1) ^^ inv
      else i.testBit (j-1) := by
  unfold liftRead
  by_cases h : j < d
  · rw [ite_eq_left h, spread, FlatFFT.bit_low (Nat.mod_lt _ (Nat.two_pow_pos d)) h,
      Nat.testBit_mod_two_pow, Nat.testBit_mod_two_pow]
    simp [h, show j < R-1 by omega]
  rw [ite_eq_right h]
  by_cases he : j = d
  · subst j
    rw [ite_eq_left rfl, spread, bit_high (Nat.mod_lt _ (Nat.two_pow_pos d)) le_rfl,
      Nat.sub_self, Nat.testBit_zero]
    cases i.testBit (R-1) ^^ inv <;> simp [Nat.add_mod]
  · have hb : (i.testBit (R-1) ^^ inv).toNat < 2^1 := by
      cases i.testBit (R-1) ^^ inv <;> decide
    rw [ite_eq_right he, show j = j-1+1 by omega,
      spread_high (by omega : d ≤ j-1) hb, Nat.testBit_mod_two_pow]
    simp [show j-1 < R-1 by omega]

private theorem lift_odd (h : Room R g) (hi : i < 2^R) :
    FlatFFT.pull (GapRotate.fromOdd R g) i =
      liftRead R (mu g+2) true (liftRead R (mu g+1) false i) := by
  have hd := (GapRotate.endpoints h).2.2.2
  let u := liftRead R (mu g+1) false i
  let v := liftRead R (mu g+2) true u
  have hv : v < 2^R := liftRead_lt (by omega) _ _
  suffices he : FlatFFT.pull (GapRotate.toOdd R g) v = i by
    exact (congrArg (FlatFFT.pull (GapRotate.fromOdd R g)) he.symm).trans (GapRotate.undo_odd R g v)
  apply Nat.eq_of_testBit_eq
  intro j
  by_cases hj : j < R
  · rw [GapRotate.toOdd, FlatPack.pull_append, GapRotate.shift_bit hd]
    let b := if j < mu g+1 ∨ R ≤ j then j else if j < R-2 then j+2 else mu g+1+R-1-j
    have hb : b < R := by unfold b; split_ifs <;> omega
    change ((FlatPack.toggle (mu g+2)).read v).testBit b = _
    rw [FlatFFT.Gate.bit_read, show (FlatPack.toggle (mu g+2)).bit = mu g+2 from rfl,
      show (FlatPack.toggle (mu g+2)).mask v = true from rfl]
    have read (t : ℕ) (ht : t < R) : u.testBit t =
        if t < mu g+1 then i.testBit t else if t = mu g+1 then i.testBit (R-1)
        else i.testBit (t-1) := by
      rw [show u = _ from rfl, liftRead_bit (by omega) ht, Bool.xor_false]
    rw [show v = liftRead R (mu g+2) true u from rfl, liftRead_bit (by omega) hb,
      read b hb, read (R-1) (by omega), read (b-1) (by omega)]
    by_cases hl : j < mu g+1
    · rw [show b = j by simp [b, hl], ite_eq_right (by omega), ite_eq_left (by omega),
        ite_eq_left hl]
    by_cases hm : j < R-2
    · rw [show b = j+2 by simp [b, hl, hj.not_ge, hm], ite_eq_right (by omega),
        ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega),
        ite_eq_right (by omega), show j+2-1-1 = j by omega]
    rcases (show j = R-2 ∨ j = R-1 by omega) with he | he
    · rw [show b = mu g+2 by unfold b; split_ifs <;> omega,
        ite_eq_left rfl, ite_eq_right (lt_irrefl _), ite_eq_left rfl,
        ite_eq_right (by omega), ite_eq_right (by omega), Bool.xor_true, Bool.xor_true,
        Bool.not_not, show R-1-1 = j by omega]
    · rw [show b = mu g+1 by unfold b; split_ifs <;> omega,
        ite_eq_right (by omega), ite_eq_left (by omega), ite_eq_right (lt_irrefl _),
        ite_eq_left rfl, he]
  · have hp := pull_lt (GapRotate.odd_legal h).fits hv
    have hle := Nat.pow_le_pow_right (by decide : 0 < 2) (le_of_not_gt hj)
    rw [Nat.testBit_lt_two_pow (hp.trans_le hle), Nat.testBit_lt_two_pow (hi.trans_le hle)]

def shrink (R : ℕ) (g : Shape) (x : Mem D) :=
  liftBit R (mu g+1) false 0 (liftBit R (mu g+2) true 0 (FlatPack.subtract R g x))

theorem shrink_eq (h : Room R g) (x : Mem D) (hi : i < 2^R) :
    GapRotate.compress R g x i = shrink R g x i := by
  have hd := (GapRotate.endpoints h).2.2.2
  have h1 : mu g+1 < R := by omega
  rw [GapRotate.compress, moves_at (GapRotate.compact_legal h) _ hi, lift_odd h hi,
    shrink, liftBit_at _ _ h1 hi, liftBit_at _ _ (by omega) (liftRead_lt h1 _ _)]

/-! ## Full-bank fold

The old fold ignores the top three output bits. Broadcast the filter
result along those three axes to recover all the duplicated outputs.
-/

private theorem packed_flip (hd : g.e+3 ≤ R) (x : Mem D) (hi : i < 2^R)
    (lo : R-3 ≤ d) (hd' : d < R) :
    FlatFold.packed D R g x (i ^^^ 2^d) = FlatFold.packed D R g x i := by
  have hj := BitStage.flip_lt hd' hi
  let m := FlatFold.mu g
  have hm : m + g.p.l = g.e := (FlatFold.layout g).2
  obtain ⟨a,ha,hb⟩ := FlatFold.compact_source (A := ZMod D.q) m g.p.l (R-m) (i ^^^ 2^d)
  obtain ⟨u,hu,hv⟩ := FlatFold.compact_source (A := ZMod D.q) m g.p.l (R-m) i
  rw [FlatFold.packed, FlatFold.sweep_at (FlatFold.compact_fit _ _ _) _ hj,
    FlatFold.sweep_at (FlatFold.compact_fit _ _ _) _ hi, ha, hu]
  apply congrArg
  apply Nat.eq_of_testBit_eq
  intro j
  have keep (b : ℕ) (hne : b ≠ d) : (i ^^^ 2^d).testBit b = i.testBit b := by
    simp [Nat.testBit_xor, hne.symm]
  rw [hb, hv, Nat.add_sub_of_le (show m ≤ R by omega)]
  split
  · unfold FlatFold.wire
    split_ifs <;> first | rfl | exact keep _ (by omega)
  · exact keep _ (by omega)

private theorem fan_prefix (hd : g.e+3 ≤ R) (x y : Mem D)
    (lo : R-3 ≤ d) (hd' : d < R)
    (eq : ∀ j < 2^d, FlatFold.packed D R g x j = y j)
    (hi : i < 2^(d+1)) : FlatFold.packed D R g x i = fan 0 (2^R) d false y i := by
  have hi' := hi.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hd')
  rw [fan]
  cases hb : i.testBit d with
  | false =>
    rw [ite_eq_left (StreamRoute.mask_eq.mpr hb)]
    exact eq _ ((FlatPack.top_false hi).mp hb)
  | true =>
    have flip := StreamRoute.route_toggle 0 y hd' hi' (b := true) (StreamRoute.mask_eq.mpr hb)
    rw [Bool.not_true] at flip
    rw [ite_eq_right (by simp [hb]), Bool.not_false, flip, ← packed_flip hd x hi' lo hd']
    apply eq
    have := BitStage.flip_down hb
    rw [pow_succ] at hi
    omega

def closeFold (R : ℕ) (g : Shape) (x : Mem D) :=
  fan 0 (2^R) (R-1) false (fan 0 (2^R) (R-2) false (fan 0 (2^R) (R-3) false
    (route 0 (2^R) (foldMask g) (fun _ => true) (FlatFold.folded D R g x))))

theorem closeFold_eq (hd : g.e+3 ≤ R) (x : Mem D) (hi : i < 2^R) :
    FlatFold.packed D R g x i = closeFold R g x i := by
  apply fan_prefix hd x _ (by omega) (by omega) _ (by rwa [Nat.sub_add_cancel (by omega)])
  intro j hj
  apply fan_prefix hd x _ (by omega) (by omega) _ (by rwa [show R-2+1 = R-1 by omega])
  intro k hk
  apply fan_prefix hd x _ le_rfl (by omega) _ (by rwa [show R-3+1 = R-2 by omega])
  exact fun _ h => packed_full hd x h

/-! ## Timeline adapters

The full-bank contracts depend only on the exponent, even if the caller
has not yet established the number of live parents.
-/

def start (R : ℕ) (inv : Bool) (g : Shape) (x : Mem D) :=
  if inv then
    moves R (mirror (mu g+2) (g.e+3)) (route 0 (2^R) (fun _ => true) (oddMask g) x)
  else
    moves R (mirror (mu g) (g.e+3)) (route 0 (2^R) (fun _ => true) (zeroMask g.e) x)

def finish (R : ℕ) (inv : Bool) (g : Shape) (c : RotatePlanes.Plane) (y x : Mem D) :=
  if inv then closeFold R g x else shrink R g (PostRanges.negate R g c y x)

theorem start_eq (hd : g.e+3 ≤ R) (inv : Bool) (x : Mem D) (hi : i < 2^R) :
    Timeline.beginData R inv g x i = start R inv g x i := by
  have room : Room R {g with count := 0} := ⟨hd, Nat.zero_le _⟩
  cases inv with
  | false => exact prepare_eq room x hi
  | true =>
    have he : FlatPass.cols g + FlatPass.rows g = g.e+3 := by
      rw [add_comm, FlatPass.bits]
    have legal := GapRotate.mirror_legal (l := mu g+2) hd
    rw [Timeline.beginData, start, ite_eq_left rfl, ite_eq_left rfl, he,
      show FlatPass.cols g = mu g+2 from rfl, moves_at legal _ hi, moves_at legal _ hi]
    exact inject_eq room x (pull_lt legal.fits hi)

theorem finish_eq (hd : g.e+3 ≤ R) (inv : Bool) (c : RotatePlanes.Plane) (y x : Mem D)
    (hi : i < 2^R) : Timeline.endData R inv g c y x i = finish R inv g c y x i := by
  cases inv with
  | false =>
    have room : Room R {g with count := 0} := ⟨hd, Nat.zero_le _⟩
    exact shrink_eq room (PostRanges.negate R g c y x) hi
  | true => exact closeFold_eq hd x hi

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.StreamGap

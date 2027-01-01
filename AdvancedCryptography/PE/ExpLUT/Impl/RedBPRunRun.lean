import PE.ExpLUT.Impl.RedBPRunProg

/-!
# The steps of the `BPRun` machine

The state before step `i` (`mi`): the table and attribute bits from block `i` on, the state
`z_i`, the registers `ACC = C = 0^b`, `R = 0^(b-1) 1`, and the outputs `u`, `z` holding
`u_0 … u_(i-1)` and `z_0 … z_i` behind zeros. One step (`stepF`) takes `mi i` to `mi (i + 1)`:

* `horner_iter`: eight Horner rounds leave `S x_i mod 2^b` in `ACC`;
* `oU_iter`, `oZ_iter`: shifting a register into an output register;
* `scan_iter`: the scan of the `b 2^b` bits of the table block, with the entry counter `C`, the
  one-hot register `R` and the state `Z` (`scanS`).
-/

namespace AdvancedCryptography.ExpLUT.Red

open SigabaNeo.CoinBlocks (slice)

open SigabaNeo.Circuit.RingOps

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.Words SigabaNeo.ComponentMachines.Shift SigabaNeo.ComponentMachines.RingArithmetic

namespace BPRunTM

/-! ### Words -/

theorem bitsBE_zero' (w : ℕ) : Component.bitsBE w 0 = Z w :=
  (eq_bitsBE (by simp) (Words.bitsVal_replicate_false w)).symm

theorem length_O (b : ℕ) : (O b).length = b := by simp

theorem drop_flatMap_bitsBE (w : ℕ) : ∀ (xs : List ℕ) (n : ℕ),
    (xs.flatMap (Component.bitsBE w)).drop (n * w) = (xs.drop n).flatMap (Component.bitsBE w)
  | [], n => by simp
  | x :: xs, 0 => by simp
  | x :: xs, n + 1 => by
    rw [List.flatMap_cons, show (n + 1) * w = w + n * w by ring, ← List.drop_drop,
      List.drop_left' (Component.length_bitsBE _ _), drop_flatMap_bitsBE w xs n]
    simp

theorem length_flatMap_bitsBE (w : ℕ) (xs : List ℕ) :
    (xs.flatMap (Component.bitsBE w)).length = xs.length * w := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih]; ring

/-- A sum modulo `M` with the first summand reduced. -/
theorem mod_add_mod' (a c M : ℕ) : (a % M + c) % M = (a + c) % M := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

/-- A register of width `b` holding `v`, as the word of `v`. -/
theorem eq_bitsBE' {l : List Bool} {b : ℕ} (hl : l.length = b) : l = Component.bitsBE b (bitsVal l) :=
  (bitsBE_bitsVal hl).symm

/-- The sum of two registers of width `b`. -/
theorem add_bitsBE (b x y : ℕ) :
    (carryOp addBit (Component.bitsBE b x) (Component.bitsBE b y)).2 = Component.bitsBE b (x + y) := by
  rw [eq_bitsBE' (l := (carryOp addBit _ _).2) (b := b) (by simp), bitsVal_add _ _ (by simp),
    bitsVal_bitsBE, bitsVal_bitsBE, Component.length_bitsBE, ← Nat.add_mod, bitsBE_mod']

theorem bitsVal_O {b : ℕ} (hb : 0 < b) : bitsVal (O b) = 1 := by
  obtain ⟨c, rfl⟩ : ∃ c, b = c + 1 := ⟨b - 1, by omega⟩
  show bitsVal ((List.replicate (c + 1) false ++ [true]).tail) = 1
  rw [List.replicate_succ, List.cons_append, List.tail_cons, bitsVal_append_one,
    Words.bitsVal_replicate_false]
  rfl

theorem O_eq {b : ℕ} (hb : 0 < b) : O b = Component.bitsBE b 1 := eq_bitsBE (by simp) (bitsVal_O hb)

/-! ### Horner rounds -/

variable (c : Cs)

/-- The state after `j` Horner rounds over the bits `Y`, with `sb = S mod 2^b`. -/
def hornerS (b s' : ℕ) (Y : List Bool) (m : MS) (j : ℕ) : MS :=
  { m with xbc := Y.drop j, acc := Component.bitsBE b (s' * bitsVal ((Y ++ Z 8).take j) % 2 ^ b) }

theorem hd_take_one (l : List Bool) : hd (l.take 1) = hd l := by cases l <;> rfl

theorem hd_drop_pad {Y : List Bool} {j : ℕ} (hj : j < 8) :
    hd (Y.drop j) = hd ((Y ++ Z 8).drop j) := by
  by_cases h : j < Y.length
  · rw [List.drop_append_of_le_length h.le]
    obtain ⟨x, r, hx⟩ : ∃ x r, Y.drop j = x :: r :=
      List.exists_cons_of_ne_nil (by simp; omega)
    rw [hx]; rfl
  · rw [List.drop_eq_nil_of_le (by omega), List.drop_append,
      List.drop_eq_nil_of_le (by omega), List.nil_append, List.drop_replicate]
    obtain ⟨c, hc⟩ : ∃ c, 8 - (j - Y.length) = c + 1 := ⟨8 - (j - Y.length) - 1, by omega⟩
    rw [hc]; rfl

theorem horner_step {b s' : ℕ} (_hs : s' < 2 ^ b) (hsb : c.sb = Component.bitsBE b s') (Y : List Bool)
    (m : MS) {j : ℕ} (hj : j < 8) :
    hstep c (hornerS b s' Y m j) = hornerS b s' Y m (j + 1) := by
  have hl : j < (Y ++ Z 8).length := by simp; omega
  simp only [hstep, hornerS, hd_take_one, hsb, List.tail_drop]
  congr 1
  rw [take_succ_hd hl, bitsVal_append_one, ← hd_drop_pad hj]
  set v := bitsVal ((Y ++ Z 8).take j)
  set x := hd (Y.drop j)
  have e1 : (Component.bitsBE b (s' * v % 2 ^ b) ++ [false]).tail = Component.bitsBE b (2 * (s' * v)) := by
    rw [eq_bitsBE' (l := (_ ++ [false]).tail) (b := b) (by simp), bitsVal_sin_false,
      bitsVal_bitsBE, Component.length_bitsBE, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod,
      bitsBE_mod']
  rw [e1]
  have e2 : s' * (2 * v + x.toNat) = 2 * (s' * v) + s' * x.toNat := by ring
  rw [e2, bitsBE_mod']
  cases x
  · simp
  · rw [add_bitsBE]; simp

theorem horner_iter {b s' : ℕ} (hs : s' < 2 ^ b) (hsb : c.sb = Component.bitsBE b s') (Y : List Bool)
    (m : MS) (hY : m.xbc = Y) (ha : m.acc = Z b) :
    ∀ j ≤ 8, (hstep c)^[j] m = hornerS b s' Y m j
  | 0, _ => by
    cases m
    simp only [hornerS] at hY ha ⊢
    simp [hY, ha, bitsBE_zero']
  | j + 1, hj => by
    rw [Function.iterate_succ_apply', horner_iter hs hsb Y m hY ha j (by omega),
      horner_step c hs hsb Y m (by omega)]

/-! ### Shifting a register into an output -/

theorem oU_iter (m : MS) : ∀ n,
    oUstep^[n] m = { m with uo := (shiftPair^[n] (m.uo, m.u)).1, u := (shiftPair^[n] (m.uo, m.u)).2 }
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ_apply', oU_iter m n, Function.iterate_succ_apply']
    rfl

theorem oZ_iter (m : MS) : ∀ n,
    oZstep^[n] m = { m with zo := (shiftPair^[n] (m.zo, m.z)).1, z := (shiftPair^[n] (m.zo, m.z)).2 }
  | 0 => by simp
  | n + 1 => by
    rw [Function.iterate_succ_apply', oZ_iter m n, Function.iterate_succ_apply']
    rfl

theorem oU_full (m : MS) {b : ℕ} (hu : m.u.length = b) :
    oUstep^[b] m = { m with uo := (m.uo ++ m.u).drop b } := by
  rw [oU_iter, ← hu, shiftPair_iter_length]

theorem oZ_full (m : MS) {b : ℕ} (hz : m.z.length = b) :
    oZstep^[b] m = { m with zo := (m.zo ++ m.z).drop b } := by
  rw [oZ_iter, ← hz, shiftPair_iter_length]

/-! ### The scan of a table block -/

/-- The bits of the selected entry shifted into `Z` after `j` bits. -/
def selc (b uv j : ℕ) : ℕ := min (j - uv * b) b

/-- The state after `j` bits of the block `slice`, from the state `m`, with the address `uv`. -/
def scanS (b uv : ℕ) (slice : List Bool) (m : MS) (j : ℕ) : MS :=
  { m with
    tabc := slice.drop j
    c := Component.bitsBE b (j / b)
    r := rot (j % b) (O b)
    z := (m.z ++ (slice.drop (uv * b)).take (selc b uv j)).drop (selc b uv j) }

theorem scan_step {b uv : ℕ} (hob : c.ob = O b) (slice : List Bool) (m : MS)
    (hu : m.u = Component.bitsBE b uv) (huv : uv < 2 ^ b) (hblk : b * 2 ^ b ≤ slice.length) {j : ℕ}
    (hj : j < b * 2 ^ b) :
    sstep c (scanS b uv slice m j) = scanS b uv slice m (j + 1) := by
  have hb : 0 < b := by
    rcases Nat.eq_zero_or_pos b with h | h
    · subst h; simp at hj
    · exact h
  have hjb : j / b < 2 ^ b := by
    rw [Nat.div_lt_iff_lt_mul hb, mul_comm]; exact hj
  have hmod := Nat.mod_lt j hb
  obtain ⟨d1, d2⟩ := div_mod_succ (j := j) hb
  simp only [sstep, scanS, hu, hd_take_one, List.tail_drop]
  congr 1
  · -- `Z`
    by_cases hsel : j / b = uv
    · have hlo : uv * b ≤ j := by rw [← hsel]; exact Nat.div_mul_le_self j b
      have hhi : j < uv * b + b := by
        rw [← hsel]; have := Nat.lt_div_mul_add (a := j) hb; omega
      have hs1 : selc b uv j = j - uv * b := by simp only [selc]; omega
      have hs2 : selc b uv (j + 1) = j - uv * b + 1 := by simp only [selc]; omega
      have hx : j - uv * b < (slice.drop (uv * b)).length := by
        simp only [List.length_drop]
        have : uv * b + b ≤ b * 2 ^ b := by
          rw [mul_comm b (2 ^ b)]; nlinarith
        omega
      simp only [decide_eq_true ((bitsBE_eq_bitsBE_iff hjb huv).mpr hsel), ↓reduceIte]
      rw [hs1, hs2,
        ← shift_take_succ _ _ hx, List.drop_drop, show uv * b + (j - uv * b) = j by omega]
    · have hne : decide (Component.bitsBE b (j / b) = Component.bitsBE b uv) = false := by
        simpa using fun h => hsel ((bitsBE_eq_bitsBE_iff hjb huv).mp h)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      have : selc b uv (j + 1) = selc b uv j := by
        simp only [selc]
        rcases Nat.lt_or_gt_of_ne hsel with h | h
        · have := (Nat.div_lt_iff_lt_mul hb).mp h
          omega
        · have h2 : (uv + 1) * b ≤ j := (Nat.le_div_iff_mul_le hb).mp h
          rw [Nat.add_mul, one_mul] at h2
          omega
      rw [this]
  · -- `C`
    rw [hd_rot_oneW hmod]
    by_cases h : j % b = b - 1
    · simp only [decide_eq_true h, ↓reduceIte]
      rw [hob, O_eq hb, add_bitsBE, (d1 h).1]
    · simp only [decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
      rw [(d2 h).1]
  · -- `R`
    have hr := rot_succ (l := O b) (j := j % b) (by simp; omega)
    refine hr.trans ?_
    by_cases h : j % b = b - 1
    · rw [(d1 h).2, show j % b + 1 = (O b).length by simp; omega, rot_length, rot_zero]
    · rw [(d2 h).2]

theorem scan_iter {b uv : ℕ} (hob : c.ob = O b) (slice : List Bool) (m : MS)
    (hu : m.u = Component.bitsBE b uv) (huv : uv < 2 ^ b) (hblk : b * 2 ^ b ≤ slice.length) :
    ∀ j ≤ b * 2 ^ b, (sstep c)^[j] (scanS b uv slice m 0) = scanS b uv slice m j
  | 0, _ => rfl
  | j + 1, hj => by
    rw [Function.iterate_succ_apply', scan_iter hob slice m hu huv hblk j (by omega),
      scan_step c hob slice m hu huv hblk (by omega)]

theorem scanS_zero {b uv : ℕ} (slice : List Bool) (m : MS) (ht : m.tabc = slice)
    (hc : m.c = Z b) (hr : m.r = O b) : scanS b uv slice m 0 = m := by
  cases m
  simp only [scanS, selc] at ht hc hr ⊢
  simp [ht, hc, hr, bitsBE_zero', rot_zero]

theorem scanS_end {b uv : ℕ} (slice : List Bool) (m : MS) (hz : m.z.length = b)
    (huv : uv < 2 ^ b) :
    scanS b uv slice m (b * 2 ^ b) =
      { m with
        tabc := slice.drop (b * 2 ^ b)
        c := Z b
        r := O b
        z := (slice.drop (uv * b)).take b } := by
  simp only [scanS, selc]
  have e1 : min (b * 2 ^ b - uv * b) b = b := by
    have : uv * b + b ≤ b * 2 ^ b := by rw [mul_comm b (2 ^ b)]; nlinarith
    omega
  rw [e1, List.drop_left' hz]
  rcases Nat.eq_zero_or_pos b with hb | hb
  · subst hb; simp [rot_zero, Component.bitsBE]
  · rw [Nat.mul_div_cancel_left _ hb, Nat.mul_mod_right, rot_zero, ← bitsBE_mod', Nat.mod_self,
      bitsBE_zero']

/-! ### One step -/

theorem bitsBE_congr {b A B : ℕ} (h : A % 2 ^ b = B % 2 ^ b) : Component.bitsBE b A = Component.bitsBE b B := by
  rw [← bitsBE_mod', h, bitsBE_mod']

theorem xb_take (xb : List ℕ) (hxb : ∀ y ∈ xb, y < 2 ^ 8) (i : ℕ) :
    bitsVal (((xb.flatMap (Component.bitsBE 8)).drop (8 * i) ++ Z 8).take 8) = xb.getD i 0 := by
  by_cases hi : i < xb.length
  · have hl : 8 ≤ ((xb.flatMap (Component.bitsBE 8)).drop (8 * i)).length := by
      rw [List.length_drop, length_flatMap_bitsBE]; omega
    rw [List.take_append_of_le_length hl, mul_comm, take_drop_flatMap_bitsBE 8 xb i hi,
      bitsVal_bitsBE, Nat.mod_eq_of_lt (by rw [List.getD_eq_getElem _ _ hi]; exact hxb _ (List.getElem_mem hi))]
  · rw [List.drop_eq_nil_of_le (by rw [length_flatMap_bitsBE]; omega), List.nil_append,
      List.take_replicate, Words.bitsVal_replicate_false, List.getD_eq_default _ _ (by omega)]

/-- The fixed words of the steps. -/
structure CsOk (c : Cs) (S b : ℕ) : Prop where
  sb : c.sb = Component.bitsBE b (S % 2 ^ b)
  ub : c.ub.length = b
  zb : c.zb = Z b
  ob : c.ob = O b
  nb : c.nb.length = b * 2 ^ b

section Steps

variable (S b T : ℕ) (tab xb : List ℕ)

/-- The state `z_i`. -/
abbrev zf (i : ℕ) : ℕ := bpStates S b tab xb i

/-- The address `u_i`. -/
abbrev uf (i : ℕ) : ℕ := (zf S b tab xb i + S * xb.getD i 0) % 2 ^ b

/-- The output `u` before step `i`. -/
def uoF (i : ℕ) : List Bool :=
  Z ((T - i) * b) ++ ((List.range i).map (uf S b tab xb)).flatMap (Component.bitsBE b)

/-- The output `z` before step `i`. -/
def zoF (i : ℕ) : List Bool :=
  Z ((T - i) * b) ++ Z b ++
    ((List.range i).map fun j => zf S b tab xb (j + 1)).flatMap (Component.bitsBE b)

/-- The state before step `i`. -/
def mi (i : ℕ) : MS :=
  ⟨(tab.flatMap (Component.bitsBE b)).drop (i * (b * 2 ^ b)), (xb.flatMap (Component.bitsBE 8)).drop (8 * i),
    Component.bitsBE b (zf S b tab xb i), Z b, [], Z b, O b, uoF S b T tab xb i, zoF S b T tab xb i⟩

theorem zf_lt (i : ℕ) : zf S b tab xb i < 2 ^ b := by
  cases i with
  | zero => simp [zf, bpStates]
  | succ i => exact Nat.mod_lt _ (by positivity)

theorem shift_out {T i : ℕ} (hi : i < T) (F B : List Bool) :
    (Z ((T - i) * b) ++ F ++ B).drop b = Z ((T - (i + 1)) * b) ++ F ++ B := by
  have e : (T - i) * b = b + (T - (i + 1)) * b := by
    rw [show T - i = (T - (i + 1)) + 1 by omega]; ring
  rw [e]
  unfold Z
  rw [List.replicate_add, List.append_assoc, List.append_assoc, List.append_assoc,
    List.drop_left' (by simp)]

theorem uoF_succ {i : ℕ} (hi : i < T) :
    (uoF S b T tab xb i ++ Component.bitsBE b (uf S b tab xb i)).drop b = uoF S b T tab xb (i + 1) := by
  rw [uoF, uoF, shift_out b hi, List.range_succ, List.map_append, List.flatMap_append]
  simp

theorem zoF_succ {i : ℕ} (hi : i < T) :
    (zoF S b T tab xb i ++ Component.bitsBE b (zf S b tab xb (i + 1))).drop b =
      zoF S b T tab xb (i + 1) := by
  rw [zoF, zoF, List.append_assoc (Z ((T - i) * b)), shift_out b hi, List.range_succ,
    List.map_append, List.flatMap_append]
  simp only [Z, List.append_assoc]
  simp

theorem getD_drop' (l : List ℕ) (n j : ℕ) : (l.drop n).getD j 0 = l.getD (n + j) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem step_mi (hc : CsOk c S b) (htl : tab.length = T * 2 ^ b)
    (hxb : ∀ y ∈ xb, y < 2 ^ 8) {i : ℕ} (hi : i < T) :
    stepF c (mi S b T tab xb i) = mi S b T tab xb (i + 1) := by
  have hpos : 0 < 2 ^ b := by positivity
  have hs : S % 2 ^ b < 2 ^ b := Nat.mod_lt _ hpos
  set XB := xb.flatMap (Component.bitsBE 8)
  set TB := tab.flatMap (Component.bitsBE b)
  set N := b * 2 ^ b
  -- the Horner rounds
  have h1 := horner_iter c hs hc.sb (XB.drop (8 * i)) (mi S b T tab xb i) rfl rfl 8 le_rfl
  -- the address
  set m1 := ustep (hornerS b (S % 2 ^ b) (XB.drop (8 * i)) (mi S b T tab xb i) 8)
  have hu1 : m1.u = Component.bitsBE b (uf S b tab xb i) := by
    simp only [m1, ustep, hornerS, mi, XB, xb_take xb hxb i]
    rw [add_bitsBE, bitsBE_congr]
    rw [Nat.add_mod, Nat.mod_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]
    simp only [uf, Nat.mod_mod]
  have h3 := oU_full m1 (b := b) (by rw [hu1]; simp)
  set m2 := { m1 with uo := (m1.uo ++ m1.u).drop b }
  -- the scan
  set slice := TB.drop (i * N)
  have huv : uf S b tab xb i < 2 ^ b := Nat.mod_lt _ hpos
  have hTB : TB.length = T * 2 ^ b * b := by rw [length_flatMap_bitsBE, htl]
  have hblk : N ≤ slice.length := by
    simp only [slice, List.length_drop, hTB, N]
    have : (i + 1) * (b * 2 ^ b) ≤ T * 2 ^ b * b := by
      rw [show T * 2 ^ b * b = T * (b * 2 ^ b) by ring]
      exact Nat.mul_le_mul_right _ hi
    rw [Nat.add_mul, one_mul] at this
    omega
  have hu2 : m2.u = Component.bitsBE b (uf S b tab xb i) := hu1
  have h4 : (sstep c)^[c.nb.length] m2 = scanS b (uf S b tab xb i) slice m2 N := by
    rw [hc.nb, ← scan_iter c hc.ob slice m2 hu2 huv hblk N le_rfl,
      scanS_zero slice m2 (by simp [m2, m1, ustep, hornerS, mi, slice, TB, N])
        (by simp [m2, m1, ustep, hornerS, mi]) (by simp [m2, m1, ustep, hornerS, mi])]
  have hz2 : m2.z.length = b := by simp [m2, m1, ustep, hornerS, mi]
  -- the entry
  have hent : (slice.drop (uf S b tab xb i * b)).take b = Component.bitsBE b (zf S b tab xb (i + 1)) := by
    have hl : uf S b tab xb i < (tab.drop (i * 2 ^ b)).length := by
      rw [List.length_drop, htl]
      have : (i + 1) * 2 ^ b ≤ T * 2 ^ b := Nat.mul_le_mul_right _ hi
      rw [Nat.add_mul, one_mul] at this
      omega
    simp only [slice, TB, N]
    rw [show i * (b * 2 ^ b) = i * 2 ^ b * b by ring, drop_flatMap_bitsBE,
      take_drop_flatMap_bitsBE b _ _ hl, getD_drop', zf, bpStates, bitsBE_mod']
  have h5 := oZ_full (scanS b (uf S b tab xb i) slice m2 N) (b := b)
    (by
      have : uf S b tab xb i * b + b ≤ N := by
        simp only [N]; rw [mul_comm b (2 ^ b)]; nlinarith
      rw [scanS_end slice m2 hz2 huv]; simp; omega)
  simp only [stepF]
  rw [h1, hc.ub, h3, h4, h5, scanS_end slice m2 hz2 huv]
  ext1
  · simp [mi, slice, TB, N, List.drop_drop]; ring_nf
  · simp [mi, m2, m1, ustep, hornerS, XB, List.drop_drop]; ring_nf
  · simp [mi, hent]
  · simp [mi, m2, m1, ustep, hornerS]
  · rfl
  · simp [mi]
  · simp [mi]
  · simp only [m2, hu1]; simp [m1, ustep, hornerS, mi, uoF_succ S b T tab xb hi]
  · simp only [hent]; simp [m2, m1, ustep, hornerS, mi, zoF_succ S b T tab xb hi]

theorem steps_mi (hc : CsOk c S b) (htl : tab.length = T * 2 ^ b)
    (hxb : ∀ y ∈ xb, y < 2 ^ 8) : ∀ i ≤ T, (stepF c)^[i] (mi S b T tab xb 0) = mi S b T tab xb i
  | 0, _ => rfl
  | i + 1, hi => by
    rw [Function.iterate_succ_apply', steps_mi hc htl hxb i (by omega),
      step_mi c S b T tab xb hc htl hxb (by omega)]

end Steps

end BPRunTM

end AdvancedCryptography.ExpLUT.Red

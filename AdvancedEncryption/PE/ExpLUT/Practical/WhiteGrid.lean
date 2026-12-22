import PE.ExpLUT.Practical.PracticalTables

/-! An integer lower sum for the white-grid sampler. The first six bins
suffice. Each bin is split into 64 equal offset intervals. Only the
upper twelve bits of the raw exponent are retained, charging every
optional multiplication on the lower 58 bits. -/

namespace AdvancedEncryption.ExpLUT.Practical.FinitePE.WhiteGrid
open BlockSampler BlockSampler.IntegerTable ConcreteTV
open scoped ENNReal
noncomputable section
set_option maxRecDepth 40000
set_option maxHeartbeats 800000

private abbrev A := seedParams factors
private abbrev B := (table A smallInitialized.seed).bins
private abbrev W := B.weights
private abbrev chunk : ℕ := 2^42

private def fold (a : ℕ) (v : ℕ) (i : Fin 70) :=
  if i.val < 58 then v * (factors i).val / unit else
    if a.testBit (i.val - 58) then v * (factors i).val / unit else v

private def applyBit (a i f v : ℕ) :=
  if a.testBit i then v * f / unit else v

private def floorMass (a : ℕ) :=
  applyBit a 11 0x000000000003908c (
    applyBit a 10 0x000001e355bbaee8 (
    applyBit a 9 0x0015fc21041027ac (
    applyBit a 8 0x04b0556e084f3d1d (
    applyBit a 7 0x22a555477f03973f (
    applyBit a 6 0x5e2d58d8b3bcdf1a (
    applyBit a 5 0x9b4597e37cb04ff3 (
    applyBit a 4 0xc75f7cf564105743 (
    applyBit a 3 0xe1eb51276c110c3c (
    applyBit a 2 0xf07d5fde38151e72 (
    applyBit a 1 0xf81fab5445aebc8a (
    applyBit a 0 0xfc07f55ff77d2493 (18160753814917686387))))))))))))

private theorem floor_eq (a : ℕ) :
    floorMass a = (List.finRange 70).foldl (fold a) (unit - 1) := by
  have hl : ∀ i ∈ (List.finRange 70).take 58, i.val < 58 := by decide +kernel
  have he (xs : List (Fin 70)) (h : ∀ i ∈ xs, i.val < 58) (v : ℕ) :
      xs.foldl (fold a) v =
        xs.foldl (fun y i => y * (factors i).val / unit) v := by
    induction xs generalizing v with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.foldl_cons, fold, h i List.mem_cons_self, ↓reduceIte]
      exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _
  have hu : (List.finRange 70).drop 58 = [58,59,60,61,62,63,64,65,66,67,68,69] := by
    decide +kernel
  have hv : ((List.finRange 70).take 58).foldl
      (fun y i => y * (factors i).val / unit) (unit-1) = 18160753814917686387 := by
    decide +kernel
  rw [← List.take_append_drop 58 (List.finRange 70), List.foldl_append, he _ hl, hv, hu]
  rfl

private def accum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => accum f n + f n

private def check (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && check f n

private theorem checked {f : ℕ → Bool} {n : ℕ} (h : check f n) {i : ℕ} (hi : i < n) :
    f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [check, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
    · exact h.1
    · exact ih h.2 hl

private def binSum := accum fun n => bin A n
private def start : ℕ → ℕ
  | 0 => 0
  | 1 => 5260535921817061012
  | 2 => 10521071843634122023
  | 3 => 13711748166735830240
  | 4 => 16902424489837527120
  | 5 => 17614360608793014511
  | _ => 18326296727748496844

private def mass : ℕ → ℕ
  | 0 | 1 => 18446744073709551615
  | 2 => 11188515852577165298
  | 3 => 11188515852577125548
  | 4 => 2496495334008788798
  | _ => 2496495334008771060
private def ranks (i : ℕ) := start (i+1) - start i
private def lower (i j : ℕ) := floorMass ((i / 2 * 64 + j + 1)^2 / 128)
private def coins (i j : ℕ) := min unit (lower i j * unit / mass i)
private def volume (k : ℕ) := ranks (k/64) * (2^58 * coins (k/64) (k%64))

private theorem monoCheck :
    check (fun i => decide (floorMass (i+1) ≤ floorMass i)) 288 := by
  decide +kernel

private theorem totalCheck : binSum 49 = 64685874591157678614 := by
  decide +kernel

private theorem rankCheck :
    check (fun i => decide (start (i+1) ≤ unit ∧
      binSum i ≤ start i * 64685874591157678614 / unit ∧
      (start (i+1)-1) * 64685874591157678614 / unit < binSum (i+1) ∧
      0 < mass i ∧ mass i = bin A i)) 6 := by
  decide +kernel

private theorem sumCheck : 7 * unit^3 ≤ 10 * accum volume 384 := by
  decide +kernel

private theorem floor_le {i j : ℕ} (h : i ≤ j) (hj : j ≤ 288) :
    floorMass j ≤ floorMass i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    exact (of_decide_eq_true (checked monoCheck (show n < 288 by omega))).trans
      (ih (by omega))

private theorem worst (a : ℕ) (xs : List (Fin 70)) (v w : ℕ) (h : v ≤ w) :
    xs.foldl (fold (a / 2^58)) v ≤
      xs.foldl (fun y i => if a.testBit i.val then y * (factors i).val / unit else y) w := by
  induction xs generalizing v w with
  | nil => exact h
  | cons i xs ih =>
    apply ih
    dsimp only [fold]
    have hm := Nat.div_le_div_right (c := unit) (Nat.mul_le_mul_right (factors i).val h)
    by_cases hl : i.val < 58
    · rw [ite_eq_left hl]
      split
      · exact hm
      · apply Nat.div_le_of_le_mul
        rw [Nat.mul_comm unit]
        exact Nat.mul_le_mul h (factors i).isLt.le
    · rw [ite_eq_right hl, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]
      split
      · exact hm
      · exact h

private theorem lower_le {i j : ℕ} (hi : i < 6) (hj : j < 64) (z : ℤ)
    (hz : z.natAbs ≤ (i/2 * 64 + j + 1) * chunk) :
    lower i j ≤ weight A z := by
  let n := i/2 * 64 + j + 1
  have hn : n ≤ 192 := by unfold n; omega
  let t := (z * (unit : ℤ) - A.center).natAbs * (unit^2 / A.sigma) / unit
  have ht : t ≤ n * 2^58 := by
    have he : t = z.natAbs * 65536 := by
      change (z * (unit : ℤ) - 0).natAbs * 65536 / unit = _
      rw [sub_zero, Int.natAbs_mul, Int.natAbs_natCast, Nat.mul_right_comm,
        Nat.mul_div_cancel _ (by decide : 0 < unit)]
    rw [he]
    change z.natAbs ≤ n * 4398046511104 at hz
    omega
  have hs : n^2 ≤ 192^2 := Nat.pow_le_pow_left hn _
  have ha : t*t / unit / 2 / 2^58 ≤ n^2 / 128 := by
    have h := Nat.mul_le_mul ht ht
    rw [← sq, ← sq, mul_pow] at h
    rw [← sq]
    unfold unit
    omega
  unfold weight
  dsimp only
  rw [ite_eq_right (show ¬ t ≥ 10 * unit by unfold unit; omega)]
  refine (floor_le ha (by omega)).trans ?_
  rw [floor_eq]
  exact worst _ _ _ _ le_rfl

private theorem cumulative (n : ℕ) (hn : n ≤ 49) : W.cumulative n = binSum n := by
  induction n with
  | zero =>
    change W.cumulative (0:ℤ) = 0
    refine Finset.sum_eq_zero fun i hi => ite_eq_right ?_
    have hl := (Finset.mem_Icc.mp hi).1
    change (24:ℤ) - 24 ≤ i at hl
    omega
  | succ n ih =>
    rw [Nat.cast_succ, W.cumulative_succ, ih (by omega)]
    · rfl
    · apply Finset.mem_Icc.mpr
      change (24:ℤ) - 24 ≤ n ∧ (n:ℤ) ≤ 24 + 24
      omega

private theorem total : W.total = binSum 49 := by
  rw [← cumulative 49 le_rfl]
  refine Finset.sum_congr rfl fun i hi => (ite_eq_left ?_).symm
  have hh := (Finset.mem_Icc.mp hi).2
  change i ≤ (24:ℤ) + 24 at hh
  omega

private theorem rankFacts {i : ℕ} (hi : i < 6) :
    start (i+1) ≤ unit ∧ binSum i ≤ start i * 64685874591157678614 / unit ∧
      (start (i+1)-1) * 64685874591157678614 / unit < binSum (i+1) ∧ 0 < mass i ∧ mass i = bin A i :=
  of_decide_eq_true (checked rankCheck hi)

private def first {i : ℕ} (hi : i < 6) (r : Fin (ranks i)) : Fin (2^64) :=
  ⟨start i + r.val, by
    have h := r.isLt
    unfold ranks at h
    have hu := (rankFacts hi).1
    unfold unit at hu
    omega⟩

private theorem select {i : ℕ} (hi : i < 6) (r : Fin (ranks i)) :
    W.findBin 64 (first hi r) = i := by
  rw [W.findBin_eq]
  have hr := r.isLt
  unfold ranks at hr
  have hm : (i:ℤ) ∈ Finset.Icc ((half A:ℤ) - half A) ((half A:ℤ) + half A) := by
    apply Finset.mem_Icc.mpr
    change (24:ℤ) - 24 ≤ i ∧ (i:ℤ) ≤ 24 + 24
    omega
  rw [W.lookup_rank _ _ _ hm, total, totalCheck, cumulative i (by omega), ← Nat.cast_succ,
    cumulative (i+1) (by omega)]
  obtain ⟨_,hl,hu,_⟩ := rankFacts hi
  constructor
  · exact hl.trans (Nat.div_le_div_right (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)))
  · exact lt_of_le_of_lt (Nat.div_le_div_right (Nat.mul_le_mul_right _ (by
      change start i + r.val ≤ start (i+1)-1
      omega))) hu


set_option maxRecDepth 800
private abbrev Triple := CDT.Block.Coins 64
private def group {n : ℕ} (C : CDT.Block.Config n) (u : Triple) : ℕ :=
  (C.weights.findBin 64 u.1).toNat * 64 + u.2.1.val % 2^48 / chunk

private def offset {j : ℕ} (hj : j < 64) (s : Fin (2^58)) : Fin (2^64) :=
  ⟨s.val / chunk * 2^48 + j * chunk + s.val % chunk, by
    unfold chunk
    omega⟩

private theorem offset_eq {j : ℕ} (hj : j < 64) (s : Fin (2^58)) :
    (offset hj s).val % 2^48 = j * chunk + s.val % chunk := by
  unfold offset chunk
  dsimp
  omega

private theorem offset_inj {j : ℕ} (hj : j < 64) : Function.Injective (offset hj) := by
  intro s t h
  have hh := congrArg Fin.val h
  simp only [offset, chunk] at hh
  apply Fin.ext
  omega

private theorem first_inj {i : ℕ} (hi : i < 6) : Function.Injective (first hi) := by
  intro r s he
  have h := congrArg Fin.val he
  change start i + r.val = start i + s.val at h
  exact Fin.ext (Nat.add_left_cancel h)

private theorem coins_le (i j : ℕ) : coins i j ≤ 2^64 := min_le_left unit _

private def embed {i j : ℕ} (hi : i < 6) (hj : j < 64) :
    Fin (ranks i) × Fin (2^58) × Fin (coins i j) → Triple :=
  Prod.map (first hi) (Prod.map (offset hj) (Fin.castLE (coins_le i j)))

private theorem attempt_ok {n : ℕ} (C : CDT.Block.Config n) (a b : Fin (2^64))
    (v : ℕ) (hv : v < 2^64) (i : ℤ) (hs : C.shift = 48) (hb : C.base = 0) (hi : C.weights.findBin 64 a = i)
    (ha : let d := i / 2 * (↑(2^48 : ℕ) : ℤ) + ↑(b.val % 2^48 : ℕ)
          C.weights.w i * v / 2^64 <
            C.mass (if i % 2 = 0 then 0 - d else 0 + 1 + d)) :
    none ≠ CDT.Block.attempt C 64 (a,b,⟨v,hv⟩) := by
  unfold CDT.Block.attempt
  dsimp only
  rw [hi, hs, hb]
  rw [ite_eq_left (Or.inr ha)]
  simp

private theorem accepts_coin {i j : ℕ} (hi : i < 6) (hj : j < 64)
    (s : Fin (2^58)) (c : Fin (coins i j)) :
    let d := (i:ℤ) / 2 * (↑(2^48 : ℕ) : ℤ) + ↑((offset hj s).val % 2^48 : ℕ)
    W.w i * c.val / 2^64 < B.mass (if (i:ℤ) % 2 = 0 then 0 - d else 0 + 1 + d) := by
  have hoff := offset_eq hj s
  let off : ℤ := (i:ℤ) / 2 * (↑(2^48 : ℕ) : ℤ) + ↑((offset hj s).val % 2^48 : ℕ)
  let z := if (i:ℤ) % 2 = 0 then 0 - off else 0 + 1 + off
  have hz : z.natAbs ≤ (i/2 * 64 + j + 1) * chunk := by
    unfold z off
    rw [hoff]
    unfold chunk
    split <;> omega
  have hm := (rankFacts hi).2.2.2.1
  have he := (rankFacts hi).2.2.2.2
  have hc : c.val < lower i j * unit / mass i := c.isLt.trans_le (min_le_right _ _)
  have hc' : mass i * c.val < lower i j * unit := by
    rw [mul_comm]
    exact (Nat.mul_lt_mul_of_pos_right hc hm).trans_le (Nat.div_mul_le_self _ _)
  have ha : W.w i * c.val / 2^64 < B.mass z := by
    change bin A i * c.val / unit < weight A z
    rw [← he, Nat.div_lt_iff_lt_mul (by decide : 0 < unit)]
    exact hc'.trans_le (Nat.mul_le_mul_right _ (lower_le hi hj z hz))
  exact ha

private theorem injective {i j : ℕ} (hi : i < 6) (hj : j < 64) :
    Function.Injective (embed hi hj) := by
  exact (first_inj hi).prodMap ((offset_inj hj).prodMap (Fin.castLE_injective (coins_le i j)))

private theorem cardinal {X Y : Type} [Fintype X] [Fintype Y]
    (f : X → Y) (hf : Function.Injective f) (p : Y → Prop) [DecidablePred p]
    (g : Y → ℕ) (k : ℕ) (hp : ∀ x, ¬p (f x)) (hg : ∀ x, g (f x) = k) :
    Fintype.card X ≤ ((Finset.univ.filter fun y => ¬p y).filter fun y => g y = k).card := by
  rw [← Finset.card_univ]
  apply Finset.card_le_card_of_injOn f _ hf.injOn
  exact fun x _ => Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hp x⟩, hg x⟩

private theorem bound {Y : Type} [Fintype Y] (p : Y → Prop) [DecidablePred p]
    (g : Y → ℕ) (hcard : Fintype.card Y = unit^3)
    (h : ∀ i j, i < 6 → j < 64 → ranks i * (2^58 * coins i j) ≤
      ((Finset.univ.filter fun y => ¬p y).filter fun y => g y = i*64+j).card) :
    ((Finset.univ.filter p).card : ℝ≥0∞) / Fintype.card Y ≤ ENNReal.ofReal (3/10) := by
  let good := Finset.univ.filter fun y => ¬p y
  have ha (n : ℕ) : accum volume n = ∑ i ∈ Finset.range n, volume i := by
    induction n <;> simp_all [accum, Finset.sum_range_succ]
  have count : 7 * unit^3 ≤ 10 * good.card := by
    refine sumCheck.trans (Nat.mul_le_mul_left _ ?_)
    rw [ha]
    refine le_trans ?_ ((Finset.sum_card_fiberwise_eq_card_filter good (Finset.range 384)
      g).le.trans (Finset.card_filter_le _ _))
    refine Finset.sum_le_sum fun k hk => ?_
    have := Finset.mem_range.mp hk
    have e := h (k/64) (k%64) (by omega) (by omega)
    rw [show k/64*64+k%64=k by omega] at e
    exact e
  have ht : (Finset.univ.filter p).card + good.card = unit^3 :=
    (Finset.card_filter_add_card_filter_not p).trans (Finset.card_univ.trans hcard)
  have hb : (Finset.univ.filter p).card * 10 ≤ 3 * unit^3 := by omega
  rw [hcard, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_div_of_pos (by unfold unit; positivity)]
  apply ENNReal.ofReal_le_ofReal
  rw [div_le_div_iff₀ (by unfold unit; positivity) (by norm_num)]
  exact_mod_cast hb

section
attribute [local irreducible] coins ranks embed
variable {n : ℕ} (C : CDT.Block.Config n)
    (hs : C.shift = 48) (hb : C.base = 0)
    (hr : ∀ {i : ℕ} (hi : i < 6) (r : Fin (ranks i)), C.weights.findBin 64 (first hi r) = i)
    (hc : ∀ {i j : ℕ}, i < 6 → ∀ (hj : j < 64) (s : Fin (2^58)) (c : Fin (coins i j)),
      let d := (i:ℤ) / 2 * (↑(2^48 : ℕ) : ℤ) + ↑((offset hj s).val % 2^48 : ℕ)
      C.weights.w i * c.val / 2^64 < C.mass (if (i:ℤ) % 2 = 0 then 0 - d else 0 + 1 + d))

include hs hb hr hc in
private theorem good {i j : ℕ} (hi : i < 6) (hj : j < 64)
    (x : Fin (ranks i) × Fin (2^58) × Fin (coins i j)) :
    none ≠ CDT.Block.attempt C 64 (embed hi hj x) := by
  simp only [embed, Prod.map, Fin.castLE]
  exact attempt_ok C (first hi x.1) (offset hj x.2.1) x.2.2.val
    (x.2.2.isLt.trans_le (coins_le i j)) i hs hb (hr hi x.1) (hc hi hj x.2.1 x.2.2)

include hr in
private theorem place {i j : ℕ} (hi : i < 6) (hj : j < 64)
    (x : Fin (ranks i) × Fin (2^58) × Fin (coins i j)) :
    group C (embed hi hj x) = i*64+j := by
  simp only [embed, Prod.map, group]
  change (C.weights.findBin 64 (first hi x.1)).toNat * 64 +
    (offset hj x.2.1).val % 2^48 / chunk = _
  rw [hr hi, Int.toNat_natCast, offset_eq]
  unfold chunk
  omega

include hs hb hr hc in
private theorem card_bound {i j : ℕ} (hi : i < 6) (hj : j < 64) :
    ranks i * (2^58 * coins i j) ≤
      ((Finset.univ.filter fun u => ¬none = CDT.Block.attempt C 64 u).filter
        fun u => group C u = i*64+j).card := by
  have hcard := cardinal (embed hi hj) (injective hi hj) (fun u => none = CDT.Block.attempt C 64 u)
    (group C) (i*64+j) (good C hs hb hr hc hi hj) (place C hr hi hj)
  simpa only [Fintype.card_prod, Fintype.card_fin] using hcard

include hs hb hr hc in
private theorem certify :
    CDT.Block.count C 64 none ≤ ENNReal.ofReal (3/10) := by
  refine bound (fun u : Triple => none = CDT.Block.attempt C 64 u) (group C) ?_ ?_
  · simp only [Triple, CDT.Block.Coins, Fintype.card_prod, Fintype.card_fin, unit]
    ring
  · exact fun _ _ hi hj => card_bound C hs hb hr hc hi hj

end

/-- The rejection bound for the actual three-word experiment. -/
theorem rejection : rate (table (seedParams factors) smallInitialized.seed) ≤
    ENNReal.ofReal (3/10) :=
  certify B (by decide +kernel) rfl select accepts_coin

end
end AdvancedEncryption.ExpLUT.Practical.FinitePE.WhiteGrid

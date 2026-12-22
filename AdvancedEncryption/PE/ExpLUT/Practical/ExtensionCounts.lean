import PE.ExpLUT.Practical.PracticalTables
import PE.ExpLUT.Practical.BlockMass

/-! Integer enclosures and exact word counts for extension coefficients. -/
namespace AdvancedEncryption.ExpLUT.Practical.Extension
noncomputable section
set_option maxRecDepth 60000
set_option maxHeartbeats 2400000

section

def unit : ℕ := 2^64

abbrev factors := FinitePE.factors

structure Profile where
  raw : ℕ
  step : ℕ
  cutoff : ℕ

def short : Profile := ⟨29814748342853529690065511, 2^20, 10505694⟩
def long : Profile := ⟨7407401606510736398779222676, 2^28, 2610114297⟩

def bitStep (a v : ℕ) (i : Fin 70) :=
  if a.testBit i.val then v * (factors i).val / unit else v

/-- Q64.64 distance multiplied by the integer reciprocal, at center zero. -/
def mass (t : ℕ) :=
  if t ≥ 10*unit then 0 else
    (List.finRange 70).foldl (bitStep (t*t/unit/2)) (unit-1)

def accum (f : ℕ → ℕ) : ℕ → ℕ
  | 0 => 0
  | n+1 => accum f n + f n

def Profile.inv (p : Profile) := unit^2 / p.raw
def Profile.start (p : Profile) (i : ℕ) := i / 2 * p.step + i % 2
def Profile.env (p : Profile) (i : ℕ) := mass (p.start i * p.inv)
def Profile.total (p : Profile) := accum p.env 48
def Profile.cut (p : Profile) (i : ℕ) :=
  (accum p.env i * unit + (p.total - 1)) / p.total
def Profile.ranks (p : Profile) (i : ℕ) := p.cut (i+1) - p.cut i

def threshold (w m : ℕ) :=
  if w = 0 then (if m = 0 then 0 else unit) else min unit ((m*unit + (w-1))/w)

/-- Number of triples in the 48 wide bins that are accepted and satisfy
the predicate on absolute value. Offset words are reduced modulo the step. -/
def volume (p : Profile) (f : ℕ → Bool) :=
  ∑ i ∈ Finset.range 48, p.ranks i * (unit / p.step) *
    ∑ d ∈ Finset.range p.step,
      let z := p.start i + d
      if f z then threshold (p.env i) (mass (z*p.inv)) else 0

def inside (p : Profile) := volume p (fun z => decide (z ≤ p.cutoff))
def outside (p : Profile) := volume p (fun z => decide (p.cutoff < z))

/-- Enclosures in the original integer units of the random triples. -/
def VolumeBounds : Prop :=
  7*unit^3 ≤ 10*inside short ∧ 10000000000*outside short ≤ unit^3 ∧
  7*unit^3 ≤ 10*inside long ∧ 10000000000*outside long ≤ unit^3 ∧
  unit^3 ≤ 22000000000*outside long

private def check (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && check f n

private theorem checked {f : ℕ → Bool} {n i : ℕ}
    (h : check f n) (hi : i < n) : f i := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [check, Bool.and_eq_true] at h
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl | hl
    · exact h.1
    · exact ih h.2 hl

private def envelope (hi : Bool) (a v : ℕ) (i : Fin 70) :=
  if i.val < 61 then
    if hi then v else v * (factors i).val / unit
  else if a.testBit (i.val - 61) then v * (factors i).val / unit else v

private def applyBit (a i f v : ℕ) :=
  if a.testBit i then v * f / unit else v

private def coarse (hi : Bool) (a : ℕ) :=
  applyBit a 8 0x000000000003908c (
  applyBit a 7 0x000001e355bbaee8 (
  applyBit a 6 0x0015fc21041027ac (
  applyBit a 5 0x04b0556e084f3d1d (
  applyBit a 4 0x22a555477f03973f (
  applyBit a 3 0x5e2d58d8b3bcdf1a (
  applyBit a 2 0x9b4597e37cb04ff3 (
  applyBit a 1 0xc75f7cf564105743 (
  applyBit a 0 0xe1eb51276c110c3c (if hi then unit-1 else 16279194507819420700)))))))))

private theorem coarse_eq (hi : Bool) (a : ℕ) :
    coarse hi a = (List.finRange 70).foldl (envelope hi a) (unit-1) := by
  have hl : ∀ i ∈ (List.finRange 70).take 61, i.val < 61 := by decide +kernel
  have he (xs : List (Fin 70)) (h : ∀ i ∈ xs, i.val < 61) (v : ℕ) :
      xs.foldl (envelope hi a) v =
      xs.foldl (fun y i => if hi then y else y * (factors i).val / unit) v := by
    induction xs generalizing v with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.foldl_cons, envelope, h i List.mem_cons_self, ↓reduceIte]
      exact ih (fun j hj => h j (List.mem_cons_of_mem _ hj)) _
  have hu : (List.finRange 70).drop 61 = [61,62,63,64,65,66,67,68,69] := by decide +kernel
  have hv : ((List.finRange 70).take 61).foldl
      (fun y i => if hi then y else y * (factors i).val / unit) (unit-1) =
      (if hi then unit-1 else 16279194507819420700) := by cases hi <;> decide +kernel
  rw [← List.take_append_drop 61 (List.finRange 70), List.foldl_append, he _ hl, hv, hu]
  rfl

private theorem sand (a : ℕ) (xs : List (Fin 70)) (v w z : ℕ) (h : v ≤ w) (g : w ≤ z) :
    xs.foldl (envelope false (a / 2^61)) v ≤ xs.foldl (bitStep a) w ∧
    xs.foldl (bitStep a) w ≤ xs.foldl (envelope true (a / 2^61)) z := by
  induction xs generalizing v w z with
  | nil => exact ⟨h,g⟩
  | cons i xs ih =>
    apply ih
    · have hm := Nat.div_le_div_right (c := unit) (Nat.mul_le_mul_right (factors i).val h)
      unfold envelope bitStep
      by_cases hl : i.val < 61
      · simp only [hl, ↓reduceIte, Bool.false_eq_true]
        split
        · exact hm
        · apply Nat.div_le_of_le_mul
          rw [Nat.mul_comm unit]
          exact Nat.mul_le_mul h (factors i).isLt.le
      · rw [ite_eq_right hl, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]
        split <;> assumption
    · have hm := Nat.div_le_div_right (c := unit) (Nat.mul_le_mul_right (factors i).val g)
      unfold envelope bitStep
      by_cases hl : i.val < 61
      · simp only [hl, ↓reduceIte]
        split
        · apply Nat.div_le_of_le_mul
          rw [Nat.mul_comm unit]
          exact Nat.mul_le_mul g (factors i).isLt.le
        · exact g
      · rw [ite_eq_right hl, Nat.testBit_div_two_pow, Nat.sub_add_cancel (by omega)]
        split <;> assumption

private theorem monoCheck (hi : Bool) :
    check (fun i => decide (coarse hi (i+1) ≤ coarse hi i)) 400 := by
  cases hi <;> decide +kernel

private theorem coarse_mono (hi : Bool) {i j : ℕ} (h : i ≤ j) (hj : j ≤ 400) :
    coarse hi j ≤ coarse hi i := by
  induction j, h using Nat.le_induction with
  | base => exact le_rfl
  | succ n _ ih =>
    exact (of_decide_eq_true (checked (monoCheck hi) (show n < 400 by omega))).trans
      (ih (by omega))

private def approx (hi : Bool) (t : ℕ) :=
  if t ≥ 10*unit then 0 else coarse hi (t*t/unit/2/2^61)

private theorem approx_mono (hi : Bool) {t u : ℕ} (h : t ≤ u) :
    approx hi u ≤ approx hi t := by
  unfold approx
  split
  · exact Nat.zero_le _
  · rename_i hu
    rw [ite_eq_right (by omega : ¬t ≥ 10*unit)]
    apply coarse_mono hi
    · exact Nat.div_le_div_right (Nat.div_le_div_right (Nat.div_le_div_right
        (Nat.mul_le_mul h h)))
    · have g := Nat.mul_le_mul (le_of_not_ge hu) (le_of_not_ge hu)
      exact (Nat.div_le_div_right (c:=2^61) (Nat.div_le_div_right (c:=2)
        (Nat.div_le_div_right (c:=unit) g))).trans (by decide)

private theorem bracket (t : ℕ) :
    approx false t ≤ mass t ∧ mass t ≤ approx true t := by
  unfold approx mass
  split
  · exact ⟨le_rfl,le_rfl⟩
  · rw [coarse_eq, coarse_eq]
    exact sand _ _ _ _ _ le_rfl le_rfl

private theorem threshold_mono (w : ℕ) {m n : ℕ} (h : m ≤ n) :
    threshold w m ≤ threshold w n := by
  unfold threshold
  split
  · split_ifs <;> omega
  · exact min_le_min le_rfl (Nat.div_le_div_right
      (Nat.add_le_add_right (Nat.mul_le_mul_right unit h) _))

private theorem accum_le {n : ℕ} {f g : ℕ → ℕ}
    (h : ∀ i < n, f i ≤ g i) : accum f n ≤ accum g n := by
  induction n with
  | zero => exact le_rfl
  | succ n ih =>
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

private theorem acc_sum (f : ℕ → ℕ) (n : ℕ) :
    ∑ i ∈ Finset.range n, f i = accum f n := by
  induction n with
  | zero => simp [accum]
  | succ n ih => rw [Finset.sum_range_succ, ih, accum]

private theorem chunk_sum (f : ℕ → ℕ) (n c : ℕ) :
    ∑ d ∈ Finset.range (n*c), f d =
      accum (fun j => ∑ d ∈ Finset.range c, f (j*c + d)) n := by
  induction n with
  | zero => simp [accum]
  | succ n ih => rw [Nat.succ_mul, Finset.sum_range_add, ih, accum]

private def lower (p : Profile) (tail : Bool) (i j : ℕ) :=
  let c := p.step / 16
  let x := p.start i + j*c
  let y := x + (c-1)
  if (if tail then decide (p.cutoff < x) else decide (y ≤ p.cutoff)) then
    c * threshold (p.env i) (approx false (y*p.inv))
  else 0

private def upper (p : Profile) (i j : ℕ) :=
  let c := p.step / 16
  let x := p.start i + j*c
  let y := x + (c-1)
  if p.cutoff < y then c * threshold (p.env i) (approx true (x*p.inv)) else 0

private def estimate (p : Profile) (bound : ℕ → ℕ → ℕ) :=
  accum (fun i => p.ranks i * (unit / p.step) * accum (bound i) 16) 48

private theorem replicate (n a : ℕ) : n * a = ∑ _ ∈ Finset.range n, a := by simp

private theorem low (p : Profile) (hp : p.step = 16 * (p.step/16)) (tail : Bool) :
    estimate p (lower p tail) ≤ (if tail then outside p else inside p) := by
  let f := fun z => if tail then decide (p.cutoff < z) else decide (z ≤ p.cutoff)
  have hv : (if tail then outside p else inside p) = volume p f := by cases tail <;> rfl
  rw [hv, volume, acc_sum]
  apply accum_le
  intro i _
  apply Nat.mul_le_mul_left
  conv_rhs => enter [1,1]; rw [hp]
  rw [chunk_sum]
  apply accum_le
  intro j _
  dsimp only [lower]
  by_cases h : (if tail then decide (p.cutoff < p.start i + j*(p.step/16))
                       else decide (p.start i + j*(p.step/16) + ((p.step/16)-1) ≤ p.cutoff)) = true
  · rw [ite_eq_left h, replicate (p.step/16)]
    apply Finset.sum_le_sum
    intro d hd
    have hd' := Finset.mem_range.mp hd
    have b : p.start i + (j*(p.step/16) + d) ≤ p.start i + j*(p.step/16) + ((p.step/16)-1) := by omega
    have a : f (p.start i + (j*(p.step/16) + d)) = true := by
      cases tail <;> simp [f] at h ⊢ <;> omega
    rw [ite_eq_left a]
    exact threshold_mono _ ((approx_mono _ (Nat.mul_le_mul_right _ b)).trans (bracket _).1)
  · rw [ite_eq_right h]
    exact Nat.zero_le _

private theorem high (p : Profile) (hp : p.step = 16 * (p.step/16)) :
    outside p ≤ estimate p (upper p) := by
  rw [outside, volume, acc_sum]
  apply accum_le
  intro i _
  apply Nat.mul_le_mul_left
  conv_lhs => enter [1,1]; rw [hp]
  rw [chunk_sum]
  apply accum_le
  intro j _
  dsimp only [upper]
  by_cases h : p.cutoff < p.start i + j*(p.step/16) + ((p.step/16)-1)
  · rw [ite_eq_left h, replicate (p.step/16)]
    apply Finset.sum_le_sum
    intro d _
    split
    · have b : p.start i + j*(p.step/16) ≤ p.start i + (j*(p.step/16) + d) := by omega
      exact threshold_mono _ ((bracket _).2.trans (approx_mono _ (Nat.mul_le_mul_right _ b)))
    · exact Nat.zero_le _
  · rw [ite_eq_right h]
    apply le_of_eq
    apply Finset.sum_eq_zero
    intro d hd
    have hd' := Finset.mem_range.mp hd
    exact ite_eq_right (by simp; omega)

private theorem numeric :
    7*unit^3 ≤ 10*estimate short (lower short false) ∧
    10000000000*estimate short (upper short) ≤ unit^3 ∧
    7*unit^3 ≤ 10*estimate long (lower long false) ∧
    10000000000*estimate long (upper long) ≤ unit^3 ∧
    unit^3 ≤ 22000000000*estimate long (lower long true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> decide +kernel

theorem volume_bounds : VolumeBounds := by
  obtain ⟨a,b,c,d,e⟩ := numeric
  exact ⟨a.trans (Nat.mul_le_mul_left 10 (low short (by decide) false)),
    (Nat.mul_le_mul_left _ (high short (by decide))).trans b,
    c.trans (Nat.mul_le_mul_left 10 (low long (by decide) false)),
    (Nat.mul_le_mul_left _ (high long (by decide))).trans d,
    e.trans (Nat.mul_le_mul_left _ (low long (by decide) true))⟩

end

section

abbrev Word := Fin unit
abbrev Triple := Word × Word × Word

/-- The first bin whose right cut exceeds the rank word, bounded by n. -/
def locate (p : Profile) (u : Word) : ℕ → ℕ
  | 0 => 0
  | i+1 => if u.val < p.cut (i+1) then locate p u i else i+1

def signedPoint (p : Profile) (i d : ℕ) : ℤ :=
  let z : ℤ := (p.start i + d : ℕ)
  if i % 2 = 0 then -z else z

def attempt (p : Profile) (t : Triple) : Option ℤ :=
  let i := locate p t.1 47
  let d := t.2.1.val % p.step
  let z := signedPoint p i d
  if p.env i * t.2.2.val / unit < mass (z.natAbs*p.inv) then some z else none

def hits (p : Profile) (f : ℕ → Bool) (t : Triple) : Bool :=
  (attempt p t).any fun z => f z.natAbs

/-- The rank lookup and the acceptance comparison count every triple exactly once. -/
def TripleCounts : Prop :=
  ∀ p, p = short ∨ p = long →
    (∀ u : Word, ∀ i < 48, locate p u 47 = i ↔ p.cut i ≤ u.val ∧ u.val < p.cut (i+1)) ∧
    (∀ f, (Finset.univ.filter (fun t => hits p f t)).card = volume p f)

private theorem increasing (p : Profile) : Monotone p.cut := by
  apply monotone_nat_of_le_succ
  intro n
  unfold Profile.cut
  rw [accum]
  exact Nat.div_le_div_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _)

theorem position (p : Profile) (hz : p.cut 0 = 0) (u : Word) (n : ℕ)
    (hu : u.val < p.cut (n+1)) :
    locate p u n ≤ n ∧ p.cut (locate p u n) ≤ u.val ∧ u.val < p.cut (locate p u n+1) := by
  induction n with
  | zero => simp [locate, hz, hu]
  | succ n ih =>
    rw [locate]
    split
    · rename_i h
      exact ⟨(ih h).1.trans (Nat.le_succ _), (ih h).2⟩
    · rename_i h
      exact ⟨le_rfl, Nat.le_of_not_gt h, hu⟩

private theorem rank_sum (p : Profile) (hz : p.cut 0 = 0) (hm : p.cut 48 = unit)
    (h : ∀ u : Word, ∀ i < 48,
      locate p u 47 = i ↔ p.cut i ≤ u.val ∧ u.val < p.cut (i+1))
    (f : ℕ → ℕ) : ∑ u : Word, f (locate p u 47) =
      ∑ i ∈ Finset.range 48, p.ranks i * f i := by
  have hb (u : Word) : locate p u 47 ∈ Finset.range 48 :=
    Finset.mem_range.mpr (Nat.lt_succ_of_le
      (position p hz u 47 (hm.symm ▸ u.isLt : u.val < p.cut 48)).1)
  rw [← Finset.sum_fiberwise_of_maps_to (fun u _ => hb u)]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hi' := Finset.mem_range.mp hi
  have hc : (Finset.univ.filter (fun u : Word => locate p u 47 = i)).card = p.ranks i := by
    rw [Profile.ranks, ← Nat.card_Ico]
    refine Finset.card_bij (fun u _ => u.val) (fun u hu => ?_)
      (fun _ _ _ _ he => Fin.ext he) (fun a ha => ?_)
    · exact Finset.mem_Ico.mpr ((h _ _ hi').mp (Finset.mem_filter.mp hu).2)
    · have hmax : p.cut (i+1) ≤ unit := (increasing p hi').trans hm.le
      let u : Word := ⟨a, (Finset.mem_Ico.mp ha).2.trans_le hmax⟩
      exact ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, (h u _ hi').mpr
        (Finset.mem_Ico.mp ha)⟩, rfl⟩
  rw [← hc]
  exact Finset.sum_const_nat fun u hu => congrArg f (Finset.mem_filter.mp hu).2

private theorem offsets {m n : ℕ} (f : ℕ → ℕ) :
    ∑ u : Fin (m*n), f (u.val % n) = m * ∑ d ∈ Finset.range n, f d := by
  rw [← finProdFinEquiv.sum_comp, Fintype.sum_prod_type, ← Fin.sum_univ_eq_sum_range]
  simp only [finProdFinEquiv, Equiv.coe_fn_mk, Nat.add_mul_mod_self_left,
    Nat.mod_eq_of_lt (Fin.isLt _), Finset.sum_const, Finset.card_fin, smul_eq_mul]

private theorem offset_sum (n : ℕ) (hn : unit / n * n = unit) (f : ℕ → ℕ) :
    ∑ u : Word, f (u.val % n) = unit / n * ∑ d ∈ Finset.range n, f d := by
  exact (show (∑ u : Fin unit, f (u.val % n)) = _ from by
    conv_lhs => rw [← hn]
    exact offsets _)

private theorem coin_lt (w m : ℕ) (u : Word) :
    u.val < threshold w m ↔ w*u.val / unit < m := by
  unfold threshold
  by_cases hw : w = 0
  · simp only [hw, ↓reduceIte, zero_mul, Nat.zero_div]
    split <;> have := u.isLt <;> omega
  simp only [hw, ↓reduceIte, lt_min_iff, u.isLt, true_and,
    Nat.lt_div_iff_mul_lt (Nat.pos_of_ne_zero hw), Nat.add_sub_cancel,
    Nat.div_lt_iff_lt_mul (show 0 < unit by decide)]
  rw [Nat.mul_comm u.val]

private theorem coins (w m : ℕ) (b : Bool) :
    (∑ u : Word, if w*u.val/unit < m then (if b then 1 else 0) else 0) =
      (if b then threshold w m else 0 : ℕ) := by
  cases b with
  | false => simp
  | true =>
    have ht : threshold w m ≤ unit := by unfold threshold; split_ifs <;> omega
    have he : (Finset.univ.filter fun u : Word => u.val < threshold w m).card =
        threshold w m := by
      refine Eq.trans ?_ (Finset.card_range _)
      refine Finset.card_bij (fun u _ => u.val) (fun u hu =>
        Finset.mem_range.mpr (Finset.mem_filter.mp hu).2)
        (fun _ _ _ _ h => Fin.ext h) (fun a ha => ?_)
      have ha' := Finset.mem_range.mp ha
      exact ⟨⟨a, ha'.trans_le ht⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha'⟩, rfl⟩
    simpa only [Finset.card_filter, coin_lt, ↓reduceIte] using he

private theorem abs_point (p : Profile) (i d : ℕ) :
    (signedPoint p i d).natAbs = p.start i + d := by
  unfold signedPoint
  split <;> simp only [Int.natAbs_neg, Int.natAbs_natCast]

private theorem accept (p : Profile) (f : ℕ → Bool) (u v : Word) :
    (∑ w : Word, if hits p f (u,v,w) then 1 else 0 : ℕ) =
      (let i := locate p u 47
       let z := p.start i + v.val % p.step
       if f z then threshold (p.env i) (mass (z*p.inv)) else 0) := by
  dsimp only
  rw [← coins]
  refine Finset.sum_congr rfl fun w _ => ?_
  simp only [hits, attempt, abs_point]
  split <;> simp [abs_point]

theorem triple_counts : TripleCounts := by
  intro p hp
  have h : p.cut 0 = 0 ∧ p.cut 48 = unit ∧ unit / p.step * p.step = unit := by
    rcases hp with rfl | rfl <;> decide +kernel
  obtain ⟨hz,hm,hs⟩ := h
  have he (u : Word) (i : ℕ) (_ : i < 48) :
      locate p u 47 = i ↔ p.cut i ≤ u.val ∧ u.val < p.cut (i+1) := by
    have hg : u.val < p.cut 48 := u.isLt.trans_eq hm.symm
    have hx := (position p hz u 47 hg).2
    refine ⟨fun h => h ▸ hx, fun hi => ?_⟩
    apply Nat.le_antisymm
    · exact le_of_not_gt fun hl => (not_lt_of_ge (increasing p hl |>.trans hx.1)) hi.2
    · exact le_of_not_gt fun hl => (not_lt_of_ge (increasing p hl |>.trans hi.1)) hx.2
  refine ⟨he, ?_⟩
  intro f
  rw [Finset.card_filter, Fintype.sum_prod_type]
  simp_rw [Fintype.sum_prod_type, accept]
  let g := fun i d => if f (p.start i + d) then
    threshold (p.env i) (mass ((p.start i + d)*p.inv)) else 0
  rw [rank_sum p hz hm he (fun i => ∑ v : Word, g i (v.val % p.step))]
  exact Finset.sum_congr rfl fun i _ => by
    rw [offset_sum _ hs (g i), ← Nat.mul_assoc]

end

section

def good (p : Profile) : ℝ := (inside p : ℝ) / ↑(unit^3 : ℕ)
def bad (p : Profile) : ℝ := (outside p : ℝ) / ↑(unit^3 : ℕ)

/-- One complete candidate stops at the first accepted sample. A cutoff
failure is terminal within that candidate. -/
def miss (p : Profile) : ℕ → ℝ
  | 0 => 1
  | k+1 => bad p + (1 - good p - bad p) * miss p k

/-- Probability of at least one failed coefficient in a product of n
independent slots, each with r independent complete candidates. -/
def risk (p : Profile) (n r : ℕ) := 1 - (1 - miss p 128 ^ r)^n

/-- Bounds on the first-accept recurrence and independent extension draws. -/
def RiskBounds : Prop :=
  (1:ℝ)/2 < risk long 22911254528 1 ∧
  (∀ p, p = short ∨ p = long →
    (∀ k, 0 ≤ miss p k ∧ miss p k ≤ 1) ∧
    miss p 128 ≤ 1/6500000000 ∧
    ∀ n ≤ 22911254528, 0 ≤ risk p n 5 ∧ risk p n 5 ≤ 1/2^128)

private theorem rank_bound (p : Profile) (n : ℕ) :
    (∑ i ∈ Finset.range n, p.ranks i) + p.cut 0 = p.cut n := by
  induction n with
  | zero => simp
  | succ n ih =>
    have hm : p.cut n ≤ p.cut (n+1) := by
      unfold Profile.cut
      rw [accum]
      exact Nat.div_le_div_right (Nat.add_le_add_right
        (Nat.mul_le_mul_right _ (Nat.le_add_right _ _)) _)
    rw [Finset.sum_range_succ, Profile.ranks]
    omega

private theorem counts (p : Profile) (hp : p.cut 48 = unit) :
    inside p + outside p ≤ unit^3 := by
  unfold inside outside volume
  rw [← Finset.sum_add_distrib]
  calc
    _ ≤ ∑ i ∈ Finset.range 48, p.ranks i * unit^2 := by
      apply Finset.sum_le_sum
      intro i _
      rw [← Nat.mul_add, ← Finset.sum_add_distrib, Nat.mul_assoc]
      apply Nat.mul_le_mul_left
      calc
        _ ≤ unit / p.step * ∑ _ ∈ Finset.range p.step, unit := by
          apply Nat.mul_le_mul_left
          apply Finset.sum_le_sum
          intro d _
          have ht (w m : ℕ) : threshold w m ≤ unit := by
            unfold threshold
            split_ifs <;> omega
          by_cases hc : p.start i + d ≤ p.cutoff
          · simp [hc, Nat.not_lt.mpr hc, ht]
          · simp [hc, Nat.lt_of_not_ge hc, ht]
        _ ≤ unit^2 := by
          simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Nat.mul_assoc, sq]
          exact Nat.mul_le_mul_right _ (Nat.div_mul_le_self _ _)
    _ ≤ unit^3 := by
      rw [← Finset.sum_mul, pow_succ' unit 2]
      exact Nat.mul_le_mul_right _ ((Nat.le_add_right _ (p.cut 0)).trans
        ((rank_bound p 48).trans hp).le)

private theorem estimate_retries {a b : ℝ} (f : ℕ → ℝ) (h0 : f 0 = 1)
    (hs : ∀ k, f (k+1) = b + (1-a-b) * f k)
    (ha : 7/10 ≤ a) (hb : 0 ≤ b) (hc : b ≤ 1/10000000000) (hab : a+b ≤ 1) :
    (∀ k, 0 ≤ f k ∧ f k ≤ 1) ∧ b ≤ f 128 ∧ f 128 ≤ 1/6500000000 := by
  have hr : 0 ≤ 1-a-b := by linarith
  have hu : 1-a-b ≤ 3/10 := by linarith
  have h (k : ℕ) : 0 ≤ f k ∧ f k ≤ 1 ∧ f k ≤ 1/7000000000 + (3/10)^k := by
    induction k with
    | zero => rw [h0]; norm_num
    | succ k ih =>
      rw [hs, pow_succ]
      refine ⟨add_nonneg hb (mul_nonneg hr ih.1), ?_, ?_⟩
      · linarith [mul_le_mul_of_nonneg_left ih.2.1 hr]
      · linarith [mul_le_mul hu ih.2.2 ih.1 (by norm_num : (0:ℝ) ≤ 3/10)]
  refine ⟨fun k => ⟨(h k).1, (h k).2.1⟩, ?_, (h 128).2.2.trans ?_⟩
  · rw [show 128 = 127 + 1 from rfl, hs]
    exact le_add_of_nonneg_right (mul_nonneg hr (h 127).1)
  · norm_num

private theorem initial {x : ℝ} (n : ℕ) (h0 : 0 ≤ x) (h1 : x ≤ 1)
    (hl : 1 < n*x) : 1/2 < 1 - (1-x)^n := by
  have ha : 2 < (1+x)^n := lt_of_lt_of_le (by linarith) (one_add_mul_le_pow (by linarith) n)
  have hv : (1+x)^n * (1-x)^n ≤ 1 := by
    rw [← mul_pow]
    exact pow_le_one₀ (mul_nonneg (by linarith) (by linarith)) (by nlinarith)
  by_contra! h
  linarith [mul_lt_mul_of_pos_right ha (show 0 < (1-x)^n by linarith)]

private theorem enlarged {x : ℝ} (n : ℕ) (hn : n ≤ 22911254528)
    (h0 : 0 ≤ x) (h1 : x ≤ 1) (he : x ≤ 1/6500000000) :
    0 ≤ 1 - (1-x^5)^n ∧ 1 - (1-x^5)^n ≤ 1/2^128 := by
  have hx := pow_le_one₀ h0 h1 (n:=5)
  have hy : 0 ≤ x^5 := pow_nonneg h0 _
  refine ⟨sub_nonneg.mpr (pow_le_one₀ (by linarith) (by linarith)), ?_⟩
  have h := one_add_mul_le_pow (show -2 ≤ -(x^5) by linarith) n
  rw [← sub_eq_add_neg] at h
  have hp := mul_le_mul (show (n:ℝ) ≤ 22911254528 by exact_mod_cast hn)
    (pow_le_pow_left₀ h0 he 5) hy (by norm_num)
  linarith

private theorem bounds (hv : VolumeBounds) (p : Profile)
    (hp : p = short ∨ p = long) :
    (∀ k, 0 ≤ miss p k ∧ miss p k ≤ 1) ∧ bad p ≤ miss p 128 ∧
    miss p 128 ≤ 1/6500000000 := by
  have h : 7*unit^3 ≤ 10*inside p ∧ 10000000000*outside p ≤ unit^3 ∧ p.cut 48 = unit := by
    rcases hp with rfl | rfl
    · exact ⟨hv.1, hv.2.1, by decide +kernel⟩
    · exact ⟨hv.2.2.1, hv.2.2.2.1, by decide +kernel⟩
  have hu : (0:ℝ) < ↑(unit^3 : ℕ) := by unfold unit; positivity
  apply estimate_retries (miss p) rfl (fun k => by rw [miss])
  · rw [good, div_le_div_iff₀ (by norm_num) hu, mul_comm (↑(inside p) : ℝ)]
    exact_mod_cast h.1
  · exact div_nonneg (Nat.cast_nonneg _) hu.le
  · rw [bad, div_le_div_iff₀ hu (by norm_num), one_mul, mul_comm]
    exact_mod_cast h.2.1
  · rw [good, bad, ← add_div, div_le_iff₀ hu, one_mul]
    exact_mod_cast counts p h.2.2

theorem risk_bounds : RiskBounds := by
  have hv := volume_bounds
  constructor
  · have h := bounds hv long (Or.inr rfl)
    have hu : (0:ℝ) < ↑(unit^3 : ℕ) := by unfold unit; positivity
    have hb : 1/22000000000 ≤ bad long := by
      rw [bad, div_le_div_iff₀ (by norm_num) hu, one_mul, mul_comm (↑(outside long) : ℝ)]
      exact_mod_cast hv.2.2.2.2
    rw [risk, pow_one]
    apply initial _ (h.1 _).1 (h.1 _).2
    norm_num
    linarith [h.2.1]
  · intro p hp
    obtain ⟨h,_,he⟩ := bounds hv p hp
    exact ⟨h, he, fun n hn => enlarged n hn (h _).1 (h _).2 he⟩

end

#print axioms volume_bounds
#print axioms triple_counts
#print axioms risk_bounds

end
end AdvancedEncryption.ExpLUT.Practical.Extension

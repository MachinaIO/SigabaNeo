import PE.ExpLUT.StreamGap

/-!
# One pair of the initial mirror per row tick

A prefix of the lifted mirror contains exactly the completed exchanges.
The expansion is done once, before tick zero. Inactive ticks may execute
the same three switches on legal dummy bits and discard their output.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.FastMirror
open SigabaNeo Cslib Dim CoeffFFT FlatTree FlatFFT
open FlatPack (mu moves Legal)
open FlatPass (rows switch)
open StreamRoute (mask)

variable {D : Dims} {R i j a c : ℕ} {g : Shape}

/-- Three conditional toggles, in execution order a, c, a. -/
def swap (R a c : ℕ) (x : Mem D) : Mem D :=
  switch (2^R) a (mask c true)
    (switch (2^R) c (mask a true) (switch (2^R) a (mask c true) x))

theorem swap_eq (R a c : ℕ) (x : Mem D) :
    swap R a c x = moves R (exchange a c) x := by
  have bit (k : ℕ) : mask k true = fun u : ℕ => u.testBit k := by
    funext u
    simp [mask]
  rw [swap, bit, bit]
  rfl

theorem swap_legal (ha : a < R) (hc : c < R) (hne : a ≠ c) :
    Legal R (exchange a c) := by
  intro q hq
  simp only [exchange, List.mem_cons, List.not_mem_nil, or_false] at hq
  rcases hq with rfl | rfl | rfl
  · exact ⟨ha, Or.inr ⟨c, hc, hne.symm, rfl⟩⟩
  · exact ⟨hc, Or.inr ⟨a, ha, hne, rfl⟩⟩
  · exact ⟨ha, Or.inr ⟨c, hc, hne.symm, rfl⟩⟩

/-- The source address exchanges just the two specified bits. -/
theorem swap_at (ha : a < R) (hc : c < R) (hne : a ≠ c)
    (x : Mem D) (h : i < 2^R) :
    ∃ u < 2^R, swap R a c x i = x u ∧ ∀ k, u.testBit k =
      i.testBit (if k = a then c else if k = c then a else k) := by
  have legal := swap_legal ha hc hne
  exact ⟨FlatFFT.pull (exchange a c) i, pull_lt legal.fits h,
    by rw [swap_eq, FlatPack.moves_at legal x h], exchange_bit hne i⟩

def lo (inv : Bool) (g : Shape) := mu g + (if inv then 2 else 0)
def hi (g : Shape) := g.e + 3

def active (inv : Bool) (g : Shape) (j : ℕ) :=
  decide (2*j+2 ≤ hi g - lo inv g)

def d (inv : Bool) (g : Shape) (j : ℕ) :=
  if active inv g j then lo inv g + j else 0

def b (inv : Bool) (g : Shape) (j : ℕ) :=
  if active inv g j then hi g - 1 - j else 1

theorem bounds (hr : g.e+3 ≤ R) (inv : Bool) (j : ℕ) :
    d inv g j < R ∧ b inv g j < R ∧ d inv g j < b inv g j := by
  by_cases h : 2*j+2 ≤ hi g - lo inv g
  · simp only [d, b, active, decide_eq_true h, ite_true]
    unfold hi at *
    omega
  · simp only [d, b, active, decide_eq_false h, Bool.false_eq_true, ite_false]
    omega

theorem legal (hr : g.e+3 ≤ R) (inv : Bool) (j : ℕ) :
    Legal R (exchange (d inv g j) (b inv g j)) := by
  obtain ⟨hd,hb,hlt⟩ := bounds hr inv j
  exact swap_legal hd hb hlt.ne

/-- Prefix of the lifted mirror, saturated at its last pair. -/
def gates (inv : Bool) (g : Shape) (j : ℕ) :=
  let n := hi g - lo inv g
  (mirrors n (min j (n/2))).map (Linear.liftGate (lo inv g))

theorem gates_succ (inv : Bool) (g : Shape) (j : ℕ) :
    gates inv g (j+1) =
      if active inv g j then gates inv g j ++ exchange (d inv g j) (b inv g j)
      else gates inv g j := by
  have lift (l u v : ℕ) :
      Linear.liftGate l (controlled u v) = controlled (u+l) (v+l) := by
    simp only [Linear.liftGate, controlled, Linear.row_bits]
  simp only [gates, d, b, active, decide_eq_true_eq]
  split
  · rw [min_eq_left (by omega), min_eq_left (by omega)]
    simp only [mirrors, List.range_succ, List.flatMap_append, List.flatMap_singleton,
      List.map_append, exchange, List.map_cons, List.map_nil, lift,
      show j + lo inv g = lo inv g + j by omega,
      show hi g - lo inv g - 1 - j + lo inv g = hi g - 1 - j by omega]
  · rw [min_eq_right (by omega), min_eq_right (by omega)]

theorem gates_legal (hr : g.e+3 ≤ R) (inv : Bool) (j : ℕ) :
    Legal R (gates inv g j) := by
  induction j with
  | zero => simp [Legal, gates, mirrors]
  | succ j ih =>
    rw [gates_succ]
    split
    · exact ih.join (legal hr inv j)
    · exact ih

theorem gates_length (inv : Bool) (g : Shape) (j : ℕ) :
    (gates inv g j).length = 3 * min j ((hi g - lo inv g)/2) := by
  simp only [gates, List.length_map, Linear.mirrors_length]

theorem gates_rows (hg : 3 ≤ g.e) (inv : Bool) :
    gates inv g (rows g) = GapRotate.mirror (lo inv g) (hi g) := by
  have count : (hi g - lo inv g)/2 ≤ rows g := by
    unfold hi lo rows mu
    change (g.e + 3 - (g.e - g.e/2 + _))/2 ≤ g.e/2 + 1
    omega
  simp only [gates, min_eq_right count, GapRotate.mirror]

def expansion (R : ℕ) (inv : Bool) (g : Shape) (x : Mem D) : Mem D :=
  StreamRoute.route 0 (2^R) (fun _ => true)
    (if inv then StreamGap.oddMask g else StreamGap.zeroMask g.e) x

def data (R : ℕ) (inv : Bool) (g : Shape) (x : Mem D) (j : ℕ) : Mem D :=
  moves R (gates inv g j) (expansion R inv g x)

theorem data_zero (R : ℕ) (inv : Bool) (g : Shape) (x : Mem D) :
    data R inv g x 0 = expansion R inv g x := by
  simp [data, gates, mirrors, moves]

theorem data_succ (R : ℕ) (inv : Bool) (g : Shape) (x : Mem D) (j : ℕ) :
    data R inv g x (j+1) =
      if active inv g j then swap R (d inv g j) (b inv g j) (data R inv g x j)
      else data R inv g x j := by
  rw [data, gates_succ]
  split
  · rw [swap_eq]
    exact List.foldl_append
  · rfl

theorem data_step (R : ℕ) (inv : Bool) (g : Shape) (x : Mem D) (j i : ℕ) :
    data R inv g x (j+1) i =
      if active inv g j then swap R (d inv g j) (b inv g j) (data R inv g x j) i
      else data R inv g x j i := by
  rw [data_succ]
  split <;> rfl

theorem data_start (hg : 3 ≤ g.e) (R : ℕ) (inv : Bool) (x : Mem D) :
    data R inv g x (rows g) = StreamGap.start R inv g x := by
  rw [data, gates_rows hg]
  cases inv <;> rfl

theorem data_rows (hr : g.e+3 ≤ R) (hg : 3 ≤ g.e) (inv : Bool) (x : Mem D)
    (h : i < 2^R) :
    data R inv g x (rows g) i = Timeline.beginData R inv g x i := by
  rw [data_start hg, StreamGap.start_eq hr inv x h]

/-! ## Scalar controls

The counter holds the number of intervening steps between the two
positions, saturated at zero. Each tick moves both endpoints inward.
Only zero tests, selections, additions and subtractions are needed.
-/

def remaining (inv : Bool) (g : Shape) (j : ℕ) :=
  hi g - lo inv g - (2*j+1)

theorem remaining_zero (inv : Bool) (g : Shape) :
    remaining inv g 0 = if inv then rows g - 1 else rows g + 1 := by
  have := FlatPack.split g
  unfold remaining hi lo rows
  cases inv <;> simp <;> omega

def predWord (D : Dims) (u : ZMod D.q) := if u = 0 then 0 else u-1

private theorem cast_zero (D : Dims) {n : ℕ} (hn : n < D.q) :
    (n : ZMod D.q) = 0 ↔ n = 0 := by
  rw [← ZMod.val_eq_zero, ZMod.val_natCast, Nat.mod_eq_of_lt hn]

private theorem predWord_eq (D : Dims) {n : ℕ} (hn : n < D.q) :
    predWord D n = ↑(n-1 : ℕ) := by
  simp only [predWord, cast_zero D hn]
  cases n <;> simp

theorem remaining_step (hr : g.e+3 ≤ R) (hq : 2^R < D.q) (inv : Bool) (j : ℕ) :
    predWord D (predWord D (remaining inv g j)) = ↑(remaining inv g (j+1)) := by
  have := (Nat.lt_two_pow_self (n := R)).trans hq
  unfold remaining hi
  rw [predWord_eq D (by omega), predWord_eq D (by omega)]
  congr 1

theorem remaining_active (hr : g.e+3 ≤ R) (hq : 2^R < D.q) (inv : Bool) (j : ℕ) :
    (remaining inv g j : ZMod D.q) = 0 ↔ active inv g j = false := by
  have := (Nat.lt_two_pow_self (n := R)).trans hq
  unfold remaining active hi
  rw [cast_zero D (by omega), decide_eq_false_iff_not]
  omega

/-- Use the column width, row width, row tick and current counter. -/
def indices (D : Dims) (inv : Bool) (w n t u : ZMod D.q) :=
  (if u = 0 then 0 else (if inv then w else w-2) + t,
   if u = 0 then 1 else w+n-1-t)

theorem indices_eq (hr : g.e+3 ≤ R) (hq : 2^R < D.q) (inv : Bool) (j : ℕ) :
    indices D inv (FlatPass.cols g) (rows g) j (remaining inv g j) =
      ((d inv g j : ZMod D.q), (b inv g j : ZMod D.q)) := by
  have hw : FlatPass.cols g = mu g + 2 := rfl
  have hn : FlatPass.cols g + rows g = hi g := by rw [add_comm, FlatPass.bits, hi]
  have low : (if inv then (FlatPass.cols g : ZMod D.q) else ↑(FlatPass.cols g)-2) =
      ↑(lo inv g) := by
    cases inv <;> simp [lo, hw]
  simp only [indices, remaining_active hr hq, low, ← Nat.cast_add, hn, d, b]
  cases ha : active inv g j with
  | false => simp
  | true =>
    have h : 2*j+2 ≤ hi g - lo inv g := of_decide_eq_true ha
    simp only [Bool.true_eq_false, ite_false, ite_true, Nat.cast_add,
      Nat.cast_sub (show j ≤ hi g - 1 by omega), Nat.cast_sub (show 1 ≤ hi g by omega),
      Nat.cast_one]

/-- A stable exchange and a word-valued select, with no reads from the
unallocated tail. -/
def wordSwitch (R a c : ℕ) (v : Mem D) : Mem D := fun i =>
  if BitPlanes.plane D c i = 0 then v i
  else StreamRoute.weave 0 (2^R) (mask a false) (mask a true) v i

theorem wordSwitch_has (ha : a < R) (c : ℕ) {v x : Mem D} (hv : Has v 0 (2^R) x) :
    Has (wordSwitch R a c v) 0 (2^R) (switch (2^R) a (mask c true) x) := by
  intro i h
  have read (j : ℕ) (hj : j < 2^R) : v j = x j := by simpa using hv j hj
  have z : BitPlanes.plane D c i = 0 ↔ i.testBit c = false := by
    rw [BitPlanes.plane, ← ZMod.val_eq_zero, BitPlanes.canonical]
    cases i.testBit c <;> decide
  have flip := StreamRoute.weave_toggle 0 v ha h true
  rw [Bool.not_true] at flip
  simp only [Nat.zero_add, wordSwitch, z, flip, read _ (BitStage.flip_lt ha h),
    read i h, switch, tab_at _ _ h, RotatePlanes.scan, StreamRoute.mask_eq]
  cases i.testBit c <;> rfl

/-- Execute all three switches even on dummy indices. A zero counter
selects the saved bank. Only agreement on the allocated prefix is needed. -/
theorem word_step (hr : g.e+3 ≤ R) (hq : 2^R < D.q) (inv : Bool) (j : ℕ)
    {v x : Mem D} (hv : Has v 0 (2^R) (data R inv g x j)) :
    let u := d inv g j
    let w := b inv g j
    let y := wordSwitch R u w (wordSwitch R w u (wordSwitch R u w v))
    Has (fun i => if (remaining inv g j : ZMod D.q) = 0 then v i else y i)
      0 (2^R) (data R inv g x (j+1)) := by
  obtain ⟨hd,hb,_⟩ := bounds hr inv j
  dsimp only
  rw [data_succ]
  simp only [remaining_active hr hq]
  cases active inv g j with
  | false => simpa using hv
  | true =>
    exact wordSwitch_has hd _ (wordSwitch_has hb _ (wordSwitch_has hd _ hv))

/-! ## Forward output negation

At tick j the carry records whether any of the lower j row bits is set.
The low bit seeds the plane. Its switch has a false enable everywhere.
The saved carry and auxiliary bank of the caller may be arbitrary.
-/

open RotatePlanes (Plane)
open FlatPass (exec negations)

def carry (g : Shape) : ℕ → Plane
  | 0 => fun _ => false
  | j+1 => fun i => carry g j i || i.testBit (FlatPass.cols g+j)

theorem carry_eq (g : Shape) (j : ℕ) :
    carry g j = (Linear.liftGate (FlatPass.cols g) (negateGate j)).mask := by
  funext i
  induction j with
  | zero => rfl
  | succ j ih =>
    simp only [carry, ih, Linear.liftGate, negateGate, List.range_succ, List.any_append,
      List.any_cons, List.any_nil, Bool.or_false, Linear.row_bits, Nat.add_comm j (FlatPass.cols g)]

theorem neg_bound (hr : g.e+3 ≤ R) (hj : j < rows g) : FlatPass.cols g+j < R := by
  have := FlatPass.bits g
  omega

/-- Skipping the first write also preserves the unallocated tail for a
single row bit. The pointwise switch law still holds on the whole bank. -/
def negData (R : ℕ) (g : Shape) (x : Mem D) : ℕ → Mem D
  | 0 => x
  | j+1 => if j = 0 then x
    else switch (2^R) (FlatPass.cols g+j) (carry g j) (negData R g x j)

theorem neg_zero (R : ℕ) (g : Shape) (x : Mem D) :
    negData R g x 0 = x ∧ carry g 0 = fun _ => false := ⟨rfl,rfl⟩

theorem neg_step (g : Shape) (x : Mem D) (j : ℕ) (h : i < 2^R) :
    negData R g x (j+1) i =
      switch (2^R) (FlatPass.cols g+j) (carry g j) (negData R g x j) i := by
  cases j with
  | zero => simp [negData, switch, tab_at _ _ h, RotatePlanes.scan, carry]
  | succ j => rw [negData, ite_eq_right (Nat.succ_ne_zero _)]

theorem neg_prefix (R : ℕ) (g : Shape) (x y : Mem D) (p : Plane) (j : ℕ) :
    negData R g x j =
      (exec (negations (2^R) (FlatPass.cols g) (j-1)) ((p,x),y)).1.2 := by
  induction j with
  | zero => rfl
  | succ j ih =>
    cases j with
    | zero => rfl
    | succ j =>
      rw [negData, ite_eq_right (Nat.succ_ne_zero _), ih, carry_eq,
        Nat.succ_sub_one, Nat.succ_sub_one, FlatPass.negations_move,
        Nat.add_comm (FlatPass.cols g) (j+1)]
      rfl

theorem neg_rows (R : ℕ) (g : Shape) (x y : Mem D) (p : Plane) :
    negData R g x (rows g) = PostRanges.negate R g p y x :=
  neg_prefix R g x y p (rows g)

theorem neg_finish (hr : g.e+3 ≤ R) (x y : Mem D) (p : Plane) (h : i < 2^R) :
    StreamGap.shrink R g (negData R g x (rows g)) i =
      Timeline.endData R false g p y x i := by
  rw [neg_rows R g x y p, StreamGap.finish_eq hr false p y x h]
  rfl

/-- Once the neighboring stream is available, use the old carry for
both selects. The data and the new carry can be written in one scan. -/
def negLane (D : Dims) (old neighbor flag digit : ZMod D.q) :=
  (if flag = 0 then old else neighbor, if flag = 0 then digit else flag)

theorem neg_lane (hr : g.e+3 ≤ R) (hj : j < rows g) (x : Mem D) (h : i < 2^R) :
    let k := FlatPass.cols g+j
    let v := negData R g x j
    let u := StreamRoute.weave 0 (2^R) (mask k false) (mask k true) v
    negLane D (v i) (u i) (BitPlanes.mask D (carry g j) i) (BitPlanes.plane D k i) =
      (negData R g x (j+1) i, BitPlanes.mask D (carry g (j+1)) i) := by
  dsimp only
  rw [neg_step g x j h, StreamRoute.switch_eq 0 _ (neg_bound hr hj) h]
  have z : BitPlanes.mask D (carry g j) i = 0 ↔ carry g j i = false := by
    rw [← ZMod.val_eq_zero, BitPlanes.canonical]
    cases carry g j i <;> decide
  simp only [negLane, z, BitPlanes.plane, carry]
  cases e : carry g j i <;> simp [BitPlanes.mask, e]

/-- Prefix contract for the two output buffers of the negation scan. -/
theorem neg_word_step (hr : g.e+3 ≤ R) (hj : j < rows g) {v flags x : Mem D}
    (hv : Has v 0 (2^R) (negData R g x j))
    (hf : Has flags 0 (2^R) (BitPlanes.mask D (carry g j))) :
    let k := FlatPass.cols g+j
    let u := StreamRoute.weave 0 (2^R) (mask k false) (mask k true) v
    let out := fun i => negLane D (v i) (u i) (flags i) (BitPlanes.plane D k i)
    Has (fun i => (out i).1) 0 (2^R) (negData R g x (j+1)) ∧
    Has (fun i => (out i).2) 0 (2^R) (BitPlanes.mask D (carry g (j+1))) := by
  let k := FlatPass.cols g+j
  have hk := neg_bound hr hj
  have atLane (i : ℕ) (h : i < 2^R) :
      negLane D (v i) (StreamRoute.weave 0 (2^R) (mask k false) (mask k true) v i)
        (flags i) (BitPlanes.plane D k i) =
        (negData R g x (j+1) i, BitPlanes.mask D (carry g (j+1)) i) := by
    have flip (y : Mem D) :
        StreamRoute.weave 0 (2^R) (mask k false) (mask k true) y i = y (i ^^^ 2^k) :=
      StreamRoute.weave_toggle 0 y hk h true
    have read (a : ℕ) (ha : a < 2^R) : v a = negData R g x j a := by simpa using hv a ha
    have flag : flags i = BitPlanes.mask D (carry g j) i := by simpa using hf i h
    rw [flip, read i h, read _ (BitStage.flip_lt hk h), flag, ← flip (negData R g x j)]
    exact neg_lane hr hj x h
  constructor
  · intro i h
    rw [Nat.zero_add]
    exact congrArg Prod.fst (atLane i h)
  · intro i h
    rw [Nat.zero_add]
    exact congrArg Prod.snd (atLane i h)

/-! ## Sequential implementation

Each switch partitions the input by one bit, expands in the opposite
order, and scans the old words together with their neighbors. The carry
for negation stays at its address and is never routed with the data.
-/

open StreamRoute (streams expand weave)
variable {A B : Type*}

/-- A payload may include additional local state. Only its data field
travels through the two stable streams. -/
def scanList [Zero A] (a : ℕ) (read : B → A) (lane : ℕ → B → A → B)
    (xs : List B) : List B :=
  let l := List.range xs.length
  let s := streams (mask a false) l (xs.map read)
  let ns := expand 0 (mask a true) l s.1 s.2
  (l.zip xs).zipWith (fun u y => lane u.1 u.2 y) ns

theorem scanList_eq [Zero A] (n a : ℕ) (read : B → A) (lane : ℕ → B → A → B)
    (x : ℕ → B) :
    scanList a read lane ((List.range n).map x) =
      (List.range n).map (fun i =>
        lane i (x i) (weave 0 n (mask a false) (mask a true) (read ∘ x) i)) := by
  have zip (l : List ℕ) : l.zip (l.map x) = l.map (fun i => (i,x i)) := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [ih]
  have scan (l : List ℕ) (y : ℕ → A) :
      (l.map (fun i => (i,x i))).zipWith (fun u z => lane u.1 u.2 z) (l.map y) =
        l.map (fun i => lane i (x i) (y i)) := by
    induction l with
    | nil => rfl
    | cons i l ih => simp [ih]
  simp only [scanList, List.length_map, List.length_range, List.map_map,
    StreamRoute.streams_eq, StreamRoute.expand_weave, zip, scan]

@[simp] theorem scanList_length [Zero A] (a : ℕ) (read : B → A) (lane : ℕ → B → A → B)
    (xs : List B) : (scanList a read lane xs).length = xs.length := by
  simp [scanList]

def toggleList [Zero A] (a c : ℕ) : List A → List A :=
  scanList a id (fun i old neighbor => if mask c true i then neighbor else old)

theorem toggleList_eq [Zero A] (ha : a < R) (c : ℕ) (x : ℕ → A) :
    toggleList a c ((List.range (2^R)).map x) =
      (List.range (2^R)).map (switch (2^R) a (mask c true) x) := by
  rw [toggleList, scanList_eq]
  apply List.map_congr_left
  intro i h
  exact (StreamRoute.switch_eq 0 x ha (List.mem_range.mp h) (mask c true)).symm

def tickList [Zero A] (inv : Bool) (g : Shape) (j : ℕ) (xs : List A) : List A :=
  let u := d inv g j
  let v := b inv g j
  let ys := toggleList u v (toggleList v u (toggleList u v xs))
  if active inv g j then ys else xs

theorem tickList_eq (hr : g.e+3 ≤ R) (inv : Bool) (j : ℕ) (x : Mem D) :
    tickList inv g j ((List.range (2^R)).map (data R inv g x j)) =
      (List.range (2^R)).map (data R inv g x (j+1)) := by
  obtain ⟨hd,hb,_⟩ := bounds hr inv j
  rw [data_succ]
  simp only [tickList, toggleList_eq hd, toggleList_eq hb, swap]
  split <;> rfl

/-- Expand once, then execute exactly one tick per row bit. -/
def mirrorList [Zero A] (inv : Bool) (g : Shape) (xs : List A) :=
  let f := if inv then StreamGap.oddMask g else StreamGap.zeroMask g.e
  let seed := expand 0 f (List.range xs.length) xs []
  (List.range (rows g)).foldl (fun ys j => tickList inv g j ys) seed

theorem mirrorList_correct (hr : g.e+3 ≤ R) (hg : 3 ≤ g.e) (inv : Bool) (x : Mem D) :
    mirrorList inv g ((List.range (2^R)).map x) =
      (List.range (2^R)).map (Timeline.beginData R inv g x) := by
  let l := List.range (2^R)
  have seed : expand 0 (if inv then StreamGap.oddMask g else StreamGap.zeroMask g.e)
      l (l.map x) [] = l.map (data R inv g x 0) := by
    rw [data_zero, expansion, ← StreamRoute.expand_route]
    simp [StreamRoute.picked, l]
  have run (k : ℕ) :
      (List.range k).foldl (fun ys j => tickList inv g j ys) (l.map (data R inv g x 0)) =
        l.map (data R inv g x k) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, ih]
      exact tickList_eq hr inv k x
  simp only [mirrorList, List.length_map, List.length_range]
  rw [seed, run]
  exact List.map_congr_left fun _ h => data_rows hr hg inv x (List.mem_range.mp h)

def negTickList (D : Dims) (g : Shape) (j : ℕ) :
    List (ZMod D.q × ZMod D.q) → List (ZMod D.q × ZMod D.q) :=
  let k := FlatPass.cols g+j
  scanList k Prod.fst (fun i u y => negLane D u.1 y u.2 (BitPlanes.plane D k i))

def negList (D : Dims) (g : Shape) (xs : List (ZMod D.q)) :=
  let seed := xs.map (fun v => (v, (0 : ZMod D.q)))
  ((List.range (rows g)).foldl (fun ys j => negTickList D g j ys) seed).map Prod.fst

theorem negList_correct (hr : g.e+3 ≤ R) (x y : Mem D) (p : Plane) :
    negList D g ((List.range (2^R)).map x) =
      (List.range (2^R)).map (PostRanges.negate R g p y x) := by
  let l := List.range (2^R)
  let state := fun j i => (negData R g x j i, BitPlanes.mask D (carry g j) i)
  have run (k : ℕ) (hk : k ≤ rows g) :
      (List.range k).foldl (fun ys j => negTickList D g j ys)
        ((l.map x).map (fun v => (v, (0 : ZMod D.q)))) = l.map (state k) := by
    induction k with
    | zero =>
      simp [state, negData, carry, BitPlanes.mask, Function.comp_def]
    | succ k ih =>
      rw [List.range_succ, List.foldl_append, ih (by omega)]
      simp only [List.foldl_cons, List.foldl_nil, negTickList, l, scanList_eq]
      exact List.map_congr_left fun _ h => neg_lane hr hk x (List.mem_range.mp h)
  rw [negList, run _ le_rfl, List.map_map, ← neg_rows]
  rfl

private theorem fold_length {B : Type*} (step : List B → ℕ → List B)
    (hs : ∀ xs j, (step xs j).length = xs.length) (xs : List B) (k : ℕ) :
    ((List.range k).foldl step xs).length = xs.length := by
  induction k with
  | zero => rfl
  | succ k ih => simp only [List.range_succ, List.foldl_append, List.foldl_cons,
      List.foldl_nil, hs, ih]

@[simp] theorem mirrorList_length [Zero A] (inv : Bool) (g : Shape) (xs : List A) :
    (mirrorList inv g xs).length = xs.length := by
  have h (ys : List A) (j : ℕ) : (tickList inv g j ys).length = ys.length := by
    unfold tickList
    split <;> simp [toggleList]
  simp only [mirrorList, fold_length _ h, StreamRoute.expand_length, List.length_range]

@[simp] theorem negList_length (D : Dims) (g : Shape) (xs : List (ZMod D.q)) :
    (negList D g xs).length = xs.length := by
  have h (ys : List (ZMod D.q × ZMod D.q)) (j : ℕ) :
      (negTickList D g j ys).length = ys.length := by simp [negTickList]
  simp only [negList, List.length_map, fold_length _ h]

@[simp] theorem mirrorList_nil [Zero A] (inv : Bool) (g : Shape) :
    mirrorList inv g ([] : List A) = [] :=
  List.eq_nil_of_length_eq_zero (mirrorList_length inv g [])

@[simp] theorem negList_nil (D : Dims) (g : Shape) : negList D g [] = [] :=
  List.eq_nil_of_length_eq_zero (negList_length D g [])

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.FastMirror

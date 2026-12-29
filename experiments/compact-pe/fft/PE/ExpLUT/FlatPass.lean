import PE.ExpLUT.FlatTree
import PE.ExpLUT.FlatFFT
import PE.ExpLUT.RotatePlanes
import PE.ExpLUT.FFTShape
import PE.ExpLUT.BitStage

/-!
# One schedule for a whole grid

Each list element writes one data bank, using simultaneous reads from the
old banks. The state is ((carry, X), Y). X holds both input and output.
Only X is live at entry. The carry and Y may have arbitrary contents.
All data writes and all stored control planes have length F.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.FlatPass
open SigabaNeo SigabaNeo.Lattices Cslib Dim CoeffFFT FlatFFT FlatTree
open RotatePlanes (Plane bit save)

abbrev State (A : Type*) := (Plane × Vec A) × Vec A
abbrev Step (A : Type*) := State A → State A

variable {A : Type*}

def exec (ops : List (Step A)) (s : State A) := ops.foldl (fun t f => f t) s

theorem exec_append (u v : List (Step A)) (s : State A) :
    exec (u ++ v) s = exec v (exec u s) := by simp [exec]

/-- A physical address switch. The bit and enable plane are public. -/
def switch [Zero A] (F d : ℕ) (m : Plane) (x : Vec A) : Vec A :=
  tab F 0 (RotatePlanes.scan x (d,m))

/-- Both possible reads stay in the same parent, including in the last
active block. This also works for the entire allocation with j = 0. -/
theorem neighbor {d b i : ℕ} (hd : d < b) (hi : i < 2^b) (j : ℕ) :
    (j*2^b+i) ^^^ 2^d = j*2^b+(i ^^^ 2^d) ∧ i ^^^ 2^d < 2^b := by
  have ht := Nat.xor_lt_two_pow hi (Nat.pow_lt_pow_right (by decide : 1 < 2) hd)
  refine ⟨Nat.eq_of_testBit_eq fun t => ?_, ht⟩
  rw [Nat.testBit_xor]
  by_cases h : t < b
  · rw [bit_low hi h, bit_low ht h, Nat.testBit_xor]
  · rw [bit_high hi (le_of_not_gt h), bit_high ht (le_of_not_gt h)]
    simp [show d ≠ t by omega]

/-- The bit in the global row index is shifted by the column width.
This condition lets the high row bits contain an arbitrary parent. -/
def Local (n : ℕ) (g : Gate) : Prop :=
  g.bit < n ∧ ∀ j k, k < 2^n → g.mask (j*2^n+k) = g.mask k

theorem read_local {n k : ℕ} {g : Gate} (hg : Local n g) (hk : k < 2^n) (j : ℕ) :
    g.read (j*2^n+k) = j*2^n + g.read k := by
  simp only [Gate.read, hg.2 j k hk, (neighbor hg.1 hk j).1]
  split <;> rfl

theorem mirror_form (n : ℕ) (g : Gate) (hg : g ∈ mirrors n (n/2)) :
    ∃ d < n, ∃ c < n, g = controlled d c := by
  obtain ⟨d,hd,he⟩ := List.mem_flatMap.mp hg
  rw [List.mem_range] at hd
  simp only [exchange, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact ⟨_,by omega,_,by omega,rfl⟩
  · exact ⟨_,by omega,_,by omega,rfl⟩
  · exact ⟨_,by omega,_,by omega,rfl⟩

theorem mirror_local (n : ℕ) (g : Gate) (h : g ∈ mirrors n (n/2)) : Local n g := by
  obtain ⟨d,hd,c,hc,rfl⟩ := mirror_form n g h
  exact ⟨hd, fun j _ hk => bit_low hk hc j⟩

theorem broadcast_local {n d : ℕ} (hd : d < n) (b : Bool) : Local n (broadcast d b) :=
  ⟨hd, fun j k hk => by simp only [broadcast, bit_low hk hd j]⟩

/-- Exact direction and control bits for the two types of row scans. -/
theorem control_plane (w d c : ℕ) :
    Linear.liftGate w (controlled d c) = ⟨d+w, bit (c+w)⟩ := by
  simp only [Linear.liftGate, controlled, Linear.row_bits]
  rfl

theorem broadcast_plane (w d : ℕ) (b : Bool) :
    Linear.liftGate w (broadcast d b) = ⟨d+w, fun i => bit (d+w) i ^^ b⟩ := by
  simp only [Linear.liftGate, broadcast, Linear.row_bits, bit]

variable [CommRing A]

def rowMove (F w : ℕ) (g : Gate) (x : Vec A) : Vec A :=
  let m := Linear.liftGate w g
  switch F m.bit m.mask x

def moves (F w : ℕ) (gs : List Gate) : List (Step A) :=
  gs.map fun g s => ((s.1.1, rowMove F w g s.1.2), s.2)

/-- At stage k save the even copy in Y, broadcast odd into X, rotate X,
then add Y. No later stage needs the previous Y. -/
def even (F w k : ℕ) : Step A :=
  fun s => (s.1, rowMove F w (broadcast k false) s.1.2)

def odd (F w k : ℕ) : Step A :=
  fun s => ((s.1.1, rowMove F w (broadcast k true) s.1.2), s.2)

def add (F : ℕ) : Step A :=
  fun s => ((s.1.1, tab F 0 fun i => s.2 i + s.1.2 i), s.2)

/-- The first tick uses a literal false plane. No scratch initialization
scan is required. The streaming tick shares its mask with the carry. -/
def turn (F w d t : ℕ) : Step A := fun s =>
  let c := if t = 0 then fun _ => false else s.1.1
  (RotatePlanes.tick F false 0 (c,s.1.2) (d+t,t+w), s.2)

def turns (F w d h : ℕ) : List (Step A) := (List.range h).map (turn F w d)

theorem turns_succ (F w d h : ℕ) (s : State A) :
    exec (turns F w d (h+1)) s = turn F w d h (exec (turns F w d h) s) := by
  simp [turns, List.range_succ, exec]

theorem turns_eq (F w d k : ℕ) (s : State A) :
    exec (turns F w d (k+1)) s =
      (RotatePlanes.stream w F d 0 false 0 s.1.2 (k+1), s.2) := by
  induction k with
  | zero => rw [turns_succ, RotatePlanes.stream_succ]; rfl
  | succ k ih => rw [turns_succ, ih, RotatePlanes.stream_succ (t := k+1)]; rfl

def merge (F w k : ℕ) : List (Step A) :=
  [even F w k, odd F w k] ++ turns F w (w-(k+1)) (k+1) ++ [add F]

def rounds (F w n k : ℕ) : List (Step A) :=
  moves F w (mirrors n (n/2)) ++ (List.range k).flatMap (merge F w)

/-- Forward-only frequency negation. Before flipping row bit d+1, OR
row bit d into the accumulated lower bits. These are address bits,
independent of all moves of the data. -/
def lower (F w d : ℕ) (c : Plane) : Plane :=
  if d = 0 then save F (bit w)
  else save F (fun i => c i || bit (d+w) i)

def negate (F w d : ℕ) : Step A := fun s =>
  let m := lower F w d s.1.1
  ((m, switch F (d+1+w) m s.1.2), s.2)

def negations (F w k : ℕ) : List (Step A) := (List.range k).map (negate F w)

def schedule (F w n : ℕ) (inv : Bool) : List (Step A) :=
  rounds F w n n ++ if inv then [] else negations F w (n-1)

/-! ## One arbitrary parent of the shared buffer -/

variable {p : Plan} {F w n j : ℕ}

def Block (p : Plan) (j : ℕ) (v : Vec A) (x : ℕ → Vec A) : Prop :=
  ∀ k < p.T, Has v ((j*p.T+k)*p.P) p.P (x k)

structure Room (p : Plan) (F w n j : ℕ) : Prop where
  cols : p.P = 2^w
  rows : p.T = 2^n
  fits : (j+1)*p.T*p.P ≤ F

theorem Room.inside (h : Room p F w n j) {k i : ℕ} (hk : k < p.T) (hi : i < p.P) :
    (j*p.T+k)*p.P+i < F :=
  (FlatTree.addr_lt (FlatTree.addr_lt (Nat.lt_succ_self j) hk) hi).trans_le h.fits

theorem rowMove_at (h : Room p F w n j) {g : Gate} (hg : Local n g)
    (v : Vec A) {k i : ℕ} (hk : k < p.T) (hi : i < p.P) :
    rowMove F w g v ((j*p.T+k)*p.P+i) = v ((j*p.T+g.read k)*p.P+i) := by
  have hsw (a : Gate) (z : ℕ) : RotatePlanes.scan v (a.bit,a.mask) z = v (a.read z) := by
    simp only [RotatePlanes.scan, Gate.read]
    split <;> rfl
  rw [rowMove, switch, tab_at _ _ (h.inside hk hi), hsw, h.cols, h.rows,
    Linear.lift_read w _ (h.cols ▸ hi), read_local hg (h.rows ▸ hk)]

theorem move_ok (h : Room p F w n j) {g : Gate} (hg : Local n g)
    {v : Vec A} {x : ℕ → Vec A} (hx : Block p j v x) :
    Block p j (rowMove F w g v) (scan p n x g) := by
  intro k hk i hi
  have hk' : k < 2^n := h.rows ▸ hk
  rw [rowMove_at h hg _ hk hi, scan, bank_at p _ hk' hi]
  exact hx _ (by rw [h.rows]; exact Gate.lt hg.1 hk') i hi

theorem moves_ok (h : Room p F w n j) {gs : List Gate} (hg : ∀ g ∈ gs, Local n g)
    {s : State A} {x : ℕ → Vec A} (hx : Block p j s.1.2 x) :
    Block p j (exec (moves F w gs) s).1.2 (route p n gs x) := by
  induction gs generalizing s x with
  | nil => exact hx
  | cons g gs ih =>
    exact ih (fun a ha => hg _ (List.mem_cons_of_mem _ ha))
      (s := ((s.1.1, rowMove F w g s.1.2),s.2))
      (move_ok h (hg _ (by simp)) hx)

theorem field_at (h : Room p F w n j) {k : ℕ} (hk : k < n) (r : ℕ) :
    2^(n-(k+1)) * RotatePlanes.field 0 (k+1) (j*p.T+r) = twiddle n 1 k r := by
  have ht : 2^(k+1) ∣ j*p.T := dvd_mul_of_dvd_right
    (by rw [h.rows]; exact pow_dvd_pow 2 hk) _
  simp only [RotatePlanes.field, pow_zero, Nat.div_one, twiddle, one_mul]
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd ht, zero_add, Nat.mod_mod]

theorem turns_ok (h : Room p F w n j) (hf : 2^w ∣ F) {k : ℕ} (hk : k < n)
    {s : State A} {x : ℕ → Vec A} (hx : Block p j s.1.2 x) :
    Block p j (exec (turns F w (w-(k+1)) (k+1)) s).1.2
      (fun r => rotate p false (twiddle n 1 k r) (x r)) := by
  have ha : 2^(n-(k+1))*2^(k+1) = p.T := by rw [← pow_add, Nat.sub_add_cancel hk, h.rows]
  obtain ⟨rows,eq⟩ := hf
  rw [mul_comm] at eq
  subst F
  intro r hr
  have hl : (j+1)*p.T ≤ rows := by
    have he := h.fits
    rw [h.cols] at he
    exact le_of_mul_le_mul_right he (Nat.two_pow_pos w)
  have hr' := (FlatTree.addr_lt (Nat.lt_succ_self j) hr).trans_le hl
  have hv := hx r hr
  rw [show (j*p.T+r)*p.P = (j*p.T+r)*2^w by rw [h.cols]] at hv
  rw [turns_eq]
  simpa only [h.cols, field_at h hk] using
    RotatePlanes.stream_has w p h.cols ha 0 hr' false 0 hv

theorem merge_ok (h : Room p F w n j) (hf : 2^w ∣ F) {k : ℕ} (hk : k < n)
    {s : State A} {x : ℕ → Vec A} (hx : Block p j s.1.2 x) :
    Block p j (exec (merge F w k) s).1.2 (stage p n 1 k x) := by
  have he := move_ok h (broadcast_local hk false) hx
  have ho := move_ok h (broadcast_local hk true) hx
  let u := odd F w k (even F w k s)
  have ht := turns_ok h hf hk (s := u) ho
  rw [turns_eq] at ht
  rw [merge, exec_append, exec_append, turns_eq]
  intro r hr i hi
  have hr' : r < 2^n := h.rows ▸ hr
  change tab F 0 (fun z => u.2 z +
    (RotatePlanes.stream w F (w-(k+1)) 0 false 0 u.1.2 (k+1)).2 z) _ = _
  rw [tab_at _ _ (h.inside hr hi), stage, bank_at p _ hr' hi, bank_at p _ hr' hi]
  exact congrArg₂ (· + ·) (he r hr i hi) (ht r hr i hi)

theorem rounds_ok (h : Room p F w n j) (hf : 2^w ∣ F)
    {s : State A} {x : ℕ → Vec A} (hx : Block p j s.1.2 x) (k : ℕ) (hk : k ≤ n) :
    Block p j (exec (rounds F w n k) s).1.2 (run p n 1 x k) := by
  induction k with
  | zero =>
    simp only [rounds, List.range_zero, List.flatMap_nil, List.append_nil]
    exact moves_ok h (mirror_local n) hx
  | succ k ih =>
    have he : rounds (A := A) F w n (k+1) = rounds F w n k ++ merge F w k := by
      simp [rounds, List.range_succ]
    rw [he, exec_append, run_succ]
    exact merge_ok h hf hk (ih (by omega))

theorem negate_local {d : ℕ} (hd : d < n) : Local n (negateGate d) := by
  refine ⟨hd, fun b k hk => ?_⟩
  simp only [negateGate, low_any]
  have ht : 2^d ∣ b*2^n := dvd_mul_of_dvd_right (pow_dvd_pow 2 hd.le) _
  rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd ht, zero_add, Nat.mod_mod]

theorem negations_succ (F w d : ℕ) (s : State A) :
    exec (negations F w (d+1)) s = negate F w d (exec (negations F w d) s) := by
  simp [negations, List.range_succ, exec]

theorem lower_at (F w d : ℕ) (s : State A) {i : ℕ} (hi : i < F) :
    lower F w d (exec (negations F w d) s).1.1 i =
      (Linear.liftGate w (negateGate (d+1))).mask i := by
  induction d with
  | zero =>
    simp [lower, save, tab_at _ _ hi, Linear.liftGate, negateGate, bit, Nat.testBit_eq_decide_div_mod_eq]
  | succ d ih =>
    rw [negations_succ, lower, ite_eq_right (Nat.succ_ne_zero _), save, tab_at _ _ hi]
    change (lower F w d (exec (negations F w d) s).1.1 i || bit (d+1+w) i) = _
    rw [ih]
    simp only [Linear.liftGate, negateGate, List.range_succ, List.any_append,
      List.any_cons, List.any_nil, Bool.or_false, Linear.row_bits, bit]

theorem negations_move (F w d : ℕ) (s : State A) :
    (exec (negations F w (d+1)) s).1.2 =
      rowMove F w (negateGate (d+1)) (exec (negations F w d) s).1.2 := by
  rw [negations_succ]
  funext i
  by_cases hi : i < F
  · simp only [negate, rowMove, switch, tab_at _ _ hi, RotatePlanes.scan, lower_at _ _ _ _ hi]
    rfl
  · simp only [negate, rowMove, switch, tab, dite_eq_right hi]

theorem negations_ok (h : Room p F w n j) {s : State A} {x : ℕ → Vec A}
    (hx : Block p j s.1.2 x) (d : ℕ) (hd : d ≤ n-1) :
    Block p j (exec (negations F w d) s).1.2 (route p n (negation (d+1)) x) := by
  induction d with
  | zero => exact hx
  | succ d ih =>
    have he : negation (d+1+1) = negation (d+1) ++ [negateGate (d+1)] := by
      simp only [negation, Nat.add_sub_cancel, List.range_succ, List.map_append,
        List.map_singleton]
    rw [negations_move, he, route, List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact move_ok h (negate_local (by omega)) (ih (by omega))

theorem pass_ok (h : Room p F w (p.l+1) j) (hf : 2^w ∣ F)
    (inv : Bool) {s : State A} {x : ℕ → Vec A} (hx : Block p j s.1.2 x) :
    Block p j (exec (schedule F w (p.l+1) inv) s).1.2 (CoeffFFT.pass p inv x) := by
  have hr := rounds_ok h hf hx (p.l+1) le_rfl
  intro k hk i hi
  rw [← pass_at p inv x hk hi]
  cases inv
  · simp only [schedule, Bool.false_eq_true, ite_false, exec_append, Nat.add_sub_cancel]
    exact negations_ok h hr p.l le_rfl k hk i hi
  · simp only [schedule, ite_true, List.append_nil]
    exact hr k hk i hi

/-! ## Grid interface -/

def cols (s : Shape) := nextExp s.e + 1
def rows (s : Shape) := s.p.l + 1

theorem bits (s : Shape) : rows s + cols s = s.e + 3 := by
  change s.e/2 + 1 + (nextExp s.e + 1) = _
  unfold nextExp
  omega

theorem grid_size (s : Shape) : s.p.T*s.p.P = 2^(s.e+3) := by
  rw [s.p.T_eq, show s.p.P = 2^(cols s) from Linear.plan_width s.e, ← pow_add, ← bits s]
  rfl

variable (D : Dims)

/-- The allocation exponent is shared across every tier. Neither parent
count nor the number of active cells appears in the schedule. -/
def applyPass (R : ℕ) (c : Plane) (y : Mem D) (s : Shape) (inv : Bool) (x : Mem D) : Mem D :=
  (exec (schedule (2^R) (cols s) (rows s) inv) ((c,x),y)).1.2

theorem implements {R : ℕ} {s : Shape} (hF : s.count*(s.p.T*s.p.P) ≤ 2^R)
    (c : Plane) (y : Mem D) (inv : Bool) :
    Grid.Implements D s inv (applyPass D R c y s inv) := by
  intro a f ha j hj
  have hc : s.p.P = 2^(cols s) := Linear.plan_width s.e
  have hh : Room s.p (2^R) (cols s) (s.p.l+1) j := by
    refine ⟨hc,s.p.T_eq,?_⟩
    rw [mul_assoc]
    exact (Nat.mul_le_mul_right _ hj).trans hF
  have hw : cols s ≤ R := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [← hc]
    exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos (Nat.succ_pos j) s.p.T_pos)).trans hh.fits
  exact pass_ok hh (pow_dvd_pow 2 hw) inv (s := ((c,a),y)) (x := f j) (ha j hj)

theorem ready {r R : ℕ} (hR : r + depth r + 3 ≤ R) (b : ℕ) (c : Plane) (y : Mem D) :
    Grid.Ready D (applyPass D R c y) r b := by
  intro i hi inv
  refine implements D ?_ c y inv
  rw [Shape.grid, active, mul_comm, show 8 = 2^3 by decide, ← pow_add]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem evaluate_eq {r R : ℕ} (hR : r + depth r + 3 ≤ R) (b : ℕ) (c : Plane) (y : Mem D)
    (u v : Mem D) (hu : ∀ t < 2^r, zabs (u t) < 2^b) :
    Grid.evaluate D (applyPass D R c y) r b u v = CoeffFFT.product D r b u v :=
  Grid.evaluate_eq D _ (ready D hR b c y) u v hu

theorem ready_dims (S κ b : ℕ) (c : Plane) (y : Mem D) :
    Grid.Ready D (applyPass D (Sweep.R S κ) c y) (ringExp S κ) b :=
  ready D (by have := Sweep.capacity S κ; have := depth_le (ringExp S κ); omega) b c y

theorem column (S κ : ℕ) (c : Plane) (y : Mem (dims S κ)) (u v : Rg (dims S κ))
    (hu : cnorm u ≤ 16) :
    embed (dims S κ).N (dims S κ).N
      (Grid.evaluate (dims S κ) (applyPass (dims S κ) (Sweep.R S κ) c y)
        (dims S κ).e 5 (Schoolbook.coeff u) (Schoolbook.coeff v)) = u*v :=
  Grid.column _ _ (ready_dims _ S κ 5 c y) u v hu

/-! ## Exact number of full-length data scans -/

def shifts (n : ℕ) := n*(n+1)/2

theorem shifts_succ (n : ℕ) : shifts (n+1) = shifts n + (n+1) := by
  unfold shifts
  rw [show (n+1)*(n+1+1) = n*(n+1) + 2*(n+1) by ring, Nat.add_mul_div_left _ _ (by decide)]

def switches (n : ℕ) (inv : Bool) :=
  3*(n/2) + 2*n + shifts n + if inv then 0 else n-1

theorem merge_length (F w k : ℕ) :
    (merge (A := A) F w k).length = 3+(k+1) := by
  simp [merge, turns]
  omega

theorem rounds_length (F w n k : ℕ) :
    (rounds (A := A) F w n k).length = 3*(n/2) + 3*k + shifts k := by
  induction k with
  | zero => simp [rounds, moves, Linear.mirrors_length, shifts]
  | succ k ih =>
    have he : rounds (A := A) F w n (k+1) = rounds F w n k ++ merge F w k := by
      simp [rounds, List.range_succ]
    rw [he, List.length_append, ih, merge_length, shifts_succ]
    omega

/-- Exactly one addition per round. All other data scans select between
the same address and a single bit flip. -/
theorem schedule_length (F w n : ℕ) (inv : Bool) :
    (schedule (A := A) F w n inv).length = switches n inv + n := by
  cases inv <;> simp [schedule, rounds_length, negations, switches] <;> omega

/-! ## Scan certificates

This judgment over lists of functions counts masked data writes, sums
and materialized Boolean planes, in that order. It also bounds every
address bit, including the control bits. Public address bits are inputs.
No operand in a rule depends on the parent count. -/

inductive Counts (F w n : ℕ) : List (Step A) → ℕ → ℕ → ℕ → Prop where
  | nil : Counts F w n [] 0 0 0
  | append {l r a b c x y z} :
      Counts F w n l a b c → Counts F w n r x y z →
      Counts F w n (l ++ r) (a+x) (b+y) (c+z)
  | mirror {d c : ℕ} (hd : d < n) (hc : c < n) :
      Counts F w n [fun s => ((s.1.1, switch F (d+w) (bit (c+w)) s.1.2), s.2)] 1 0 0
  | evenRow {d : ℕ} (hd : d < n) : Counts F w n [even F w d] 1 0 0
  | oddRow {d : ℕ} (hd : d < n) : Counts F w n [odd F w d] 1 0 0
  | rotation {d t : ℕ} (hd : d+t < w) (ht : t < n) : Counts F w n [turn F w d t] 1 0 2
  | sum : Counts F w n [add F] 0 1 0
  | neg {d : ℕ} (hd : d+1 < n) : Counts F w n [negate F w d] 1 0 1

def Pointwise (F : ℕ) (m : Plane → Plane) : Prop :=
  ∀ i < F, ∀ u v : Plane, u i = v i → m u i = m v i

/-- Each non-addition is exactly one BitStage route from X into X or Y.
The enable and updated carry can depend only on the same control cell,
never on either data bank. -/
def Physical (F b : ℕ) (f : Step A) : Prop :=
  f = add F ∨ ∃ d < b, ∃ m c : Plane → Plane,
    Pointwise F m ∧ Pointwise F c ∧ ∃ toY : Bool, ∀ s,
    let out := tab F 0 (BitStage.stage .route d (m s.1.1) s.1.2)
    f s = if toY then ((c s.1.1, s.1.2), out) else ((c s.1.1, out), s.2)

theorem Counts.physical {ops : List (Step A)} {a b c : ℕ} (h : Counts F w n ops a b c) :
    ∀ f ∈ ops, Physical F (n+w) f := by
  induction h with
  | nil => simp
  | append _ _ ih ij =>
    intro f hf
    exact (List.mem_append.mp hf).elim (ih f) (ij f)
  | @mirror d c hd hc =>
    simp only [List.mem_singleton, forall_eq]
    exact Or.inr ⟨d+w, by omega, fun _ => bit (c+w), id,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ h => h, false, fun _ => rfl⟩
  | @evenRow d hd =>
    simp only [List.mem_singleton, forall_eq]
    refine Or.inr ⟨d+w, by omega, fun _ i => bit (d+w) i ^^ false, id,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ h => h, true, fun s => ?_⟩
    rw [even, rowMove, broadcast_plane]
    rfl
  | @oddRow d hd =>
    simp only [List.mem_singleton, forall_eq]
    refine Or.inr ⟨d+w, by omega, fun _ i => bit (d+w) i ^^ true, id,
      fun _ _ _ _ _ => rfl, fun _ _ _ _ h => h, false, fun s => ?_⟩
    rw [odd, rowMove, broadcast_plane]
    rfl
  | @rotation d t hd ht =>
    simp only [List.mem_singleton, forall_eq]
    let m := fun c : Plane => save F (RotatePlanes.xorP (bit (t+w))
      (if t = 0 then fun _ => false else c))
    let c' := fun c : Plane => save F (RotatePlanes.xorP (bit (t+w))
      (RotatePlanes.andP (m c) (RotatePlanes.xorP (RotatePlanes.columnBit false (d+t)) (bit (t+w)))))
    have hm : Pointwise F m := by
      intro i hi u v e
      by_cases h : t = 0 <;> simp only [m, save, tab_at _ _ hi, RotatePlanes.xorP, h,
        ite_true, ite_false, e]
    refine Or.inr ⟨d+t, by omega, m, c', hm, ?_, false, fun _ => rfl⟩
    intro i hi u v e
    simp only [c', save, tab_at _ _ hi, RotatePlanes.xorP, RotatePlanes.andP, hm i hi u v e]
  | sum =>
    simp only [List.mem_singleton, forall_eq]
    exact Or.inl rfl
  | @neg d hd =>
    simp only [List.mem_singleton, forall_eq]
    have hm : Pointwise F (lower F w d) := by
      intro i hi u v e
      by_cases h : d = 0 <;> simp [lower, h, save, tab_at _ _ hi, e]
    exact Or.inr ⟨d+1+w, by omega, lower F w d, lower F w d, hm, hm, false, fun _ => rfl⟩

theorem mirror_counts (F w n : ℕ) :
    Counts (A := A) F w n (moves F w (mirrors n (n/2))) (3*(n/2)) 0 0 := by
  have hc := mirror_form n
  rw [← Linear.mirrors_length n (n/2)]
  generalize mirrors n (n/2) = gs at hc ⊢
  induction gs with
  | nil => exact Counts.nil
  | cons g gs ih =>
    obtain ⟨d,hd,c,hc',rfl⟩ := hc g (by simp)
    have hh := ih (fun a ha => hc a (List.mem_cons_of_mem _ ha))
    have hs : Counts (A := A) F w n (moves F w [controlled d c]) 1 0 0 := by
      simp only [moves, List.map_singleton, rowMove, control_plane]
      exact Counts.mirror hd hc'
    rw [List.length_cons, Nat.add_comm]
    exact hs.append hh

theorem turn_counts {d h : ℕ} (hd : d+h ≤ w) (hh : h ≤ n) :
    Counts (A := A) F w n (turns F w d h) h 0 (2*h) := by
  induction h with
  | zero => exact Counts.nil
  | succ h ih =>
    rw [turns, List.range_succ, List.map_append, List.map_singleton, Nat.mul_succ]
    exact (ih (by omega) (by omega)).append (.rotation (by omega) (by omega))

theorem merge_counts (hw : n ≤ w) {k : ℕ} (hk : k < n) :
    Counts (A := A) F w n (merge F w k) (2+(k+1)) 1 (2*(k+1)) := by
  simpa only [merge, List.singleton_append, zero_add, add_zero, show (1:ℕ)+1 = 2 by rfl] using
    ((((Counts.evenRow (A := A) (F := F) hk).append (.oddRow hk)).append
    (turn_counts (w := w) (h := k+1) (d := w-(k+1)) (by omega) hk)).append .sum)

theorem rounds_counts (hw : n ≤ w) {k : ℕ} (hk : k ≤ n) :
    Counts (A := A) F w n (rounds F w n k) (3*(n/2)+2*k+shifts k) k (2*shifts k) := by
  induction k with
  | zero =>
    simp only [rounds, List.range_zero, List.flatMap_nil, List.append_nil, shifts,
      mul_zero, add_zero]
    exact mirror_counts F w n
  | succ k ih =>
    have he : rounds (A := A) F w n (k+1) = rounds F w n k ++ merge F w k := by
      simp [rounds, List.range_succ]
    rw [he, shifts_succ, mul_add 2 (shifts k), show
      3*(n/2)+2*(k+1)+(shifts k+(k+1)) = 3*(n/2)+2*k+shifts k+(2+(k+1)) by omega]
    exact (ih (by omega)).append (merge_counts hw hk)

theorem negations_counts {k : ℕ} (hk : k ≤ n-1) :
    Counts (A := A) F w n (negations F w k) k 0 k := by
  induction k with
  | zero => exact Counts.nil
  | succ k ih =>
    rw [negations, List.range_succ, List.map_append, List.map_singleton]
    exact (ih (by omega)).append (.neg (by omega))

def planes (n : ℕ) (inv : Bool) := 2*shifts n + if inv then 0 else n-1

theorem schedule_counts (hw : n ≤ w) (inv : Bool) :
    Counts (A := A) F w n (schedule F w n inv) (switches n inv) n (planes n inv) := by
  cases inv
  · exact (rounds_counts hw (le_refl n)).append (negations_counts (le_refl (n-1)))
  · exact (rounds_counts hw (le_refl n)).append .nil

theorem grid_physical (s : Shape) (inv : Bool) :
    ∀ f ∈ schedule (A := A) F (cols s) (rows s) inv, Physical F (s.e+3) f := by
  rw [← bits s]
  exact (schedule_counts (Linear.width_ge s.p (Linear.plan_width s.e)) inv).physical

/-- The two snapshot windows used by BitStage. Read heads advance by
one at every cell, starting at offsets 2^d and 0. Both windows fit in
F + 2^d cells each. Padding in either window can be arbitrary. -/
def streams (F d : ℕ) (m : Plane) (x direct wrap : Vec A) : Vec A :=
  tab F 0 fun i =>
    let other := if i.testBit d then wrap i else direct (i+2^d)
    if m i then other else x i

theorem streams_eq {R d : ℕ} (hd : d < R) (m : Plane) {x direct wrap : Vec A}
    (hu : Has direct 0 (2^R) x) (hv : Has wrap (2^d) (2^R) x) :
    streams (2^R) d m x direct wrap = switch (2^R) d m x := by
  funext i
  by_cases hi : i < 2^R
  · have hn := BitStage.flip_lt hd hi
    have he : (if i.testBit d then wrap i else direct (i+2^d)) = x (i ^^^ 2^d) := by
      cases hb : i.testBit d
      · simpa only [Bool.false_eq_true, ite_false, zero_add, BitStage.flip_up hb] using hu _ hn
      · simpa only [ite_true, BitStage.flip_down hb] using hv _ hn
    simp only [streams, switch, RotatePlanes.scan, tab_at _ _ hi, he]
  · simp only [streams, switch, tab, dite_eq_right hi]

/-- A direct interface for composing the snapshot implementation.
Neither the bit index nor the choice of destination depends on data. -/
theorem grid_streams {R : ℕ} {s : Shape} (hR : s.e+3 ≤ R) {inv : Bool}
    {f : Step A} (hf : f ∈ schedule (2^R) (cols s) (rows s) inv) :
    f = add (2^R) ∨ ∃ d < s.e+3, 2^R + 2^d ≤ 2 * 2^R ∧
      ∃ m c : Plane → Plane, Pointwise (2^R) m ∧ Pointwise (2^R) c ∧
      ∃ toY : Bool, ∀ (v : State A) (direct wrap : Vec A),
        Has direct 0 (2^R) v.1.2 → Has wrap (2^d) (2^R) v.1.2 →
        let out := streams (2^R) d (m v.1.1) v.1.2 direct wrap
        f v = if toY then ((c v.1.1, v.1.2), out) else ((c v.1.1, out), v.2) := by
  rcases grid_physical s inv f hf with h | ⟨d,hd,m,c,hm,hc,toY,e⟩
  · exact Or.inl h
  · have hb := hd.trans_le hR
    have := Nat.pow_lt_pow_right (by decide : 1 < 2) hb
    refine Or.inr ⟨d,hd,by omega,m,c,hm,hc,toY,?_⟩
    intro v direct wrap hu hv
    rw [streams_eq hb _ hu hv]
    exact e v

/-! ## Composition on physical windows

Only in-window results are required at scan boundaries. A concrete
implementation may leave any values beyond F after every scan. -/

def Agree (P : ℕ → Prop) (s t : State A) : Prop :=
  ∀ i, P i → s.1.1 i = t.1.1 i ∧ s.1.2 i = t.1.2 i ∧ s.2 i = t.2 i

theorem Physical.congr {b : ℕ} {f : Step A} (hf : Physical F b f)
    {P : ℕ → Prop} (inside : ∀ i, P i → i < F)
    (closed : ∀ i, P i → ∀ d < b, P (i ^^^ 2^d))
    {s t : State A} (h : Agree P s t) : Agree P (f s) (f t) := by
  intro i hi
  have hF := inside i hi
  obtain ⟨hc,hx,hy⟩ := h i hi
  rcases hf with rfl | ⟨d,hd,m,c,hm,hc',toY,e⟩
  · simp only [add, tab_at _ _ hF, hc, hx, hy, and_self]
  · have hz := (h _ (closed i hi d hd)).2.1
    rw [e s, e t]
    cases toY <;> simp only [Bool.false_eq_true, ite_false, ite_true, tab_at _ _ hF,
      BitStage.stage_route, hm i hF _ _ hc, hc' i hF _ _ hc, hx, hy, hz, and_self]

/-- Replace every function by a concrete step that agrees on the first
F cells. This permits different representatives of scratch at each step. -/
def Matches (F : ℕ) (actual spec : Step A) : Prop :=
  ∀ s, Agree (· < F) (actual s) (spec s)

theorem exec_matches {R b : ℕ} (hb : b ≤ R) {actual spec : List (Step A)}
    (hm : List.Forall₂ (Matches (2^R)) actual spec)
    (hp : ∀ f ∈ spec, Physical (2^R) b f) {s t : State A} (h : Agree (· < 2^R) s t) :
    Agree (· < 2^R) (exec actual s) (exec spec t) := by
  induction hm generalizing s t with
  | nil => exact h
  | @cons f g fs gs hfg _ ih =>
    have hg := (hp g (by simp)).congr (fun _ hi => hi)
      (fun _ hi _ hd => BitStage.flip_lt (hd.trans_le hb) hi) h
    apply ih (fun a ha => hp _ (List.mem_cons_of_mem _ ha)) (s := f s) (t := g t)
    intro i hi
    obtain ⟨hc,hx,hy⟩ := hfg s i hi
    obtain ⟨hc',hx',hy'⟩ := hg i hi
    exact ⟨hc.trans hc', hx.trans hx', hy.trans hy'⟩

theorem implements_of_steps {R : ℕ} {s : Shape} {inv : Bool}
    (hF : s.count*(s.p.T*s.p.P) ≤ 2^R)
    {actual : List (Step (ZMod D.q))}
    (hm : List.Forall₂ (Matches (2^R)) actual (schedule (2^R) (cols s) (rows s) inv))
    (c : Plane) (y : Mem D) :
    Grid.Implements D s inv (fun a => (exec actual ((c,a),y)).1.2) := by
  intro a f ha j hj k hk i hi
  have hR : s.e+3 ≤ R := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [← grid_size]
    exact (Nat.le_mul_of_pos_left _ (by omega : 0 < s.count)).trans hF
  have h := exec_matches hR hm (grid_physical s inv)
    (s := ((c,a),y)) (t := ((c,a),y)) (fun _ _ => ⟨rfl,rfl,rfl⟩)
  have hz : Grid.atCell s.p j k i < 2^R := by
    rw [← mul_assoc] at hF
    exact (FlatTree.addr_lt (FlatTree.addr_lt hj hk) hi).trans_le hF
  exact (h _ hz).2.1.trans (implements D hF c y inv a f ha j hj k hk i hi)

/-! ## Both forward passes and the inverse, over all tiers

Each saved plane or data bank contributes one F-cell write. The sum
telescopes because a parent exponent e drops to nextExp e. -/

def scans (n : ℕ) (inv : Bool) := switches n inv + n + planes n inv
def three (n : ℕ) := 2 * scans n false + scans n true

theorem twice_shifts (n : ℕ) : 2*shifts n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [shifts_succ, mul_add, ih]; ring

theorem three_eq (n : ℕ) :
    three n = 9*(n/2) + 9*n + 9*shifts n + 4*(n-1) := by
  simp only [three, scans, switches, planes, Bool.false_eq_true, ite_false, ite_true]
  omega

theorem three_le (s : Shape) (he : 3 < s.e) :
    three (rows s) + 14*s.child.e^2 ≤ 14*s.e^2 := by
  have h (n : ℕ) (hn : 3 ≤ n) :
      2*three n ≤ 18*(n-2)+18*n+9*(n*(n+1))+8*(n-1) := by
    rw [three_eq, ← twice_shifts]
    omega
  let t := s.e/2-2
  let p := s.e%2
  have hn : rows s = t+3 := by change s.e/2+1 = _; unfold t; omega
  have hc : s.child.e = t+p+3 := by
    change nextExp s.e = _
    unfold nextExp t p
    omega
  have hs : s.e = 2*t+p+4 := by unfold t p; omega
  rw [hn, hc, hs]
  have hu := h (t+3) (by omega)
  rw [show t+3-2 = t+1 by omega, show t+3-1 = t+2 by omega] at hu
  nlinarith

open Finset

def totalScans (r b : ℕ) := ∑ i ∈ range (depth r), three (rows (tier r b i))

theorem scans_le (r b : ℕ) : totalScans r b ≤ 14*r^2 := by
  have bound (i : ℕ) (hi : i ≤ depth r) :
      (∑ j ∈ range i, three (rows (tier r b j))) + 14*(tier r b i).e^2 ≤ 14*r^2 := by
    induction i with
    | zero => simp [tier]
    | succ i ih =>
      have he : 3 < (tier r b i).e := lt_of_not_ge fun h => by
        have := (stopped r b i).mp h
        omega
      rw [sum_range_succ, tier_step, add_assoc]
      exact (Nat.add_le_add_left (three_le _ he) _).trans (ih (by omega))
  exact (Nat.le_add_right _ _).trans (bound _ le_rfl)

open SigabaNeo.Circuit

/-- Bit volume of the materialized outputs, charging a full K-bit word
even for a Boolean. Circuit ports and address generation are separate. -/
def volumeBound (S : ℕ) : Size :=
  let r := Budget.logLength S + (Stripes.Grid.ell + 1)
  14 * (r * r) * Sweep.total S * Stripes.Grid.width S

theorem volume_le (S κ b : ℕ) :
    totalScans (ringExp S κ) b * Sweep.L S κ * (dims S κ).K ≤ (volumeBound S).evalK κ := by
  let l := Nat.clog 2 (κ+1)
  let r := addr S + 1 + 2*l + (l+1)
  change _ ≤ 14 * (r * r) * Sweep.L S κ * (dims S κ).K
  apply Nat.mul_le_mul_right
  apply Nat.mul_le_mul_right
  apply (scans_le _ _).trans
  rw [sq]
  have hr : ringExp S κ ≤ r :=
    Nat.add_le_add_left (Nat.clog_le_of_le_pow Nat.lt_two_pow_self.le) _
  exact Nat.mul_le_mul_left 14 (Nat.mul_le_mul hr hr)

theorem volume_order (S : ℕ) : IsTheta (volumeBound S).evalK ⟨3,5⟩ :=
  Size.order_sound (e := volumeBound S) rfl

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.FlatPass

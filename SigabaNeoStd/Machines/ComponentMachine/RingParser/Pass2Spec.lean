import SigabaNeoStd.Machines.ComponentMachine.RingParser.Spec
import SigabaNeoStd.Machines.Prog.Stream
import SigabaNeoStd.Machines.ComponentMachine.Words.Cond

/-!
# The check pass: a machine-shaped model

The check pass of `ParseInst` (`pass2`) simulates the pure model of
`SigabaNeoStd.Machines.ComponentMachine.RingParser.Spec` step by step. This file restates the model in
the shape the machine computes it and proves the two equal.

* `chk n L g b`: one chunk whose cells are `fr u = 1^(2L-1) b` (all chunks of the pass have this
  shape). The comparison `c.take (2L) = fr u` is computed as `takeD (2L) c = fr u` together with
  `takeD (2L) 1^n = 1^(2L)` (the cursor is at least `2L` cells long, `n = |c|`).
* `entM`, `rowM`, `blkM`, `valM`, `topM`: an entry, a row, a ring element, a value, the whole pass;
  `emits_p2chunks`: the model is `emits (p2chunks …)`.
* Digit operations of the machine and their action (`carryOp_takeOp'`, `carryOp_pw`, …), and
  lemmas on buffers of registers (`takeD_flatten`, `rotate_flatten`, …).
-/

namespace SigabaNeo.ComponentMachines.RingParser

namespace Pass2

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines.Words

/-! ### Words -/

/-- `n` ones. -/
def ones (n : ℕ) : List Bool := List.replicate n true

@[simp] theorem length_ones (n : ℕ) : (ones n).length = n := List.length_replicate

/-- The register `v` after shifting in the bits `X` at its end (its width is kept). -/
def qd (v X : List Bool) : List Bool := (v ++ X).drop X.length

theorem qd_nil (v : List Bool) : qd v [] = v := by simp [qd]

theorem qd_append (v X Y : List Bool) : qd (qd v X) Y = qd v (X ++ Y) := by
  simp only [qd]
  simpa using drop_append_drop v X Y

theorem qd_single (v : List Bool) (b : Bool) : qd v [b] = (v ++ [b]).tail := by
  simp [qd]

theorem qd_of_length {v X : List Bool} (h : v.length = X.length) : qd v X = X := by
  simp [qd, ← h]

@[simp] theorem length_qd (v X : List Bool) : (qd v X).length = v.length := by simp [qd]

theorem tail_append_hd (l : List Bool) : (l ++ [hd l]).tail = l.rotate 1 := by
  cases l with
  | nil => rfl
  | cons a l => simp [hd, List.rotate_cons_succ]

theorem takeD_of_le {n : ℕ} {w : List Bool} (h : w.length ≤ n) :
    takeD n w = w ++ List.replicate (n - w.length) false := by
  have := takeD_add w.length (n - w.length) w
  rw [Nat.add_sub_cancel' h, takeD_of_length, List.drop_length, takeD_nil] at this
  exact this

theorem takeD_append_of_length {x r : List Bool} {K : ℕ} (hx : x.length = K) :
    takeD K (x ++ r) = x := by
  rw [takeD_eq_take (by simp; omega), List.take_append_of_le_length (by omega),
    List.take_of_length_le (by omega)]

theorem takeD_ones_of_le {L n : ℕ} (h : L ≤ n) : takeD L (ones n) = ones L := by
  rw [takeD_eq_take (by simpa using h)]
  simp [ones, List.take_replicate, Nat.min_eq_left h]

/-- **The comparison of a chunk**: a prefix of the cursor equals `w` iff the padded prefix does and
the cursor is long enough. -/
theorem take_eq_iff (c w : List Bool) {L : ℕ} (hw : w.length = L) :
    c.take L = w ↔ (takeD L c = w ∧ takeD L (ones c.length) = ones L) := by
  by_cases hL : L ≤ c.length
  · rw [takeD_eq_take hL, takeD_ones_of_le hL]; simp
  · push Not at hL
    constructor
    · intro h
      have := congrArg List.length h
      simp only [List.length_take] at this; omega
    · rintro ⟨-, h⟩
      rw [takeD_of_le (by simp; omega)] at h
      have h2 := congrArg (fun l => l.getD c.length true) h
      simp only [ones] at h2
      rw [List.getD_append_right _ _ _ _ (by simp)] at h2
      simp [List.getD_eq_getElem?_getD, hL] at h2

/-! ### Digit operations -/

/-- Copy the digits of the second word (a prefix, padded with `false`). -/
theorem carryOp_takeOp' : ∀ (xs ys : List Bool), (carryOp takeOp' xs ys).2 = takeD xs.length ys
  | [], _ => rfl
  | _ :: xs, ys => by
    simp only [carryOp, List.length_cons, takeD]
    rw [carryOp_takeOp' xs ys.tail]
    rfl

/-- A digit operation that ignores the carry acts digitwise. -/
theorem carryOp_pw (f : DigitOp) (g : Bool → Bool → Bool) (hf : ∀ x y c, (f x y c).1 = g x y) :
    ∀ (xs ys : List Bool), (carryOp f xs ys).2 = List.zipWith g xs (takeD xs.length ys)
  | [], _ => rfl
  | x :: xs, ys => by
    simp only [carryOp, List.length_cons, takeD, List.zipWith_cons_cons, hf]
    rw [carryOp_pw f g hf xs ys.tail]
    rfl

/-- `x ↦ 1`. -/
def oneAllOp : DigitOp := fun _ _ _ => (true, false)
/-- `x xor y`. -/
def xorOp : DigitOp := fun x y _ => (xor x y, false)
/-- The suffix disjunction: the carry is `x ∨ c`. -/
def sufOp : DigitOp := fun x _ c => (x || c, x || c)

theorem carryOp_oneAllOp (xs ys : List Bool) : (carryOp oneAllOp xs ys).2 = ones xs.length := by
  rw [carryOp_pw oneAllOp (fun _ _ => true) (fun _ _ _ => rfl)]
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.length_cons, takeD, List.zipWith_cons_cons, ones, List.replicate_succ]
    rw [ih]; rfl

theorem carryOp_sufOp : ∀ (xs ys : List Bool),
    carryOp sufOp xs ys = (xs.any id, sufOr xs)
  | [], _ => rfl
  | x :: xs, ys => by
    simp only [carryOp, carryOp_sufOp xs ys.tail, sufOp, sufOr, List.any_cons, id]

theorem length_sufOr : ∀ x : List Bool, (sufOr x).length = x.length
  | [] => rfl
  | _ :: l => by simp [sufOr, length_sufOr l]

theorem length_takeD' (n : ℕ) (w : List Bool) : (takeD n w).length = n := length_takeD n w

/-- The one-bit results of the machine's flags. -/
theorem decide_eq_ones (x : List Bool) : decide (x = ones x.length) = x.all id := by
  rw [Bool.eq_iff_iff]
  simp [ones, List.eq_replicate_iff, List.all_eq_true]

/-- Clearing the first register of a buffer with a mask. -/
theorem carryOp_andNotOp_mask (y r : List Bool) :
    (carryOp andNotOp (y ++ r) (ones y.length ++ List.replicate r.length false)).2 =
      List.replicate y.length false ++ r := by
  rw [carryOp_pw andNotOp (fun a m => a && !m) (fun _ _ _ => rfl),
    takeD_of_length' (by simp), List.zipWith_append (by simp)]
  congr 1
  · induction y with
    | nil => rfl
    | cons a y ih => simp [ones, List.replicate_succ] at ih ⊢; exact ih
  · induction r with
    | nil => rfl
    | cons a r ih => simp [List.replicate_succ] at ih ⊢; exact ih

/-- Complementing the first register of a buffer with a mask. -/
theorem carryOp_xorOp_mask (y r : List Bool) :
    (carryOp xorOp (y ++ r) (ones y.length ++ List.replicate r.length false)).2 =
      y.map not ++ r := by
  rw [carryOp_pw xorOp (fun a m => xor a m) (fun _ _ _ => rfl),
    takeD_of_length' (by simp), List.zipWith_append (by simp)]
  congr 1
  · induction y with
    | nil => rfl
    | cons a y ih => simp [ones, List.replicate_succ] at ih ⊢; exact ih
  · induction r with
    | nil => rfl
    | cons a r ih => simp [List.replicate_succ] at ih ⊢; exact ih

/-! ### Buffers of registers -/

/-- Every register of `rs` has `K` bits. -/
def Regs (K : ℕ) (rs : List (List Bool)) : Prop := ∀ r ∈ rs, r.length = K

theorem length_flatten_regs {K : ℕ} {rs : List (List Bool)} (h : Regs K rs) :
    rs.flatten.length = rs.length * K := by
  induction rs with
  | nil => simp
  | cons r rs ih =>
    simp only [List.flatten_cons, List.length_append, List.length_cons]
    rw [h r (by simp), ih fun x hx => h x (by simp [hx])]; ring

theorem Regs.append {K : ℕ} {a b : List (List Bool)} (ha : Regs K a) (hb : Regs K b) :
    Regs K (a ++ b) := by
  intro r hr; rcases List.mem_append.mp hr with h | h
  · exact ha r h
  · exact hb r h

theorem Regs.drop {K : ℕ} {a : List (List Bool)} (ha : Regs K a) (j : ℕ) : Regs K (a.drop j) :=
  fun r hr => ha r (List.mem_of_mem_drop hr)

theorem Regs.take {K : ℕ} {a : List (List Bool)} (ha : Regs K a) (j : ℕ) : Regs K (a.take j) :=
  fun r hr => ha r (List.mem_of_mem_take hr)

theorem Regs.map {K : ℕ} {a : List (List Bool)} (f : List Bool → List Bool)
    (hf : ∀ x, x.length = K → (f x).length = K) (ha : Regs K a) : Regs K (a.map f) := by
  intro r hr
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hr
  exact hf x (ha x hx)

/-- The state of a buffer after `j` steps of a pass over its registers. -/
theorem drop_take_succ {α : Type} (l : List α) (j : ℕ) (hj : j < l.length) :
    l.drop j = l[j] :: l.drop (j + 1) ∧ l.take (j + 1) = l.take j ++ [l[j]] :=
  ⟨List.drop_eq_getElem_cons hj, (List.take_concat_get' l j hj).symm⟩

/-- One register in front: rotating the buffer by its width moves it to the back. -/
theorem rotate_flatten_cons {K : ℕ} (x : List Bool) (rs : List (List Bool)) (hx : x.length = K) :
    ((x :: rs).flatten).rotate K = (rs ++ [x]).flatten := by
  rw [List.flatten_cons, ← hx, List.rotate_append_length_eq]; simp

theorem takeD_flatten_cons {K : ℕ} (x : List Bool) (rs : List (List Bool)) (hx : x.length = K) :
    takeD K ((x :: rs).flatten) = x := by
  rw [List.flatten_cons]; exact takeD_append_of_length hx

/-- `red` keeps the width. -/
theorem length_red (x : List Bool) : (red x).length = x.length := by
  unfold red; split_ifs <;> simp

theorem length_negF (x : List Bool) : (negF x).length = x.length := by
  simp [negF, length_red]

theorem red_eq (x : List Bool) :
    red x = if x.all id = true then List.replicate x.length false else x := by
  unfold red; split_ifs <;> simp [List.map_const']

/-- `negrot` keeps the shape of a row. -/
theorem negrot_regs {K : ℕ} {row : List (List Bool)} (h : Regs K row) : Regs K (negrot row) := by
  unfold negrot
  split
  · intro r hr; simp at hr
  · rename_i y hy
    intro r hr
    rcases List.mem_cons.mp hr with rfl | hr
    · rw [length_negF]; exact h y (List.mem_of_getLast? hy)
    · exact h r (List.dropLast_subset _ hr)

theorem length_negrot {row : List (List Bool)} (h : row ≠ []) :
    (negrot row).length = row.length := by
  unfold negrot
  split
  · rename_i hn; simp_all
  · simp only [List.length_cons, List.length_dropLast]
    have := List.length_pos_iff.mpr h; omega

theorem negrot_iter_regs {K : ℕ} {row : List (List Bool)} (h : Regs K row) :
    ∀ j, Regs K (negrot^[j] row)
  | 0 => h
  | j + 1 => by
    rw [Function.iterate_succ_apply']; exact negrot_regs (negrot_iter_regs h j)

theorem negrot_iter_length {N : ℕ} {row : List (List Bool)} (h : row.length = N) (hN : 1 ≤ N) :
    ∀ j, (negrot^[j] row).length = N
  | 0 => h
  | j + 1 => by
    rw [Function.iterate_succ_apply']
    have ih := negrot_iter_length h hN j
    rw [length_negrot (by intro he; rw [he] at ih; simp at ih; omega), ih]

/-- `negrot` on a flattened row: the last register, in front. -/
theorem negrot_split (row : List (List Bool)) (h : row ≠ []) :
    row = row.dropLast ++ [row.getLast h] ∧ negrot row = negF (row.getLast h) :: row.dropLast := by
  refine ⟨(List.dropLast_append_getLast h).symm, ?_⟩
  unfold negrot
  rw [List.getLast?_eq_some_getLast h]

theorem rowsOf_succ (j : ℕ) (r : List (List Bool)) :
    rowsOf (j + 1) r = rowsOf j r ++ [negrot^[j] r] := by
  simp [rowsOf, List.range_succ]

theorem length_rowsOf (N : ℕ) (r : List (List Bool)) : (rowsOf N r).length = N := by
  simp [rowsOf]

/-! ### The check of a chunk -/

/-- **One chunk** whose cells are `(1^(2L) b).tail = 1^(2L-1) b`, on a cursor of `n` cells: the
comparison computed by the machine, then the cursor moves `2L` cells if `g`. -/
def chk (n L : ℕ) (g b : Bool) (s : ES) : ES :=
  ⟨s.bad || (!(decide (takeD (2 * L) s.c = (ones (2 * L) ++ [b]).tail) &&
      decide (takeD (2 * L) (ones n) = ones (2 * L))) && g),
    if g then s.c.rotate (2 * L) else s.c⟩

theorem chk_length (n L : ℕ) (g b : Bool) (s : ES) : (chk n L g b s).c.length = s.c.length := by
  simp only [chk]; split_ifs <;> simp

theorem emit_length (g : Bool) (u : List Bool) (s : ES) : (emit g u s).c.length = s.c.length := by
  simp only [emit, rotL]; split_ifs <;> simp

theorem emits_length : ∀ (l : List (Bool × List Bool)) (s : ES), (emits l s).c.length = s.c.length
  | [], _ => rfl
  | gu :: l, s => by
    show (emits l (emit gu.1 gu.2 s)).c.length = _
    rw [emits_length l, emit_length]

theorem emit_eq_chk {n L : ℕ} (g b : Bool) (u : List Bool) (s : ES) (hn : s.c.length = n)
    (hL : u.length = L) (hu : fr u = (ones (2 * L) ++ [b]).tail) : emit g u s = chk n L g b s := by
  have hlen : ((ones (2 * L) ++ [b]).tail).length = 2 * L := by simp
  have key := take_eq_iff s.c _ hlen
  rw [hn] at key
  simp only [emit, chk, rotL, hL, hu]
  congr 1
  cases g <;> simp [key]

theorem emits_nil (s : ES) : emits [] s = s := rfl

theorem emits_cons (gu : Bool × List Bool) (l : List (Bool × List Bool)) (s : ES) :
    emits (gu :: l) s = emits l (emit gu.1 gu.2 s) := rfl

theorem emits_map {α : Type} (f : α → Bool × List Bool) (l : List α) (s : ES) :
    emits (l.map f) s = l.foldl (fun s a => emit (f a).1 (f a).2 s) s := by
  simp [emits, List.foldl_map]

theorem emits_append (a b : List (Bool × List Bool)) (s : ES) :
    emits (a ++ b) s = emits b (emits a s) := by
  simp [emits, List.foldl_append]

theorem emits_flatMap {α : Type} (f : α → List (Bool × List Bool)) :
    ∀ (l : List α) (s : ES), emits (l.flatMap f) s = l.foldl (fun s a => emits (f a) s) s
  | [], _ => rfl
  | a :: l, s => by
    rw [List.flatMap_cons, emits_append, emits_flatMap f l]; rfl

/-- Folds of length-preserving steps that agree on cursors of `n` cells. -/
theorem foldl_congr_len {α : Type} {n : ℕ} (F G : α → ES → ES)
    (hF : ∀ a s, (F a s).c.length = s.c.length) :
    ∀ (l : List α), (∀ a ∈ l, ∀ s, s.c.length = n → F a s = G a s) →
      ∀ s, s.c.length = n → l.foldl (fun s a => F a s) s = l.foldl (fun s a => G a s) s
  | [], _, _, _ => rfl
  | a :: l, h, s, hs => by
    simp only [List.foldl_cons]
    rw [h a (by simp) s hs]
    exact foldl_congr_len F G hF l (fun x hx => h x (by simp [hx])) _
      (by rw [← h a (by simp) s hs, hF, hs])

theorem foldl_length {α : Type} (F : α → ES → ES) (hF : ∀ a s, (F a s).c.length = s.c.length) :
    ∀ (l : List α) (s : ES), (l.foldl (fun s a => F a s) s).c.length = s.c.length
  | [], _ => rfl
  | a :: l, s => by simp only [List.foldl_cons]; rw [foldl_length F hF l, hF]

/-! ### The model of the pass -/

/-- An entry: a chunk `1111111b` per bit `b` (present while `sufOr` holds), then `1110`. -/
def entM (n : ℕ) (x : List Bool) (s : ES) : ES :=
  chk n 4 true false ((List.zip (sufOr x) x).foldl (fun s p => chk n 8 p.1 p.2 s) s)

/-- A row: its entries, then `10`. -/
def rowM (n : ℕ) (row : List (List Bool)) (s : ES) : ES :=
  chk n 2 true false (row.foldl (fun s x => entM n x s) s)

/-- A ring element: its `N` rows. -/
def blkM (n N : ℕ) (r0 : List (List Bool)) (s : ES) : ES :=
  (rowsOf N (r0.map red)).foldl (fun s row => rowM n row s) s

/-- A (reduced) value: a chunk `1b` per bit, then `0`. -/
def valM (n : ℕ) (x : List Bool) (s : ES) : ES :=
  chk n 1 true false ((List.zip (sufOr x) x).foldl (fun s p => chk n 2 p.1 p.2 s) s)

/-- The whole pass: the ring elements, the closing `0`, the reduced values. -/
def topM (n N : ℕ) (r0s : List (List (List Bool))) (bvs : List (List Bool)) (s : ES) : ES :=
  bvs.foldl (fun s x => valM n (red x) s)
    (chk n 1 true false (r0s.foldl (fun s r0 => blkM n N r0 s) s))

theorem entM_length (n : ℕ) (x : List Bool) (s : ES) : (entM n x s).c.length = s.c.length := by
  rw [entM, chk_length, foldl_length _ (fun _ _ => chk_length _ _ _ _ _)]

theorem rowM_length (n : ℕ) (row : List (List Bool)) (s : ES) :
    (rowM n row s).c.length = s.c.length := by
  rw [rowM, chk_length, foldl_length _ (fun _ _ => entM_length _ _ _)]

theorem blkM_length (n N : ℕ) (r0 : List (List Bool)) (s : ES) :
    (blkM n N r0 s).c.length = s.c.length := by
  rw [blkM, foldl_length _ (fun _ _ => rowM_length _ _ _)]

theorem valM_length (n : ℕ) (x : List Bool) (s : ES) : (valM n x s).c.length = s.c.length := by
  rw [valM, chk_length, foldl_length _ (fun _ _ => chk_length _ _ _ _ _)]

theorem fr_entry (b : Bool) :
    fr [true, true, true, true, true, true, true, b] = (ones (2 * 8) ++ [b]).tail := by
  cases b <;> rfl

theorem fr_value (b : Bool) : fr [true, b] = (ones (2 * 2) ++ [b]).tail := by
  cases b <;> rfl

theorem emits_entryChunks {n : ℕ} (x : List Bool) (s : ES) (hn : s.c.length = n) :
    emits (entryChunks x) s = entM n x s := by
  rw [entryChunks, emits_append, emits_map, emits_cons, emits_nil]
  have h1 := foldl_congr_len (n := n) (fun (p : Bool × Bool) s =>
      emit p.1 [true, true, true, true, true, true, true, p.2] s)
    (fun p s => chk n 8 p.1 p.2 s) (fun _ _ => emit_length _ _ _) (List.zip (sufOr x) x)
    (fun p _ s hs => emit_eq_chk _ _ _ s hs rfl (fr_entry p.2)) s hn
  rw [h1, entM]
  have hl : ((List.zip (sufOr x) x).foldl (fun s p => chk n 8 p.1 p.2 s) s).c.length = n := by
    rw [foldl_length _ (fun _ _ => chk_length _ _ _ _ _), hn]
  exact emit_eq_chk _ _ _ _ hl rfl rfl

theorem emits_row {n : ℕ} (row : List (List Bool)) (s : ES) (hn : s.c.length = n) :
    emits (row.flatMap entryChunks ++ [(true, [true, false])]) s = rowM n row s := by
  rw [emits_append, emits_flatMap]
  have h1 := foldl_congr_len (n := n) (fun x s => emits (entryChunks x) s) (fun x s => entM n x s)
    (fun _ _ => emits_length _ _) row (fun x _ s hs => emits_entryChunks x s hs) s hn
  rw [h1, rowM]
  have hl : (row.foldl (fun s x => entM n x s) s).c.length = n := by
    rw [foldl_length _ (fun _ _ => entM_length _ _ _), hn]
  exact emit_eq_chk _ _ _ _ hl rfl rfl

theorem emits_blockChunks {n : ℕ} (N : ℕ) (r0 : List (List Bool)) (s : ES) (hn : s.c.length = n) :
    emits (blockChunks N r0) s = blkM n N r0 s := by
  rw [blockChunks, emits_flatMap, blkM]
  exact foldl_congr_len (n := n) _ _ (fun _ _ => emits_length _ _) _
    (fun row _ s hs => emits_row row s hs) s hn

theorem emits_bChunks {n : ℕ} (x : List Bool) (s : ES) (hn : s.c.length = n) :
    emits (bChunks x) s = valM n x s := by
  rw [bChunks, emits_append, emits_map, emits_cons, emits_nil]
  have h1 := foldl_congr_len (n := n) (fun (p : Bool × Bool) s => emit p.1 [true, p.2] s)
    (fun p s => chk n 2 p.1 p.2 s) (fun _ _ => emit_length _ _ _) (List.zip (sufOr x) x)
    (fun p _ s hs => emit_eq_chk _ _ _ s hs rfl (fr_value p.2)) s hn
  rw [h1, valM]
  have hl : ((List.zip (sufOr x) x).foldl (fun s p => chk n 2 p.1 p.2 s) s).c.length = n := by
    rw [foldl_length _ (fun _ _ => chk_length _ _ _ _ _), hn]
  exact emit_eq_chk _ _ _ _ hl rfl rfl

/-- **The model is the check pass.** -/
theorem emits_p2chunks (N : ℕ) (r0s : List (List (List Bool))) (bvs : List (List Bool)) (s : ES) :
    emits (p2chunks N r0s bvs) s = topM s.c.length N r0s bvs s := by
  rw [p2chunks, emits_append, emits_append, emits_flatMap, emits_flatMap, topM]
  have h1 := foldl_congr_len (n := s.c.length) _ (fun r0 t => blkM s.c.length N r0 t)
    (fun _ _ => emits_length _ _) r0s (fun r0 _ t ht => emits_blockChunks N r0 t ht) s rfl
  rw [h1]
  have hl : (r0s.foldl (fun t r0 => blkM s.c.length N r0 t) s).c.length = s.c.length :=
    foldl_length _ (fun _ _ => blkM_length _ _ _ _) _ _
  rw [emits_cons, emits_nil, emit_eq_chk _ _ _ _ hl rfl rfl]
  exact foldl_congr_len (n := s.c.length) _ _ (fun _ _ => emits_length _ _) _
    (fun x _ t ht => emits_bChunks (red x) t ht) _ (by rw [chk_length, hl])

theorem checkOk_eq (N : ℕ) (r0s : List (List (List Bool))) (bvs : List (List Bool))
    (cl : List Bool) : checkOk N r0s bvs cl = okOf (topM cl.length N r0s bvs ⟨false, cl⟩) := by
  rw [checkOk, emits_p2chunks]

end Pass2

end SigabaNeo.ComponentMachines.RingParser

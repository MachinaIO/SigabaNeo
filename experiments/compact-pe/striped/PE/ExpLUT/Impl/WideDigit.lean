import PE.ExpLUT.Impl.Short

/-!
# Extracting one wide radix digit

The Component receives binary parameters K, h and i. A deterministic six-tape machine
expands h and i to unary once. It scans past i blocks of h digits, copies one
block from the low end of a saved word, and pads with zeros. A flag computed
while saving the word makes the all-ones input decode to zero. Its running time
is linear in K + h + i + h*i, including the binary-to-unary conversions.
-/

namespace AdvancedCryptography.ExpLUT.Arch.WideDigitTM
open Cslib Turing SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape
open SigabaNeo.ComponentMachines SigabaNeo.ComponentMachines.ExpLUTArith

def value (K h i x : ℕ) := (x % (2^K - 1)) / 2 ^ (h * i) % 2 ^ h

def component : Component where
  name := "WideDigit"
  params := ["K", "h", "i"]
  inputs := [pt "x" 1 "K"]
  outputs := [pt "d" 1 "K"]
  meaning ps xs _ := [[value (par ps 0) (par ps 1) (par ps 2) ((port xs 0).getD 0 0)]]

theorem value_lt (K h i x : ℕ) : value K h i x < 2 ^ h :=
  Nat.mod_lt _ (Nat.two_pow_pos _)

theorem value_le (K h i x : ℕ) : value K h i x ≤ x :=
  (Nat.mod_le _ _).trans ((Nat.div_le_self _ _).trans (Nat.mod_le _ _))

theorem canonical {K x : ℕ} (h i : ℕ) (hx : x < modQ K) :
    value K h i x = x / 2^(h*i) % 2^h := by
  rw [value, Nat.mod_eq_of_lt hx]

theorem radix {K x : ℕ} (h i : ℕ) (hx : x < modQ K) :
    value K h i x = x / (2^h)^i % 2^h := by
  rw [canonical h i hx, pow_mul]

theorem residue {K : ℕ} [NeZero (modQ K)] (h i : ℕ) (x : ZMod (modQ K)) :
    value K h i x.val = ((x.val / (2^h)^i % 2^h : ℕ) : ZMod (modQ K)).val := by
  have hl := (value_le K h i x.val).trans_lt (ZMod.val_lt x)
  rw [ZMod.val_natCast, ← radix h i (ZMod.val_lt x), Nat.mod_eq_of_lt hl]

theorem inputs {ps : List ℕ} {xs : List (List ℕ)} (a : component.Admissible ps xs) :
    ∃ K h i x, ps = [K,h,i] ∧ xs = [[x]] ∧ x < 2^K := by
  obtain ⟨hp, ⟨hl, hs⟩, -⟩ := a
  change ps.length = 3 at hp
  change xs.length = 1 at hl
  match ps, xs, hp, hl with
  | [K,h,i], [X], _, _ =>
    simp [component, pt, Component.env, Size.eval] at hs
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hs.1
    exact ⟨K,h,i,x,rfl,rfl,hs.2 x (by simp)⟩

theorem shaped : component.OutputsShaped := by
  intro ps xs a cs _
  obtain ⟨K,h,i,x,rfl,rfl,hx⟩ := inputs a
  have hv := (value_le K h i x).trans_lt hx
  simp [Component.Shaped, component, pt, Component.env, Size.eval, par, port, hv]

/-! ## Control and elementary motions -/

inductive Q where
  | seek (idx : Bool)
  | borrow (idx : Bool)
  | save (full : Bool)
  | block (full : Bool)
  | skip (full : Bool)
  | back (full : Bool)
  | emit (full : Bool)
  | pad
  deriving DecidableEq, Fintype

abbrev Cell := Option Bool
abbrev Op := Option Cell × SignType
abbrev Cursor := (ℤ → Cell) × ℤ

def stay : Op := (none, 0)
def left : Op := (none, -1)
def right : Op := (none, 1)
def putL (d : Cell) : Op := (some d, -1)
def putR (b : Bool) : Op := (some (some b), 1)
def prev (d : Cell) := if d.isSome then left else stay

/-- In order, the saved word (initially K), h, i, the input/output,
and the unary expansions of h and i. -/
structure Regs (α : Type) where
  src : α
  w : α
  j : α
  dst : α
  width : α
  idx : α

def Regs.get {α} (r : Regs α) : Fin 6 → α :=
  ![r.src, r.w, r.j, r.dst, r.width, r.idx]

def bank {α} (b : Bool) (s w j d u v : α) : Regs α :=
  if b then ⟨s,j,w,d,v,u⟩ else ⟨s,w,j,d,u,v⟩

def after (b : Bool) : Q := if b then .save true else .seek true

def masked (f d : Bool) := if f then false else d

def trans (q : Q) (t : Fin 6 → Cell) : Option Q × Regs Op :=
  match q with
  | .seek b =>
    if (t (if b then 2 else 1)).isSome then
      (some (.seek b), bank b stay right stay stay stay stay)
    else (some (.borrow b), bank b stay left stay stay stay stay)
  | .borrow b =>
    match t (if b then 2 else 1) with
    | some false => (some (.borrow b), bank b stay (putL (some true)) stay stay stay stay)
    | some true => (some (.seek b), bank b stay (putR false) stay stay (putR true) stay)
    | none => (some (after b), bank b stay right stay stay stay stay)
  | .save f =>
    match t 3 with
    | some d => (some (.save (f && d)), ⟨putR d, stay, stay, right, stay, stay⟩)
    | none => (some (.block f), ⟨left, stay, stay, left, left, left⟩)
  | .block f =>
    if (t 5).isSome then (some (.skip f), ⟨stay, stay, stay, stay, stay, putL none⟩)
    else (some (.emit f), ⟨stay, stay, stay, stay, stay, right⟩)
  | .skip f =>
    if (t 4).isSome then (some (.skip f), ⟨prev (t 0), stay, stay, stay, left, stay⟩)
    else (some (.back f), ⟨stay, stay, stay, stay, right, stay⟩)
  | .back f =>
    if (t 4).isSome then
      (some (.back f), ⟨if (t 5).isSome then prev (t 0) else stay, stay, stay, stay, right, stay⟩)
    else (some (.block f), ⟨stay, stay, stay, stay, left, if (t 5).isSome then putL none else stay⟩)
  | .emit f =>
    if (t 4).isSome then
      (some (.emit f), ⟨prev (t 0), stay, stay,
        if (t 3).isSome then putL (some (masked f ((t 0).getD false))) else stay, putL none, stay⟩)
    else (some .pad, ⟨stay, stay, stay, stay, right, stay⟩)
  | .pad =>
    if (t 3).isSome then (some .pad, ⟨prev (t 0), stay, stay, putL (some false), stay, stay⟩)
    else (none, ⟨right, stay, stay, right, stay, stay⟩)

def tm : MultiTapeTM 6 Bool Q :=
  MultiTapeTM.ofTr (.seek false) fun q _ t =>
    ⟨0, (trans q t).2.get, none, (trans q t).1⟩

abbrev R := Regs Cursor
abbrev C := Cfg 6 Bool Q []

def cfg (q : Option Q) (r : R) : C :=
  ⟨q, 1, fun i => (r.get i).1, fun i => (r.get i).2, []⟩

def read (c : Cursor) := c.1 c.2

def move (c : Cursor) (o : Op) : Cursor :=
  ⟨match o.1 with
   | none => c.1
   | some s => Function.update c.1 c.2 s, c.2 + (o.2 : ℤ)⟩

def advance (r : R) (a : Regs Op) : R :=
  ⟨move r.src a.src, move r.w a.w, move r.j a.j, move r.dst a.dst,
    move r.width a.width, move r.idx a.idx⟩

noncomputable def execute (c : C) (n : ℕ) := MultiTapeTM.runFrom (tm := tm) c n

theorem execute_add (c : C) (m n : ℕ) :
    execute c (m+n) = execute (execute c m) n := MultiTapeTM.runFrom_add ..

theorem step (q : Q) (r : R) :
    execute (cfg (some q) r) 1 =
      let a := trans q (fun i => read (r.get i))
      cfg a.1 (advance r a.2) := by
  unfold execute
  rw [MultiTapeTM.runFrom_one, MultiTapeTM.step_of_state (q := q) rfl, tm,
    MultiTapeTM.tr_ofTr]
  rw [show (cfg (some q) r).workTapeSymbols = fun i => read (r.get i) from rfl]
  generalize trans q _ = a
  apply Cfg.ext
  · rfl
  · rfl
  · funext i
    have e : (advance r a.2).get i = move (r.get i) (a.2.get i) := by
      fin_cases i <;> rfl
    simp only [Action.apply, cfg, e, move]
    cases (a.2.get i).1 <;> rfl
  · funext i
    fin_cases i <;> rfl
  · rfl

def word (l : List Bool) (p : ℤ) : Cursor := (tapeOfList l, p)
def fwd (l : List Bool) (n : ℕ) := word l n
def rev (l : List Bool) (n : ℕ) := word l ((n : ℤ) - 1)
def ones (n : ℕ) := List.replicate n true
def uR (n : ℕ) := fwd (ones n) n
def uL (n : ℕ) := rev (ones n) n
def empty := fwd [] 0

@[simp] theorem stay_eq (c : Cursor) : move c stay = c := by
  simp [move, stay]

@[simp] theorem read_fwd (l : List Bool) (n : ℕ) : read (fwd l n) = l[n]? := rfl

@[simp] theorem read_zero (l : List Bool) : read (rev l 0) = none := rfl

@[simp] theorem read_rev (l : List Bool) (n : ℕ) : read (rev l (n+1)) = l[n]? := by
  simp [rev, read, word]

@[simp] theorem right_fwd (l : List Bool) (n : ℕ) :
    move (fwd l n) right = fwd l (n+1) := by simp [move, fwd, word, right]

@[simp] theorem left_fwd (l : List Bool) (n : ℕ) :
    move (fwd l n) left = rev l n := by simp [move, fwd, rev, word, left, sub_eq_add_neg]

@[simp] theorem right_rev (l : List Bool) (n : ℕ) :
    move (rev l n) right = fwd l n := by simp [move, fwd, rev, word, right]

@[simp] theorem left_rev (l : List Bool) (n : ℕ) :
    move (rev l (n+1)) left = rev l n := by simp [move, rev, word, left, sub_eq_add_neg]

theorem update_tape (l r : List Bool) (d : Bool) (v : Cell) (he : v = none → r = []) :
    Function.update (tapeOfList (l ++ d :: r)) (l.length : ℤ) v =
      tapeOfList (l ++ v.toList ++ r) := by
  -- Only replacement or erasure at the right edge will be used.
  funext k
  cases k with
  | negSucc n => simp [tapeOfList]
  | ofNat n =>
    simp only [Function.update_apply, Int.ofNat_eq_natCast, Int.natCast_inj]
    change (if n = l.length then v else (l ++ d :: r)[n]?) = (l ++ v.toList ++ r)[n]?
    rcases lt_trichotomy n l.length with h | rfl | h
    · rw [ite_eq_right h.ne, List.getElem?_append_left h, List.append_assoc, List.getElem?_append_left h]
    · cases v with
      | none => simp [he rfl]
      | some b => simp
    · rw [ite_eq_right (by omega), List.getElem?_append_right h.le, List.append_assoc,
        List.getElem?_append_right h.le]
      rw [show n - l.length = n - l.length - 1 + 1 by omega]
      cases v with
      | none => simp [he rfl]
      | some a => simp

theorem extend_tape (l : List Bool) (b : Bool) :
    Function.update (tapeOfList l) (l.length : ℤ) (some b) = tapeOfList (l ++ [b]) := by
  funext k
  cases k with
  | negSucc n => simp [tapeOfList]
  | ofNat n =>
    simp only [Function.update_apply, Int.ofNat_eq_natCast, Int.natCast_inj]
    change (if n = l.length then some b else l[n]?) = (l ++ [b])[n]?
    rcases lt_trichotomy n l.length with h | rfl | h
    · rw [ite_eq_right h.ne, List.getElem?_append_left h]
    · simp
    · rw [ite_eq_right (by omega), List.getElem?_eq_none h.le, List.getElem?_eq_none (by simp; omega)]

theorem writeR (l r : List Bool) (b : Bool) :
    move (fwd (l ++ r) l.length) (putR b) =
      fwd (l ++ b :: r.tail) (l.length+1) := by
  cases r with
  | nil => simp [move, fwd, word, putR, extend_tape]
  | cons d r =>
    simp [move, fwd, word, putR, update_tape l r d (some b) (by simp)]

theorem writeL (l r : List Bool) (d b : Bool) :
    move (rev (l ++ d :: r) (l.length + 1)) (putL (some b)) =
      rev (l ++ b :: r) l.length := by
  simp [move, rev, word, putL, update_tape l r d (some b) (by simp), sub_eq_add_neg]

@[simp] theorem grow (n : ℕ) : move (uR n) (putR true) = uR (n+1) := by
  have e := extend_tape (ones n) true
  rw [show (ones n).length = n by simp [ones]] at e
  rw [uR, uR, show ones (n+1) = ones n ++ [true] from List.replicate_succ']
  simp [move, fwd, word, putR, e]

@[simp] theorem shrink (n : ℕ) : move (uL (n+1)) (putL none) = uL n := by
  have e := update_tape (ones n) [] true none (by simp)
  rw [show (ones n).length = n by simp [ones]] at e
  simp only [Option.toList_none, List.append_nil] at e
  rw [uL, show ones (n+1) = ones n ++ [true] from List.replicate_succ']
  simp [uL, move, rev, word, putL, e, sub_eq_add_neg]

@[simp] theorem read_uL (n : ℕ) : read (uL (n+1)) = some true := by
  simp [uL, ones]

/-! ## Binary countdown with unary output -/
section Count
variable (b : Bool) (s j d v : Cursor)

def countCfg (b : Bool) (s j d v : Cursor) (q : Q) (c : Cursor) (n : ℕ) :=
  cfg (some q) (bank b s c j d (uR n) v)

local notation "B" => countCfg b s j d v

theorem seek (w : List Bool) (n k : ℕ) (hk : k ≤ w.length) :
    execute (B (.seek b) (fwd w k) n) (w.length - k + 1) =
      B (.borrow b) (rev w w.length) n := by
  induction hk using Nat.decreasingInduction with
  | self =>
    rw [Nat.sub_self, Nat.zero_add]
    unfold countCfg
    rw [step]
    cases b <;> simp [bank, trans, Regs.get, advance]
  | of_succ k hk ih =>
    have he : execute (B (.seek b) (fwd w k) n) 1 =
        B (.seek b) (fwd w (k+1)) n := by
      unfold countCfg
      rw [step]
      cases b <;> simp [bank, trans, Regs.get, advance, List.getElem?_eq_getElem hk]
    rw [show w.length - k + 1 = 1 + (w.length - (k+1) + 1) by omega,
      execute_add, he, ih]

theorem borrow0 (l r : List Bool) (n : ℕ) :
    execute (B (.borrow b) (rev (l ++ false :: r) (l.length+1)) n) 1 =
      B (.borrow b) (rev (l ++ true :: r) l.length) n := by
  unfold countCfg
  rw [step]
  cases b <;> simp [bank, trans, Regs.get, advance, writeL]

theorem borrow1 (l r : List Bool) (n : ℕ) :
    execute (B (.borrow b) (rev (l ++ true :: r) (l.length+1)) n) 1 =
      B (.seek b) (fwd (l ++ false :: r) (l.length+1)) (n+1) := by
  have wr : move (rev (l ++ true :: r) (l.length + 1)) (putR false) =
      fwd (l ++ false :: r) (l.length+1) := by
    rw [show rev (l ++ true :: r) (l.length + 1) = fwd (l ++ true :: r) l.length by
      simp [rev, fwd]]
    exact writeR l (true :: r) false
  unfold countCfg
  rw [step]
  cases b <;> simp [bank, trans, Regs.get, advance, wr]

def zeros (n : ℕ) := List.replicate n false

theorem borrowZeros (l : List Bool) (t n : ℕ) :
    execute (B (.borrow b) (rev (l ++ zeros t) (l.length+t)) n) t =
      B (.borrow b) (rev (l ++ ones t) l.length) n := by
  suffices aux : ∀ (k : ℕ) (r : List Bool),
      execute (B (.borrow b) (rev (l ++ zeros k ++ r) (l.length+k)) n) k =
        B (.borrow b) (rev (l ++ ones k ++ r) l.length) n by
    simpa using aux t []
  intro k
  induction k with
  | zero => intro r; rfl
  | succ k ih =>
    intro r
    rw [show k+1 = 1+k by omega, execute_add, Nat.add_comm 1 k,
      show zeros (k+1) = zeros k ++ [false] from List.replicate_succ',
      show ones (k+1) = ones k ++ [true] from List.replicate_succ']
    have he := borrow0 b s j d v (l ++ zeros k) r n
    rw [List.length_append, show (zeros k).length = k by simp [zeros]] at he
    simp only [List.append_assoc, List.singleton_append] at he ih ⊢
    rw [← Nat.add_assoc l.length k, he, ih]

theorem splitWord (w : List Bool) :
    w = zeros w.length ∨ ∃ l t, w = l ++ true :: zeros t := by
  induction w with
  | nil => exact .inl rfl
  | cons a w ih =>
    rcases ih with h | ⟨l,t,rfl⟩
    · cases a
      · left; simpa [zeros, List.replicate_succ] using h
      · exact .inr ⟨[], w.length, by simp [← h]⟩
    · exact .inr ⟨a :: l,t,rfl⟩

theorem val_dec (l : List Bool) (t : ℕ) :
    bitsVal (l ++ true :: zeros t) = bitsVal (l ++ false :: ones t) + 1 := by
  induction l with
  | nil =>
    have e : bitsVal (ones t) + 1 = 2^t := by
      induction t with
      | zero => rfl
      | succ t ih =>
        simp only [ones, List.replicate_succ, bitsVal, List.length_replicate,
          Bool.toNat_true, one_mul, pow_succ] at *
        omega
    simp [bitsVal, zeros, ones, bitsVal_replicate_false] at e ⊢
    omega
  | cons a l ih =>
    simp only [List.cons_append, bitsVal, List.length_append, List.length_cons]
    rw [ih, show (zeros t).length = (ones t).length by simp [zeros, ones]]
    omega

/-- Counting zero bits pays for all propagation through trailing zeros. -/
theorem countdown (w : List Bool) (n : ℕ) :
    ∃ T, T + w.length = 4 * bitsVal w + 2 * w.count false + 1 ∧
      execute (B (.borrow b) (rev w w.length) n) T =
        B (after b) (fwd (ones w.length) 0) (n + bitsVal w) := by
  induction w using WellFounded.induction (measure (fun w : List Bool => bitsVal w)).wf
      generalizing n with
  | h w ih =>
    rcases splitWord w with e | ⟨l,t,rfl⟩
    · have hz : bitsVal w = 0 := by rw [e]; exact bitsVal_replicate_false _
      have hc : w.count false = w.length := by
        conv => lhs; rw [e]
        simp [zeros]
      refine ⟨w.length+1, by omega, ?_⟩
      have h0 := borrowZeros b s j d v [] w.length n
      simp only [List.nil_append, List.length_nil, Nat.zero_add, ← e] at h0
      rw [execute_add, h0, hz, Nat.add_zero]
      unfold countCfg
      rw [step]
      cases b <;> simp [bank, trans, Regs.get, advance]
    · have he := val_dec l t
      obtain ⟨T,ht,hr⟩ := ih (l ++ false :: ones t)
        (show bitsVal (l ++ false :: ones t) < bitsVal (l ++ true :: zeros t) by omega) (n+1)
      have hlen : (l ++ false :: ones t).length = l.length + 1 + t := by simp [ones]; omega
      have hlen' : (l ++ true :: zeros t).length = l.length + 1 + t := by simp [zeros]; omega
      have hc : (l ++ true :: zeros t).count false + 1 =
          (l ++ false :: ones t).count false + t := by
        have h0 : (ones t).count false = 0 := by
          apply List.count_eq_zero_of_not_mem
          simp [ones]
        simp [zeros, h0]; omega
      refine ⟨t + (1 + ((t+1) + T)), by omega, ?_⟩
      have h0 := borrowZeros b s j d v (l ++ [true]) t n
      simp only [List.length_append, List.length_singleton, List.append_assoc,
        List.singleton_append] at h0
      have hs := seek b s j d v (l ++ false :: ones t) (n+1) (l.length+1) (by omega)
      rw [show (l ++ false :: ones t).length - (l.length+1) = t by omega] at hs
      rw [hlen', execute_add, h0, execute_add, borrow1, execute_add, hs, hr, hlen, he,
        show n + (bitsVal (l ++ false :: ones t) + 1) =
          n + 1 + bitsVal (l ++ false :: ones t) by omega]

def bin (n : ℕ) := Component.bitsBE (Nat.size n) n
def ticks (n : ℕ) := 4*n + 2*(bin n).count false + 2

theorem expand (n : ℕ) :
    execute (B (.seek b) (fwd (bin n) 0) 0) (ticks n) =
      B (after b) (fwd (ones (Nat.size n)) 0) n := by
  obtain ⟨T,ht,hr⟩ := countdown b s j d v (bin n) 0
  have hv : bitsVal (bin n) = n := bitsVal_bitsBE_of_lt (Nat.lt_size_self n)
  have hl : (bin n).length = Nat.size n := Component.length_bitsBE ..
  rw [show ticks n = ((bin n).length - 0 + 1) + T by unfold ticks; omega,
    execute_add, seek _ _ _ _ _ _ _ _ (Nat.zero_le _), hr, hv, hl, Nat.zero_add]

end Count

/-! ## Saving the input and locating the requested block -/

section Scan
variable (w j : Cursor)

def full (l : List Bool) := l.all id

theorem full_iff (l : List Bool) : full l = true ↔ l = ones l.length := by
  induction l with
  | nil => simp [full, ones]
  | cons c l ih =>
    cases c <;> simp [full, ones, List.replicate_succ] at ih ⊢
    exact ih

theorem ones_value (K : ℕ) : bitsVal (ones K) = 2^K - 1 := by
  suffices bitsVal (ones K) + 1 = 2^K by omega
  induction K with
  | zero => rfl
  | succ K ih =>
    simp only [ones, List.replicate_succ, bitsVal, List.length_replicate,
      Bool.toNat_true, one_mul, pow_succ] at *
    omega

theorem masked_bit (K x a : ℕ) (hx : x < 2^K) :
    masked (full (Component.bitsBE K x)) (x.testBit a) = (x % (2^K - 1)).testBit a := by
  have hf : full (Component.bitsBE K x) = true ↔ x = 2^K - 1 := by
    rw [full_iff, Component.length_bitsBE]
    constructor
    · intro e
      simpa [bitsVal_bitsBE_of_lt hx, ones_value] using congrArg bitsVal e
    · intro e
      exact (eq_bitsBE (by simp [ones]) ((ones_value K).trans e.symm)).symm
  unfold masked
  split
  · rename_i h
    rw [hf.mp h, Nat.mod_self, Nat.zero_testBit]
  · rename_i h
    have := mt hf.mpr h
    rw [Nat.mod_eq_of_lt (by omega : x < 2^K-1)]

theorem save (l r k : List Bool) (h i : ℕ) (hk : k.length ≤ r.length) :
    execute (cfg (some (.save (full l))) ⟨fwd (l ++ k) l.length, w, j, fwd (l ++ r) l.length, uR h, uR i⟩)
      (r.length+1) =
    cfg (some (.block (full (l ++ r)))) ⟨rev (l ++ r) (l ++ r).length, w, j, rev (l ++ r) (l ++ r).length,
      uL h, uL i⟩ := by
  induction r generalizing l k with
  | nil =>
    have : k = [] := List.length_eq_zero_iff.mp (by simpa using hk)
    subst k
    rw [List.length_nil, Nat.zero_add, step]
    simp [trans, Regs.get, advance, uL, uR]
  | cons d r ih =>
    rw [List.length_cons, show r.length+1+1 = 1+(r.length+1) by omega, execute_add, step]
    have e := ih (l ++ [d]) k.tail (by simp; simp at hk; omega)
    simp only [List.append_assoc, List.singleton_append, List.length_append,
      List.length_cons, List.length_nil, Nat.zero_add] at e
    simpa [trans, Regs.get, advance, writeR, full] using e

theorem prev_move (l : List Bool) (n : ℕ) (hn : n ≤ l.length) :
    move (rev l n) (prev (read (rev l n))) = rev l (n-1) := by
  cases n with
  | zero => simp [prev]
  | succ n => simp [prev, List.getElem?_eq_getElem (show n < l.length from hn)]

variable (f : Bool)

theorem skip (l : List Bool) (d v : Cursor) (n h a : ℕ)
    (hn : n ≤ l.length) (ha : a ≤ h) :
    execute (cfg (some (.skip f)) ⟨rev l n, w, j, d, rev (ones h) a, v⟩) (a+1) =
    cfg (some (.back f)) ⟨rev l (n-a), w, j, d, fwd (ones h) 0, v⟩ := by
  induction a generalizing n with
  | zero =>
    rw [step]
    simp [trans, Regs.get, advance]
  | succ a ih =>
    rw [show a+1+1 = 1+(a+1) by omega, execute_add, step]
    have e := ih (n-1) (by omega) (by omega)
    rw [show n-1-a = n-(a+1) by omega] at e
    have ht : (ones h)[a]? = some true := by simp [ones, show a < h by omega]
    simpa [trans, Regs.get, advance, ht, prev_move l n hn] using e

/-- When a second block is pending, skip it on the return sweep. -/
theorem back (l : List Bool) (d : Cursor) (n h a i : ℕ) (hn : n ≤ l.length) (ha : a ≤ h) :
    execute (cfg (some (.back f)) ⟨rev l n,w,j,d,fwd (ones h) a,uL i⟩) (h-a+1) =
    cfg (some (.block f)) ⟨rev l (n - (if i = 0 then 0 else h-a)),w,j,d,uL h,uL (i-1)⟩ := by
  have hz : read (uL 0) = none := rfl
  induction ha using Nat.decreasingInduction generalizing n with
  | self =>
    rw [Nat.sub_self, Nat.zero_add, step]
    have he : (ones h)[h]? = none := by simp [ones]
    have hm : move (fwd (ones h) h) left = uL h := left_fwd ..
    cases i <;> simp [trans, Regs.get, advance, he, hz, hm]
  | of_succ a ha ih =>
    have ht : (ones h)[a]? = some true := by simp [ones, show a < h by omega]
    rw [show h-a+1 = 1 + (h-(a+1)+1) by omega, execute_add, step]
    cases i with
    | zero => simpa [trans, Regs.get, advance, ht, hz] using ih n hn
    | succ i =>
      have e := ih (n-1) (by omega)
      simp only [Nat.succ_ne_zero, ↓reduceIte] at e
      rw [show n-1-(h-(a+1)) = n-(h-a) by omega] at e
      simpa [trans, Regs.get, advance, ht, prev_move l n hn] using e

def skipTime (h i : ℕ) := (2*h+3)*((i+1)/2)+1

theorem blocks (l : List Bool) (d : Cursor) (h i n : ℕ) (hn : n ≤ l.length) :
    execute (cfg (some (.block f)) ⟨rev l n,w,j,d,uL h,uL i⟩) (skipTime h i) =
    cfg (some (.emit f)) ⟨rev l (n-h*i),w,j,d,uL h,empty⟩ := by
  induction i using Nat.strong_induction_on generalizing n with
  | ind i ih =>
    cases i with
    | zero =>
      rw [show skipTime h 0 = 1 by simp [skipTime], step]
      simp [trans, Regs.get, advance, uL, empty, ones]
    | succ i =>
      have e1 : execute (cfg (some (.block f)) ⟨rev l n,w,j,d,uL h,uL (i+1)⟩) 1 =
          cfg (some (.skip f)) ⟨rev l n,w,j,d,uL h,uL i⟩ := by
        rw [step]
        simp [trans, Regs.get, advance]
      have et : skipTime h (i+1) = 1 + ((h+1) + ((h-0+1) + skipTime h (i-1))) := by
        unfold skipTime
        rw [show (i+1+1)/2 = (i-1+1)/2+1 by omega, Nat.mul_succ]
        omega
      have es := skip w j f l d (uL i) n h h hn le_rfl
      have er := back w j f l d (n-h) h 0 i (by omega) (by omega)
      have ep : n-h-(if i = 0 then 0 else h-0)-h*(i-1) = n-h*(i+1) := by
        cases i <;> simp [Nat.mul_succ]
        omega
      rw [et, execute_add, e1, execute_add, show uL h = rev (ones h) h from rfl,
        es, execute_add, er, ih (i-1) (by omega) _ (by split <;> omega), ep]
      rfl

end Scan

/-! ## Output invariant

The low a positions of the destination have been replaced with the desired
bits. Both heads stop at the blank just to the left of their words. -/

def mix (K x y a : ℕ) : Cursor :=
  rev ((Component.bitsBE K x).take (K-a) ++ (Component.bitsBE K y).drop (K-a)) (K-a)

theorem digit_at (K x a : ℕ) (ha : a < K) :
    (Component.bitsBE K x)[K-a-1]? = some (x.testBit a) := by
  unfold Component.bitsBE
  rw [List.getElem?_reverse (by simp; omega), List.length_map, List.length_range,
    show K-1-(K-a-1) = a by omega, List.getElem?_map, List.getElem?_range ha]
  rfl

theorem source_bit (K x a : ℕ) (hx : x < 2^K) :
    (read (rev (Component.bitsBE K x) (K-a))).getD false = x.testBit a := by
  by_cases ha : a < K
  · have e := digit_at K x a ha
    obtain ⟨n,hn⟩ : ∃ n, K-a = n+1 := ⟨K-a-1, by omega⟩
    rw [hn, read_rev, show n = K-a-1 by omega, e]
    rfl
  · have hx' : x < 2^a := hx.trans_le (Nat.pow_le_pow_right (by decide) (by omega))
    rw [Nat.sub_eq_zero_of_le (by omega : K ≤ a), read_zero, Nat.testBit_lt_two_pow hx']
    rfl

theorem mix_step (K x y a : ℕ) (ha : a < K) :
    (read (mix K x y a)).isSome = true ∧
    move (mix K x y a) (putL (some (y.testBit a))) = mix K x y (a+1) := by
  let n := K-a-1
  have hn : K-a = n+1 := by unfold n; omega
  have hx := digit_at K x a ha
  have hy := digit_at K y a ha
  have ex : (Component.bitsBE K x).take (n+1) = (Component.bitsBE K x).take n ++ [x.testBit a] := by
    rw [List.take_succ_eq_append_getElem (by simp; omega)]
    have : (Component.bitsBE K x)[n]'(by simp; omega) = x.testBit a :=
      Option.some.inj ((List.getElem?_eq_getElem (by simp; omega)).symm.trans hx)
    rw [this]
  have ey : (Component.bitsBE K y).drop n = y.testBit a :: (Component.bitsBE K y).drop (n+1) := by
    have h : n < (Component.bitsBE K y).length := by simp; omega
    rw [List.drop_eq_getElem_cons h]
    rw [Option.some.inj ((List.getElem?_eq_getElem h).symm.trans hy)]
  have el : ((Component.bitsBE K x).take n).length = n := by simp; omega
  unfold mix
  rw [hn, show K-(a+1) = n by omega, ex, ey, List.append_assoc, List.singleton_append]
  have e := writeL ((Component.bitsBE K x).take n) ((Component.bitsBE K y).drop (n+1))
    (x.testBit a) (y.testBit a)
  rw [el] at e
  refine ⟨?_,e⟩
  rw [read_rev, List.getElem?_append_right el.le, el, Nat.sub_self]
  rfl

theorem mix_end (K x y a : ℕ) (ha : K ≤ a) :
    mix K x y a = rev (Component.bitsBE K y) 0 := by simp [mix, Nat.sub_eq_zero_of_le ha]

theorem emit_write (K x y a : ℕ) :
    move (mix K x y a)
      (if (read (mix K x y a)).isSome then putL (some (y.testBit a)) else stay) =
    mix K x y (a+1) := by
  by_cases ha : a < K
  · rw [(mix_step K x y a ha).1, ite_eq_left rfl, (mix_step K x y a ha).2]
  · rw [mix_end _ _ _ _ (by omega : K ≤ a), mix_end _ _ _ _ (by omega : K ≤ a+1)]
    simp

section Output
variable (w j : Cursor) (K x h i : ℕ)

theorem emit (hx : x < 2^K) (k a : ℕ) (ha : a+k = h) :
    execute (cfg (some (.emit (full (Component.bitsBE K x)))) ⟨rev (Component.bitsBE K x) (K-h*i-a),w,j,
      mix K x (value K h i x) a,uL k,empty⟩) (k+1) =
    cfg (some .pad) ⟨rev (Component.bitsBE K x) (K-h*i-h),w,j,
      mix K x (value K h i x) h,empty,empty⟩ := by
  induction k generalizing a with
  | zero =>
    rw [Nat.add_zero] at ha
    subst a
    rw [step]
    simp [trans, Regs.get, advance, uL, ones, empty]
  | succ k ih =>
    have e := ih (a+1) (by omega)
    have hb : masked (full (Component.bitsBE K x))
        ((read (rev (Component.bitsBE K x) (K-h*i-a))).getD false) = (value K h i x).testBit a := by
      rw [Nat.sub_sub, source_bit _ _ _ hx, masked_bit _ _ _ hx, value, Nat.testBit_mod_two_pow,
        Nat.testBit_div_two_pow, Nat.add_comm a, decide_eq_true (by omega : a < h)]
      rfl
    have hm := prev_move (Component.bitsBE K x) (K-h*i-a) (by simp; omega)
    rw [show k+1+1 = 1+(k+1) by omega, execute_add, step]
    simp [trans, Regs.get, advance, hm, hb, emit_write]
    simpa [Nat.sub_sub, Nat.add_assoc] using e

/-- The source has at most as many digits left as the output. Rewind
it while writing the padding. Both heads end at the left blank. -/
theorem pad (a n : ℕ) (ha : h ≤ a) (hn : n ≤ K-a) :
    execute (cfg (some .pad) ⟨rev (Component.bitsBE K x) n,w,j,mix K x (value K h i x) a,empty,empty⟩)
      (K-a) =
    cfg (some .pad) ⟨rev (Component.bitsBE K x) 0,w,j,rev (Component.bitsBE K (value K h i x)) 0,empty,empty⟩ := by
  generalize hm : K-a = m at hn ⊢
  induction m generalizing a n with
  | zero =>
    rw [mix_end _ _ _ _ (by omega : K ≤ a), show n = 0 by omega]
    rfl
  | succ m ih =>
    have ⟨hr,hw⟩ := mix_step K x (value K h i x) a (by omega)
    have hv := (value_lt K h i x).trans_le (Nat.pow_le_pow_right (by decide) ha)
    rw [Nat.testBit_lt_two_pow hv] at hw
    have hs := prev_move (Component.bitsBE K x) n (by simp; omega)
    rw [show m+1 = 1+m by omega, execute_add, step]
    simpa [trans, Regs.get, advance, hs, hr, hw] using
      ih (a+1) (n-1) (by omega) (by omega) (by omega)

end Output

/-! ## Complete run and exact cost -/

def start (K h i x : ℕ) : R :=
  ⟨fwd (bin K) 0, fwd (bin h) 0, fwd (bin i) 0, fwd (Component.bitsBE K x) 0, empty, empty⟩

def finish (K h i x : ℕ) : R :=
  ⟨fwd (Component.bitsBE K x) 0, fwd (ones (Nat.size h)) 0, fwd (ones (Nat.size i)) 0,
    fwd (Component.bitsBE K (value K h i x)) 0, empty, empty⟩

def last (K h i x : ℕ) : R :=
  ⟨rev (Component.bitsBE K x) 0, fwd (ones (Nat.size h)) 0, fwd (ones (Nat.size i)) 0,
    rev (Component.bitsBE K (value K h i x)) 0, empty, empty⟩

/-- All steps up to the final simultaneous return to position zero. -/
def duration (K h i : ℕ) :=
  ticks h + (ticks i + ((K+1) + (skipTime h i + ((h+1) + (K-h)))))

theorem run (K h i x : ℕ) (hx : x < 2^K) :
    execute (cfg (some (.seek false)) (start K h i x)) (duration K h i) =
      cfg (some .pad) (last K h i x) := by
  let X := Component.bitsBE K x
  let S := fwd (bin K) 0
  let D := fwd X 0
  let W := fwd (ones (Nat.size h)) 0
  let J := fwd (ones (Nat.size i)) 0
  have eh : execute (cfg (some (.seek false)) (start K h i x)) (ticks h) =
      cfg (some (.seek true)) ⟨S,W,fwd (bin i) 0,D,uR h,empty⟩ :=
    expand false S (fwd (bin i) 0) D empty h
  have ei : execute (cfg (some (.seek true)) ⟨S,W,fwd (bin i) 0,D,uR h,empty⟩) (ticks i) =
      cfg (some (.save true)) ⟨S,W,J,D,uR h,uR i⟩ :=
    expand true S W D (uR h) i
  have hl : X.length = K := Component.length_bitsBE ..
  have es := save W J [] X (bin K) h i (by rw [hl]; simp [bin, ArithAddTM.size_le_self])
  simp only [List.nil_append, List.length_nil, hl, show full [] = true from rfl] at es
  have eb := blocks W J (full X) X (rev X K) h i K hl.ge
  have ee := emit W J K x h i hx h 0 (by omega)
  have em : mix K x (value K h i x) 0 = rev X K := by
    unfold mix
    rw [Nat.sub_zero, List.take_of_length_le (by simp), List.drop_eq_nil_of_le (by simp),
      List.append_nil]
  rw [em, Nat.sub_zero] at ee
  rw [duration, execute_add, eh, execute_add, ei]
  change execute (cfg (some (.save true)) ⟨fwd (bin K) 0,W,J,fwd X 0,uR h,uR i⟩) _ = _
  rw [execute_add, es, execute_add, eb, execute_add, ee,
    pad W J K x h i h _ le_rfl (by omega)]
  rfl

def steps (ps : List ℕ) := duration (par ps 0) (par ps 1) (par ps 2) + 1

def cost : Size := .add (.add "K" "h") (.add "i" (.mul "h" "i"))

theorem ticks_bound (n : ℕ) : 4*n + 2 ≤ ticks n ∧ ticks n ≤ 6*n + 2 := by
  have e : (bin n).count false ≤ n :=
    List.count_le_length.trans (by simp [bin, ArithAddTM.size_le_self])
  unfold ticks
  omega

theorem bounds (K h i : ℕ) :
    K+h+(i+h*i) ≤ duration K h i + 1 ∧
    duration K h i + 1 ≤ 12 * (K+h+(i+h*i)+1) := by
  have eh := ticks_bound h
  have ei := ticks_bound i
  have hm := Nat.mul_le_mul_left h (show i ≤ 2*((i+1)/2) by omega)
  rw [← Nat.mul_assoc, Nat.mul_comm h 2, Nat.mul_assoc] at hm
  have hu := Nat.mul_le_mul_left h (show (i+1)/2 ≤ i by omega)
  unfold duration skipTime
  rw [Nat.add_mul, Nat.mul_assoc 2 h _]
  omega

/-- In the radix schedule each valid scalar call takes linear time in K. -/
theorem scheduled (h τ i : ℕ) (hh : 0 < h) (hi : i < τ) :
    2*(h*τ)+8 ≤ steps [h*τ,h,i] ∧ steps [h*τ,h,i] ≤ 11*(h*τ+1) := by
  have eh := ticks_bound h
  have ei := ticks_bound i
  have h1 : i ≤ h*i := Nat.le_mul_of_pos_left _ hh
  have h2 := Nat.mul_le_mul_left h (show i+1 ≤ τ from hi)
  rw [Nat.mul_succ] at h2
  have hlo := Nat.mul_le_mul_left h (show i ≤ 2*((i+1)/2) by omega)
  have hhi := Nat.mul_le_mul_left h (show 2*((i+1)/2) ≤ i+1 by omega)
  rw [← Nat.mul_assoc, Nat.mul_comm h 2, Nat.mul_assoc] at hlo hhi
  rw [Nat.mul_succ] at hhi
  change 2*(h*τ)+8 ≤ duration (h*τ) h i + 1 ∧ duration (h*τ) h i + 1 ≤ _
  unfold duration skipTime
  rw [Nat.add_mul, Nat.mul_assoc 2 h _]
  omega

theorem tight :
    ∃ C, 0 < C ∧ ∀ ps, ps.length = component.params.length →
      steps ps ≤ C * (cost.eval 0 (component.env ps) + 1) ∧
      cost.eval 0 (component.env ps) ≤ C * steps ps := by
  refine ⟨12, by decide, ?_⟩
  intro ps hp
  change ps.length = 3 at hp
  match ps, hp with
  | [K,h,i], _ =>
    have ⟨lo,hi⟩ := bounds K h i
    change duration K h i + 1 ≤ 12 * (K+h+(i+h*i)+1) ∧
      K+h+(i+h*i) ≤ 12 * (duration K h i + 1)
    omega

def result (K h i x : ℕ) : ComponentMachines.Store 6 :=
  ![Component.bitsBE K x, ones (Nat.size h), ones (Nat.size i),
    Component.bitsBE K (value K h i x), [], []]

theorem initial (K h i x : ℕ) :
    wordsCfg [] (some tm.q₀) (component.inputStore 6 [K,h,i] [[x]]) [] =
      cfg (some (.seek false)) (start K h i x) := by
  apply Cfg.ext
  · rfl
  · rfl
  · funext k
    fin_cases k <;> try rfl
    change tapeOfList (Component.bitsBE K x ++ []) = tapeOfList (Component.bitsBE K x)
    rw [List.append_nil]
  · funext k
    fin_cases k <;> rfl
  · rfl

theorem final_cfg (K h i x : ℕ) :
    cfg none (finish K h i x) = wordsCfg [] none (result K h i x) [] := by
  apply Cfg.ext
  · rfl
  · rfl
  · funext k
    fin_cases k <;> rfl
  · funext k
    fin_cases k <;> rfl
  · rfl

theorem det (K h i x : ℕ) (hx : x < 2^K) :
    DetRun tm (component.inputStore 6 [K,h,i] [[x]]) (steps [K,h,i]) (result K h i x) := by
  let c := cfg (some (.seek false)) (start K h i x)
  have he : execute c (duration K h i + 1) = wordsCfg [] none (result K h i x) [] := by
    rw [execute_add, show execute c (duration K h i) = _ from run K h i x hx, step]
    simpa [trans, Regs.get, advance, finish, last] using final_cfg K h i x
  unfold DetRun
  rw [initial]
  refine ⟨⟨?_,?_⟩,he⟩
  · change (execute c (duration K h i + 1)).state = none
    rw [he]; rfl
  · intro t ht halt
    have hle : t ≤ duration K h i := Nat.le_of_lt_succ ht
    have e := MultiTapeTM.runFrom_eq_of_halt tm c hle halt
    have e' : (execute c (duration K h i)).state = none := (congrArg Cfg.state e).trans halt
    rw [show execute c (duration K h i) = _ from run K h i x hx] at e'
    contradiction

theorem implements :
    (toComponent (MultiTapePTM.ofDeterministic tm : PM 6 _)).Implements component steps := by
  refine implements_det tm component steps (fun _ => rfl) ?_
  intro ps xs a
  obtain ⟨K,h,i,x,rfl,rfl,hx⟩ := inputs a
  refine ⟨_, det K h i x hx, ?_⟩
  intro k hk
  fin_cases k <;> first | rfl | simp at hk
  change Component.bitsBE K (value K h i x) = Component.bitsBE K (value K h i x) ++ []
  rw [List.append_nil]

end AdvancedCryptography.ExpLUT.Arch.WideDigitTM

namespace AdvancedCryptography.ExpLUT.Arch
open SigabaNeo.Circuit SigabaNeo.ComponentMachines WideDigitTM

def WideDigit := WideDigitTM.component

noncomputable def WideDigit.tm : Impl WideDigit where
  label := "tm"
  cost := WideDigitTM.cost
  steps := WideDigitTM.steps
  size := 6 * Fintype.card Q * 3 ^ 6 * ComponentMachine.entryBits 6 (Fintype.card Q)
  shaped := WideDigitTM.shaped
  machine := ⟨_, WideDigitTM.implements, show (4 : ℕ) ≤ 6 by decide,
    by rw [descLen_toComponent]⟩
  tight := WideDigitTM.tight

end AdvancedCryptography.ExpLUT.Arch

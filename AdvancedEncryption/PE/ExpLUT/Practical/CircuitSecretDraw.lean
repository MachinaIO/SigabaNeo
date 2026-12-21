import PE.ExpLUT.Practical.GateProgram
import PE.ExpLUT.Practical.CoinLoader
import PE.ExpLUT.Practical.FiniteCore

open AdvancedEncryption.ExpLUT.Practical

namespace ExpLUTSaved
open CoinLoader.Gates
noncomputable section
variable {s : Stage}
def stateBound (C : Circuit s) := 2*(s.coinCount+1) + bound C * 2

def costBound (C : Circuit s) :=
  s.coinCount + (s.coinCount + 2 + bound C) + 6 * stateBound C * 3 * (8 + stateBound C)

theorem cost_le (C : Circuit s) : (program C).compile.cost ≤ costBound C :=
  Nat.add_le_add (resources C).1 (resources C).2.2

end
end ExpLUTSaved

/-! Encryption's ternary secret draw. Each coefficient gets 128 reserved
64-bit words, in MSB order. At modulus three the rejection threshold is one.
Once a nonzero word has been seen, masking the remaining words to zero leaves
the residue unchanged at each word boundary since 2^64 = 1 modulo three.
The proof index a is mathematical. Only three scratch cells are addressed. -/
namespace ExpLUTSaved.Secret
open SigabaNeo Cslib Turing CoinLoader.Gates
noncomputable section
set_option maxHeartbeats 1200000

def value (a : ℕ) (bs : List Bool) : ℕ := bs.foldl (fun n b => 2*n+b.toNat) a

def attempt (c : List Bool) (start i : ℕ) : Option ℕ :=
  let a := value 0 (FinitePE.slot c (start+64*i) 64)
  if a < 2^64 % 3 then none else some (a % 3)

def bounded3 (c : List Bool) (start : ℕ) :=
  (List.range 128).findSome? (attempt c start)

/-- The code 11 denotes failure. Valid residues have their two-bit binary code. -/
def tag : Option ℕ → List Bool
  | none => [true,true]
  | some a => [decide (a = 2), decide (a = 1)]

private def residue (a : ℕ) : Option Bool :=
  if a % 3 = 0 then none else some (decide (a % 3 = 2))

private def digit : Option Bool → ℕ
  | none => 0
  | some false => 1
  | some true => 2

private theorem digit_residue (a : ℕ) : digit (residue a) = a % 3 := by
  have h : a % 3 = 0 ∨ a % 3 = 1 ∨ a % 3 = 2 := by omega
  rcases h with h|h|h <;> simp [residue, h, digit]

private theorem shift (a b : ℕ) :
    residue (2 * digit (residue a) + b) = residue (2*a+b) := by
  rw [digit_residue]
  have h : (2*(a%3)+b)%3 = (2*a+b)%3 := by omega
  simp only [residue,h]

private def answer (a : ℕ) : Option ℕ := if a = 0 then none else some (a%3)

variable {m : ℕ} {c x : List Bool}

private def reg (m : ℕ) : Fin (m+3) := ⟨m,by omega⟩
private def flag (m : ℕ) : Fin (m+3) := ⟨m+1,by omega⟩
private def lock (m : ℕ) : Fin (m+3) := ⟨m+2,by omega⟩

private def bit (m i : ℕ) : List (Gate (m+3)) :=
  [⟨lock m, fun _ _ d => { acc := !(d.getD false) }⟩,
   ⟨⟨min i m, by omega⟩, fun b _ d => { acc := b && d.getD false }⟩,
   ⟨reg m, fun b _ d => { acc := b, write := some (residue (2*digit d+b.toNat)) }⟩,
   ⟨flag m, fun b _ d => { acc := b, write := some (some (d.getD false || b)) }⟩]

private def scan (m : ℕ) : ℕ → ℕ → List (Gate (m+3))
  | _, 0 => []
  | i, n+1 => bit m i ++ scan m (i+1) n

private def save (m : ℕ) : List (Gate (m+3)) :=
  [⟨flag m, fun _ _ d => { acc := d.getD false }⟩,
   ⟨lock m, fun b _ _ => { acc := b, write := some (some b) }⟩]

private def trial (m start i : ℕ) := scan m (start+64*i) 64 ++ save m

private def reset (m : ℕ) : List (Gate (m+3)) :=
  [reg m, flag m, lock m].map fun i => ⟨i, fun _ _ _ => { acc := false, write := some none }⟩

private def finish (m : ℕ) : List (Gate (m+3)) :=
  [⟨lock m, fun _ _ d => { acc := d.getD false }⟩,
   ⟨reg m, fun b _ d => { acc := b, emit := some (!b || decide (digit d = 2)) }⟩,
   ⟨reg m, fun b _ d => { acc := b, emit := some (!b || decide (digit d = 1)) }⟩]

def draw (m start : ℕ) :=
  reset m ++ (List.range 128).flatMap (trial m start) ++ finish m

private def Data (c : List Bool) (s : Store) : Prop :=
  ∀ i : ℕ, i < c.length → s.mem i = c[i]?

private structure Inv (c : List Bool) (o : List Bool) (s : Store) (a : ℕ) (l : Bool) : Prop where
  data : Data c s
  out : s.out = o
  num : s.mem c.length = residue a
  anyBit : (s.mem ↑(c.length+1)).getD false = (a != 0)
  frozen : (s.mem ↑(c.length+2)).getD false = l

variable {s : Store} {o : List Bool} {a : ℕ} {l : Bool}

private theorem bit_ok (x : List Bool) (h : Inv c o s a l) (i : ℕ) (hi : i < c.length) :
    Inv c o ((bit c.length i).foldl (evalGate x) s)
      (2*a + ((!l && c[i])).toNat) l := by
  have hi' := h.data i hi
  rw [List.getElem?_eq_getElem hi] at hi'
  have hf := h.anyBit
  have hl := h.frozen
  push_cast at hf hl
  constructor
  · intro j hj
    simp [bit, evalGate, update, reg, flag, lock,
      show (j : ℤ) ≠ c.length by omega, show (j : ℤ) ≠ c.length+1 by omega, h.data j hj]
  · simp [bit, evalGate, update, h.out]
  · simp [bit, evalGate, update, reg, flag, lock,
      min_eq_left hi.le, hi', hl, h.num, shift]
  · have hv (b : Bool) : ((a != 0) || b) = (2*a+b.toNat != 0) := by
      cases b <;> apply Bool.eq_iff_iff.mpr <;> simp
    simp [bit, evalGate, update, reg, flag, lock,
      min_eq_left hi.le, hi', hl, hf, hv]
  · simp [bit, evalGate, update, reg, flag, lock, hl]

private theorem scan_ok (x : List Bool) (h : Inv c o s a l) (i n : ℕ)
    (hi : i+n ≤ c.length) :
    Inv c o ((scan c.length i n).foldl (evalGate x) s)
      (if l then a * 2^n else value a (FinitePE.slot c i n)) l := by
  induction n generalizing i s a with
  | zero => simpa [scan, value, FinitePE.slot] using h
  | succ n ih =>
    have hi' : i < c.length := by omega
    rw [scan, List.foldl_append]
    have hr := ih (bit_ok x h i hi') (i+1) (by omega)
    cases l
    · rw [FinitePE.slot, List.drop_eq_getElem_cons hi', List.take_succ_cons]
      simpa [value, FinitePE.slot] using hr
    · simpa [pow_succ, Nat.mul_assoc, Nat.mul_comm, Nat.mul_left_comm] using hr

private theorem save_ok (x : List Bool) (h : Inv c o s a l) :
    Inv c o ((save c.length).foldl (evalGate x) s) a (a != 0) := by
  have hf := h.anyBit
  push_cast at hf
  constructor
  · intro j hj
    simp [save, evalGate, update, flag, lock,
      show (j : ℤ) ≠ c.length+2 by omega, h.data j hj]
  · simp [save, evalGate, update, h.out]
  · simp [save, evalGate, update, flag, lock, h.num]
  · simp [save, evalGate, update, flag, lock, hf]
  · simp [save, evalGate, update, flag, lock, hf]

private theorem trial_ok (x : List Bool) (start i : ℕ) (hi : start+64*i+64 ≤ c.length)
    (h : Inv c o s a (a != 0)) :
    ∃ b, Inv c o ((trial c.length start i).foldl (evalGate x) s) b (b != 0) ∧
      answer b = (answer a).or (attempt c start i) := by
  unfold trial
  rw [List.foldl_append]
  refine ⟨_, save_ok x (scan_ok x h _ _ hi), ?_⟩
  have hr : 2^64 % 3 = (1 : ℕ) := by decide
  by_cases ha : a = 0
  · simp [ha, answer, attempt]
  · have hm : a * 2^64 % 3 = a % 3 := by rw [Nat.mul_mod, hr, mul_one, Nat.mod_mod]
    simp [answer, ha]
    exact hm

private theorem trials_ok (x : List Bool) (start : ℕ) (is : List ℕ)
    (hi : ∀ i ∈ is, start+64*i+64 ≤ c.length) (h : Inv c o s a (a != 0)) :
    ∃ b, Inv c o ((is.flatMap (trial c.length start)).foldl (evalGate x) s) b (b != 0) ∧
      answer b = (answer a).or (is.findSome? (attempt c start)) := by
  induction is generalizing a s with
  | nil => exact ⟨_,h, by simp⟩
  | cons i is ih =>
    rw [List.flatMap_cons, List.foldl_append]
    obtain ⟨v,hv,e⟩ := trial_ok x start i (hi i (by simp)) h
    obtain ⟨b,hb,e'⟩ := ih (fun j hj => hi j (by simp [hj])) hv
    refine ⟨b,hb,?_⟩
    rw [e', e, List.findSome?_cons]
    cases answer a <;> cases attempt c start i <;> rfl

private theorem reset_ok (x : List Bool) (h : Data c s) :
    Inv c s.out ((reset c.length).foldl (evalGate x) s) 0 false := by
  constructor
  · intro j hj
    simp [reset, reg, flag, lock, evalGate, update,
      show (j : ℤ) ≠ c.length by omega, show (j : ℤ) ≠ c.length+1 by omega,
      show (j : ℤ) ≠ c.length+2 by omega, h j hj]
  all_goals simp [reset, reg, flag, lock, evalGate, update, residue]

private theorem finish_ok (x : List Bool) (h : Inv c o s a (a != 0)) :
    let z := (finish c.length).foldl (evalGate x) s
    Data c z ∧ z.out = o ++ tag (answer a) := by
  have hl := h.frozen
  push_cast at hl
  exact ⟨h.data, by
    by_cases ha : a = 0 <;>
      simp [finish, reg, lock, evalGate, update, h.out, h.num, digit_residue, hl, ha, answer, tag]⟩

private theorem draw_ok (x : List Bool) (start : ℕ) (hi : start+8192 ≤ c.length)
    (h : Data c s) :
    let z := (draw c.length start).foldl (evalGate x) s
    Data c z ∧ z.out = s.out ++ tag (bounded3 c start) := by
  unfold draw
  rw [List.foldl_append, List.foldl_append]
  obtain ⟨a,ha,e⟩ := trials_ok x start (List.range 128)
    (fun i hi' => by rw [List.mem_range] at hi'; omega) (reset_ok x h)
  have eq : answer a = bounded3 c start := e
  rw [← eq]
  exact finish_ok x ha

private theorem scan_length (m i n : ℕ) : (scan m i n).length = 4*n := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [scan, List.length_append, ih]; simp [bit]; omega

private theorem draw_aux (m start : ℕ) (js : List ℕ) :
    (reset m ++ js.flatMap (trial m start) ++ finish m).length = 3 + 258 * js.length + 3 := by
  have ht (is : List ℕ) : (is.flatMap (trial m start)).length = 258*is.length := by
    induction is with
    | nil => rfl
    | cons i is ih =>
      rw [List.flatMap_cons, List.length_append, ih, trial, List.length_append, scan_length]
      simp [save]; omega
  rw [List.length_append, List.length_append, ht]
  rfl

theorem draw_length (m start : ℕ) : (draw m start).length = 33030 := by
  have h := draw_aux m start (List.range 128)
  rw [List.length_range] at h
  exact h

def gates (m : ℕ) (is : List ℕ) := is.flatMap fun i => draw m (i*8192)
def output (c : List Bool) (is : List ℕ) := is.flatMap fun i => tag (bounded3 c (i*8192))

private theorem gates_ok (x : List Bool) (is : List ℕ) (h : Data c s)
    (hi : ∀ i ∈ is, i*8192+8192 ≤ c.length) :
    ((gates c.length is).foldl (evalGate x) s).out = s.out ++ output c is := by
  unfold gates output
  induction is generalizing s with
  | nil => simp
  | cons i is ih =>
    have ok := draw_ok x (i*8192) (hi i (by simp)) h
    rw [List.flatMap_cons, List.foldl_append, ih ok.1 (fun j hj => hi j (by simp [hj])),
      ok.2, List.append_assoc, List.flatMap_cons]

theorem gates_length (m : ℕ) (is : List ℕ) : (gates m is).length = is.length * 33030 := by
  unfold gates
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons, List.length_append, draw_length, ih, List.length_cons, Nat.succ_mul,
      Nat.add_comm]

theorem output_length (c : List Bool) (is : List ℕ) : (output c is).length = is.length * 2 := by
  have h (v : Option ℕ) : (tag v).length = 2 := by cases v <;> rfl
  unfold output
  induction is with
  | nil => rfl
  | cons i is ih =>
    rw [List.flatMap_cons, List.length_append, h, ih, List.length_cons, Nat.succ_mul,
      Nat.add_comm]

/-- The suffix of length extra is reserved for later noise draws. -/
def stage (n extra : ℕ) : Stage where
  inputBound := 0
  coinCount := n*8192+extra
  outputBound := n*2
  eval _ c := output c (List.range n)
  bounded _ c := by rw [output_length, List.length_range]

def circuit (n extra : ℕ) : Circuit (stage n extra) where
  cells := n*8192+extra+3
  gates := gates (n*8192+extra) (List.range n)
  computes x c _ hc := by
    change c.length = n*8192+extra at hc
    change eval x (gates (n*8192+extra) (List.range n)) c = output c (List.range n)
    rw [← hc]
    have h : Data c { mem := tapeOfList c } := fun i _ => tapeOfList_ofNat c i
    exact (gates_ok x (List.range n) h (fun i hi => by rw [List.mem_range] at hi; omega)).trans
      (List.nil_append _)

theorem gate_count (n extra : ℕ) : (circuit n extra).gates.length = n * 33030 := by
  change (gates _ _).length = _
  rw [gates_length, List.length_range]

theorem poly {extra : ℕ → ℕ} {d : ℕ} (he : PolyCost extra d) :
    PolyCost (fun i => (program (circuit i (extra i))).compile.cost)
      (max (max (max 1 d) (1 + max 1 d)) (max (max 1 d) (1 + max 1 d) +
        max (max 1 d) (1 + max 1 d))) := by
  have hm := (PolyCost.index.mul (PolyCost.const 8192)).add he
  have hg : PolyCost (fun i => (circuit i (extra i)).gates.length) 1 := by
    simp only [gate_count]
    exact PolyCost.index.mul (PolyCost.const 33030)
  have hc : PolyCost (fun i => (circuit i (extra i)).cells) (max 1 d) := by
    change PolyCost (fun i => i*8192 + extra i + 3) _
    simpa only [id_eq, Nat.add_zero, Nat.max_zero] using hm.add (PolyCost.const 3)
  exact polynomial (fun i => circuit i (extra i)) hg hc hm

end
end ExpLUTSaved.Secret

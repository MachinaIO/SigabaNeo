import PE.GrowingBranchingProgram
import PE.ExpLUT.Dims

/-!
# The problem's predicates as the scheme's branching programs

At a positive index `κ = t + 1`, a predicate of the problem is a layered program
`F : Growing.Program S (t + 1)` (`t` transition layers reading the bytes `x₀, …, x_{t−1}`, then an
output layer reading `x_t`), given by its canonical table word `Growing.tableWord`
(`layerTableWord`): for each layer `i < t` and address `u < W = 2^{addr S}` the next state in
`addr S` bits, then for each address the output bit. The address of a state `z` and a byte `a` is
`u = z + S a` (`tableIndex`), which is also the lookup index of the scheme's tables
(`BP.table i u = f_i(u mod S, u / S)`).

* `bp hS F : BP (Pos (t + 1))`: length `t + 1`, width `S`, alphabet `256`, read map `i ↦ i`,
  and `f_i(z, a) = tableEntry i ((z + S a) mod W)` (the canonical entry at the address, also on
  padded addresses);
* `attr x : Pos κ → ℕ`: the byte values of the attribute;
* `bpOfWord S t w`: the same program read off any word `w` (total), with
  **`bpOfWord_tableWord : bpOfWord S t (tableWord hS (t + 1) F) = bp hS F`**; its lookup tables are
  read at the address directly (`table_bpOfWord_lt`, `table_bpOfWord_last`), so the circuit computes
  the lookup coefficients from the word bits;
* **`bp_wf`**: `(bp hS F).WF (2^{addr S})`, and `bpOfWord_wf` for every word;
* **`eval_bp`**: `(bp hS F).eval (attr x) = if Growing.output hS (t+1) F x then 1 else 0`; so the
  scheme decrypts (`F(x) = 0`) exactly for the authorized pairs (output `false`,
  `eval_bp_eq_zero_iff`).
-/

namespace AdvancedCryptography.ExpLUT.Predicate

open AdvancedCryptography.PE.BranchingProgram Dim

variable {S : ℕ}

/-- The lookup width `W = 2^{addr S}`. -/
abbrev Wd (S : ℕ) : ℕ := 2 ^ addr S

theorem addr_eq (S : ℕ) : addr S = Growing.tableAddress S := rfl

theorem S_mul_le_W (S : ℕ) : S * 256 ≤ Wd S := Nat.le_pow_clog (by decide) _

theorem Wd_pos (S : ℕ) : 0 < Wd S := Nat.two_pow_pos _

/-- The attribute as byte values. -/
def attr {κ : ℕ} (x : Growing.Attribute κ) : Pos κ → ℕ := fun i => (x i).val

theorem attr_lt {κ : ℕ} (x : Growing.Attribute κ) (i : Pos κ) : attr x i < 256 := (x i).isLt

/-- The read map: step `i` reads byte `i` (`i mod κ` past the end). -/
def readMap (t : ℕ) (i : ℕ) : Pos (t + 1) := ⟨i % (t + 1), Nat.mod_lt _ (Nat.succ_pos t)⟩

/-- **The branching program read off a word** (total): transitions from the `addr S`-bit blocks
(least significant first, reduced mod `S`), the output from the output bits, at the address
`(z + S a) mod W`. -/
def bpOfWord (S t : ℕ) (w : List Bool) : BP (Pos (t + 1)) where
  T := t + 1
  w := S
  nsym := 256
  read := readMap t
  step i z a :=
    if i < t then
      SigabaNeo.Lattices.Algo.val
        ((w.drop (addr S * (Wd S * i + (z + S * a) % Wd S))).take (addr S)) % S
    else if (w.drop (addr S * Wd S * t)).getD ((z + S * a) % Wd S) false then 1 else 0

/-- **The branching program of a predicate**: the canonical entry at the address. -/
def bp (hS : 0 < S) {t : ℕ} (F : LayeredProgram (Symbol w8) S t) : BP (Pos (t + 1)) where
  T := t + 1
  w := S
  nsym := 256
  read := readMap t
  step i z a := Growing.tableEntry hS F i ((z + S * a) % Wd S)

theorem tableEntry_lt (hS : 0 < S) {t : ℕ} (F : LayeredProgram (Symbol w8) S t) {i : ℕ} (hi : i < t)
    (u : ℕ) : Growing.tableEntry hS F i u < S := by
  simp only [Growing.tableEntry, dite_eq_left hi]
  exact Fin.isLt _

theorem tableEntry_ge (hS : 0 < S) {t : ℕ} (F : LayeredProgram (Symbol w8) S t) {i : ℕ} (hi : t ≤ i)
    (u : ℕ) : Growing.tableEntry hS F i u = Growing.tableEntry hS F t u := by
  simp only [Growing.tableEntry, dite_eq_right (Nat.lt_irrefl t), dite_eq_right (by omega : ¬i < t)]

theorem tableEntry_out_le (hS : 0 < S) {t : ℕ} (F : LayeredProgram (Symbol w8) S t) (u : ℕ) :
    Growing.tableEntry hS F t u = 0 ∨ Growing.tableEntry hS F t u = 1 := by
  simp only [Growing.tableEntry, dite_eq_right (Nat.lt_irrefl t)]
  split_ifs <;> simp

/-- **The word of a predicate gives its branching program.** -/
theorem bpOfWord_tableWord (hS : 0 < S) {t : ℕ} (F : LayeredProgram (Symbol w8) S t) :
    bpOfWord S t (Growing.tableWord hS (t + 1) F) = bp hS F := by
  let G := F
  have hw : Growing.tableWord hS (t + 1) F = Growing.layerTableWord hS G := rfl
  have hstep : (bpOfWord S t (Growing.tableWord hS (t + 1) F)).step = (bp hS F).step := by
    funext i z a
    have hu : (z + S * a) % Wd S < 2 ^ Growing.tableAddress S := Nat.mod_lt _ (Wd_pos S)
    show (if i < t then _ else _) = Growing.tableEntry hS G i ((z + S * a) % Wd S)
    rw [hw]
    simp only [Wd, addr_eq] at hu ⊢
    by_cases hi : i < t
    · rw [if_pos hi, Growing.layerTable_transition hS G hi hu,
        Nat.mod_eq_of_lt (tableEntry_lt hS F hi _)]
    · rw [if_neg hi, tableEntry_ge hS F (by omega)]
      simp only [Growing.layerTable_output hS G _ hu]
      rcases tableEntry_out_le hS F ((z + S * a) % 2 ^ Growing.tableAddress S) with h | h
      · have h' : Growing.tableEntry hS G t ((z + S * a) % 2 ^ Growing.tableAddress S) = 0 := h
        simp only [h']; simp; exact h.symm
      · have h' : Growing.tableEntry hS G t ((z + S * a) % 2 ^ Growing.tableAddress S) = 1 := h
        simp only [h']; simp; exact h.symm
  unfold bpOfWord bp
  congr 1

/-- **The lookup tables are read at the address** (transition layers). -/
theorem table_bpOfWord_lt (t : ℕ) (w : List Bool) {i u : ℕ} (hi : i < t) (hu : u < Wd S) :
    (bpOfWord S t w).table i u =
      SigabaNeo.Lattices.Algo.val ((w.drop (addr S * (Wd S * i + u))).take (addr S)) % S := by
  simp only [BP.table, bpOfWord, if_pos hi, Nat.mod_add_div, Nat.mod_eq_of_lt hu]

/-- **The lookup tables are read at the address** (output layer). -/
theorem table_bpOfWord_last (t : ℕ) (w : List Bool) {i u : ℕ} (hi : t ≤ i) (hu : u < Wd S) :
    (bpOfWord S t w).table i u =
      if (w.drop (addr S * Wd S * t)).getD u false then 1 else 0 := by
  simp only [BP.table, bpOfWord, if_neg (show ¬i < t by omega), Nat.mod_add_div,
    Nat.mod_eq_of_lt hu]

/-- **Every word gives a well-formed program** for the lookup width `2^{addr S}`. -/
theorem bpOfWord_wf (hS : 0 < S) (t : ℕ) (w : List Bool) : (bpOfWord S t w).WF (Wd S) where
  T_pos := Nat.succ_pos _
  w_pos := hS
  le_W := S_mul_le_W S
  step_lt i z a hi _ _ := by
    have h : i < t := by change i + 1 < t + 1 at hi; omega
    show (if i < t then _ else _) < S
    rw [if_pos h]
    exact Nat.mod_lt _ hS

/-- **The program of a predicate is well formed** for the lookup width `2^{addr S}`. -/
theorem bp_wf (hS : 0 < S) {t : ℕ} (F : LayeredProgram (Symbol w8) S t) : (bp hS F).WF (Wd S) := by
  rw [← bpOfWord_tableWord hS F]; exact bpOfWord_wf hS t _

section Eval

variable (hS : 0 < S) {t : ℕ} (F : LayeredProgram (Symbol w8) S t)

/-- The step of `bp` on a state and a byte is the program's. -/
theorem bp_step_lt {i z a : ℕ} (hi : i < t) (hz : z < S) (ha : a < 256) :
    (bp hS F).step i z a = (F.step ⟨i, hi⟩ ⟨z, hz⟩ ⟨a, ha⟩).val := by
  have hu : z + S * a < Wd S := by
    have := S_mul_le_W S
    have : S * a + S ≤ S * 256 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ha
    omega
  show Growing.tableEntry hS F i ((z + S * a) % Wd S) = _
  rw [Nat.mod_eq_of_lt hu, show z + S * a = Growing.tableIndex (⟨z, hz⟩ : Fin S)
    (⟨a, ha⟩ : Symbol w8) by unfold Growing.tableIndex; simp; omega, Growing.tableEntry_index,
    dite_eq_left hi]

theorem bp_step_out {z a : ℕ} (hz : z < S) (ha : a < 256) :
    (bp hS F).step t z a = if F.out ⟨z, hz⟩ ⟨a, ha⟩ then 1 else 0 := by
  have hu : z + S * a < Wd S := by
    have := S_mul_le_W S
    have : S * a + S ≤ S * 256 := by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ ha
    omega
  show Growing.tableEntry hS F t ((z + S * a) % Wd S) = _
  rw [Nat.mod_eq_of_lt hu, show z + S * a = Growing.tableIndex (⟨z, hz⟩ : Fin S)
    (⟨a, ha⟩ : Symbol w8) by unfold Growing.tableIndex; simp; omega, Growing.tableEntry_index,
    dite_eq_right (Nat.lt_irrefl t)]

/-- The run on the first `i` bytes. -/
def runPrefix (x : Growing.Attribute (t + 1)) (i : ℕ) (hi : i ≤ t) : Fin S :=
  Fin.foldl i (fun z j => F.step (j.castLE hi) z (x ⟨j.val, by omega⟩)) ⟨0, hS⟩

theorem state_prefix (x : Growing.Attribute (t + 1)) (i : ℕ) (hi : i ≤ t) :
    (bp hS F).state (attr x) i = (runPrefix hS F x i hi).val := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h : i < t := by omega
    have prev := ih (by omega)
    unfold runPrefix
    rw [Fin.foldl_succ_last]
    show (bp hS F).step i ((bp hS F).state (attr x) i) (attr x (readMap t i)) = _
    rw [prev]
    have hr : readMap t i = ⟨i, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
    rw [hr, bp_step_lt hS F h (runPrefix hS F x i (by omega)).isLt (attr_lt x _)]
    rfl

/-- **The scheme's program computes the predicate**: `1` for output `true`, `0` for `false`. -/
theorem eval_bp (x : Growing.Attribute (t + 1)) :
    (bp hS F).eval (attr x) = if Growing.output hS (t + 1) F x then 1 else 0 := by
  show (bp hS F).step t ((bp hS F).state (attr x) t) (attr x (readMap t t)) = _
  rw [state_prefix hS F x t le_rfl]
  have hr : readMap t t = Fin.last t := Fin.ext (Nat.mod_eq_of_lt (Nat.lt_succ_self t))
  rw [hr, bp_step_out hS F (runPrefix hS F x t le_rfl).isLt (attr_lt x _)]
  rfl

/-- **Authorization is decryption**: `F(x) = 0` exactly when the program outputs `false`. -/
theorem eval_bp_eq_zero_iff (x : Growing.Attribute (t + 1)) :
    (bp hS F).eval (attr x) = 0 ↔ Growing.output hS (t + 1) F x = false := by
  rw [eval_bp]; cases Growing.output hS (t + 1) F x <;> simp

theorem eval_bp_eq_one_iff (x : Growing.Attribute (t + 1)) :
    (bp hS F).eval (attr x) = 1 ↔ Growing.output hS (t + 1) F x = true := by
  rw [eval_bp]; cases Growing.output hS (t + 1) F x <;> simp

/-- The attribute's symbols are in the alphabet. -/
theorem attr_lt_nsym (x : Growing.Attribute (t + 1)) (i : Pos (t + 1)) :
    attr x i < (bp hS F).nsym := attr_lt x i

end Eval

end AdvancedCryptography.ExpLUT.Predicate

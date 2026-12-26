import SigabaNeoStd.Machines.IRMachine.ExpLUTParse.SpecEmit
import SigabaNeoStd.Lattices.RingLWEInst

/-!
# The two passes on the registry's encoding of ring-level pairs

With `q = 2^K − 1` (`[NeZero (2 ^ K - 1)]`, i.e. `1 ≤ K`):

* `emitted_p2chunks_eq` **(a)**: under the shape hypotheses (`m` blocks of `N` registers of `K`
  bits, `m N` values of `K` bits), the check pass emits the encoding
  `SigabaNeo.Lattices.encodeRing (pairOf m N K r0s bvs)` of the pair of the registers;
* `length_aOut`, `length_bOut`, `aOut_reg`, `bOut_reg` **(b)**: the outputs are `m N` registers of
  `K` bits with values below `q`;
* `p1_encodeRing_spec` **(c)**: on the cell word of an encoded pair (and `1 ≤ N`) the read pass
  returns registers of the right shape whose pair is the encoded pair;
* `checkOk_p1_iff`, `encodeRing_pairOf_of_checkOk`: the check pass after the read pass accepts
  exactly the encoded words, and then the pair read encodes to the word.

Ingredients: `emitted_sufOr` (`sufOr` selects `Nat.bits`), `encW_eq` (the triple and single
framing of `frame`), `rotMatrix_ent` (the rows of `rotMatrix` are the `negrot` iterates of row `0`,
with `red` and `negF` the reduction and negation modulo `q`), and the generic slot lemma
`rdG_read` for the read pass.
-/

namespace SigabaNeo.IRMachines.ExpLUTParse

open SigabaNeo.Tape Turing.MultiTapeTM

/-! ### Registers -/

@[simp] theorem lsbVal_nil : lsbVal [] = 0 := rfl

@[simp] theorem lsbVal_cons (b : Bool) (l : List Bool) :
    lsbVal (b :: l) = b.toNat + 2 * lsbVal l := rfl

theorem lsbVal_lt (l : List Bool) : lsbVal l < 2 ^ l.length := by
  induction l with
  | nil => simp
  | cons b l ih =>
    simp only [lsbVal_cons, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

theorem lsbVal_map_not (l : List Bool) : lsbVal (l.map not) = 2 ^ l.length - 1 - lsbVal l := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have := lsbVal_lt l
    simp only [List.map_cons, lsbVal_cons, ih, List.length_cons, pow_succ]
    cases b <;> simp <;> omega

theorem lsbVal_eq_max_iff (l : List Bool) : lsbVal l = 2 ^ l.length - 1 ↔ l.all id = true := by
  induction l with
  | nil => simp
  | cons b l ih =>
    have := lsbVal_lt l
    have h1 : 1 ≤ 2 ^ l.length := Nat.one_le_two_pow
    simp only [lsbVal_cons, List.length_cons, pow_succ, List.all_cons, Bool.and_eq_true, ← ih]
    cases b <;> simp <;> omega

theorem lsbVal_replicate_false (n : ℕ) : lsbVal (List.replicate n false) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, ih]

theorem lsbVal_append_replicate_false (l : List Bool) (n : ℕ) :
    lsbVal (l ++ List.replicate n false) = lsbVal l := by
  induction l with
  | nil => simp [lsbVal_replicate_false]
  | cons b l ih => simp [ih]

theorem lsbVal_bits (n : ℕ) : lsbVal (Nat.bits n) = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    rcases Nat.even_or_odd' n with ⟨k, rfl | rfl⟩
    · rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · rw [Nat.bit0_bits k (by omega), lsbVal_cons, ih k (by omega)]; simp
    · rw [Nat.bit1_bits, lsbVal_cons, ih k (by omega)]; simp; omega

theorem length_bits_le {n K : ℕ} (h : n < 2 ^ K) : (Nat.bits n).length ≤ K := by
  rw [Nat.size_eq_bits_len]; exact Nat.size_le.mpr h

@[simp] theorem length_red (x : List Bool) : (red x).length = x.length := by
  unfold red; split <;> simp

@[simp] theorem length_negF (x : List Bool) : (negF x).length = x.length := by
  simp [negF]

theorem lsbVal_red_lt (x : List Bool) (hx : x ≠ []) : lsbVal (red x) < 2 ^ x.length - 1 := by
  unfold red
  split
  · rename_i h
    rw [List.map_const', lsbVal_replicate_false]
    have : 2 ≤ 2 ^ x.length := by
      have : 1 ≤ x.length := List.length_pos_iff.mpr hx
      calc 2 = 2 ^ 1 := rfl
        _ ≤ _ := Nat.pow_le_pow_right (by norm_num) this
    omega
  · rename_i h
    have h1 := lsbVal_lt x
    have h2 : lsbVal x ≠ 2 ^ x.length - 1 := fun h' => h ((lsbVal_eq_max_iff x).mp h')
    omega

theorem cast_lsbVal_red (q : ℕ) (x : List Bool) (hq : q = 2 ^ x.length - 1) :
    ((lsbVal (red x) : ℕ) : ZMod q) = ((lsbVal x : ℕ) : ZMod q) := by
  unfold red
  split
  · rename_i h
    rw [List.map_const', lsbVal_replicate_false, (lsbVal_eq_max_iff x).mpr h, ← hq]
    simp
  · rfl

theorem cast_lsbVal_negF (q : ℕ) (x : List Bool) (hq : q = 2 ^ x.length - 1) :
    ((lsbVal (negF x) : ℕ) : ZMod q) = -((lsbVal x : ℕ) : ZMod q) := by
  unfold negF
  rw [cast_lsbVal_red q _ (by simpa using hq), lsbVal_map_not, ← hq]
  have : lsbVal x ≤ q := by have := lsbVal_lt x; omega
  rw [Nat.cast_sub this]
  simp

/-! ### `sufOr` and `Nat.bits` -/

theorem emitted_append (a b : List (Bool × List Bool)) :
    emitted (a ++ b) = emitted a ++ emitted b := by
  simp [emitted, List.filter_append, List.flatMap_append]

theorem emitted_flatMap {α : Type} (l : List α) (f : α → List (Bool × List Bool)) :
    emitted (l.flatMap f) = l.flatMap fun a => emitted (f a) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp [List.flatMap_cons, emitted_append, ih]

theorem emitted_single (u : List Bool) : emitted [(true, u)] = u := by
  simp [emitted]

theorem lsbVal_eq_zero_iff (l : List Bool) : lsbVal l = 0 ↔ l.any id = false := by
  induction l with
  | nil => simp
  | cons b l ih => cases b <;> simp [ih]

theorem emitted_sufOr (f : Bool → List Bool) (x : List Bool) :
    emitted ((List.zip (sufOr x) x).map fun pe => (pe.1, f pe.2)) =
      (Nat.bits (lsbVal x)).flatMap f := by
  induction x with
  | nil => simp [emitted, sufOr]
  | cons b l ih =>
    simp only [sufOr, List.zip_cons_cons, List.map_cons]
    rw [emitted_cons, ih, lsbVal_cons]
    by_cases hl : l.any id = true
    · have hne : lsbVal l ≠ 0 := fun h => by rw [(lsbVal_eq_zero_iff l).mp h] at hl; simp at hl
      cases b
      · simp [hl, Nat.bit0_bits _ hne]
      · simp only [hl, Bool.or_true, ite_true]
        rw [show Bool.toNat true + 2 * lsbVal l = 2 * lsbVal l + 1 by simp; omega, Nat.bit1_bits]
        simp
    · simp only [Bool.not_eq_true] at hl
      have h0 : lsbVal l = 0 := (lsbVal_eq_zero_iff l).mpr hl
      cases b <;> simp [hl, h0, Nat.one_bits]

/-! ### The framing of the registry's words -/

/-- An entry framed three times: `1111111b` per bit of `Nat.bits`, then `1110`. -/
def encE (n : ℕ) : List Bool :=
  (Nat.bits n).flatMap (fun b => [true, true, true, true, true, true, true, b]) ++
    [true, true, true, false]

/-- A row: its entries, then `10`. -/
def encRow (row : List ℕ) : List Bool := row.flatMap encE ++ [true, false]

/-- A value framed once: `1b` per bit of `Nat.bits`, then `0`. -/
def encV (n : ℕ) : List Bool := (Nat.bits n).flatMap (fun b => [true, b]) ++ [false]

/-- The word of a matrix (its rows) and of a vector of values. -/
def encW (rows : List (List ℕ)) (vals : List ℕ) : List Bool :=
  rows.flatMap encRow ++ [false] ++ vals.flatMap encV

theorem frame_eq (w : List Bool) : frame w = fr w ++ [false] := rfl

theorem fr_flatMap {α : Type} (l : List α) (g : α → List Bool) :
    fr (l.flatMap g) = l.flatMap fun a => fr (g a) := by
  simp [fr, List.flatMap_assoc]

theorem encW_eq (rows : List (List ℕ)) (vals : List ℕ) :
    frame (encList (encList encNat) rows) ++ encList encNat vals = encW rows vals := by
  simp only [encW, encList, Function.Embedding.coeFn_mk, Function.comp_def, frame_eq, encNat_apply,
    fr_flatMap, fr_append]
  simp [fr, List.flatMap_assoc, List.append_assoc]
  rfl

/-! ### The emitted word of the check pass -/

theorem emitted_entryChunks (x : List Bool) : emitted (entryChunks x) = encE (lsbVal x) := by
  rw [entryChunks, emitted_append,
    emitted_sufOr (fun b => [true, true, true, true, true, true, true, b]), emitted_single, encE]

theorem emitted_bChunks (x : List Bool) : emitted (bChunks x) = encV (lsbVal x) := by
  rw [bChunks, emitted_append, emitted_sufOr (fun b => [true, b]), emitted_single, encV]

theorem emitted_blockChunks (N : ℕ) (r0 : List (List Bool)) :
    emitted (blockChunks N r0) =
      ((rowsOf N (r0.map red)).map (List.map lsbVal)).flatMap encRow := by
  rw [blockChunks, emitted_flatMap, List.flatMap_map]
  refine congrArg (List.flatMap · _) (funext fun row => ?_)
  rw [emitted_append, emitted_flatMap, emitted_single, encRow, List.flatMap_map]
  simp only [emitted_entryChunks]

/-- **The emitted word of the check pass** is the word of the rows of the registers and of the
values. -/
theorem emitted_p2chunks (N : ℕ) (r0s : List (List (List Bool))) (bvs : List (List Bool)) :
    emitted (p2chunks N r0s bvs) =
      encW (r0s.flatMap fun r0 => (rowsOf N (r0.map red)).map (List.map lsbVal))
        (bvs.map fun x => lsbVal (red x)) := by
  rw [p2chunks, emitted_append, emitted_append, emitted_flatMap, emitted_flatMap, emitted_single,
    encW]
  simp [List.flatMap_assoc, List.flatMap_map, emitted_blockChunks, emitted_bChunks]

/-! ### The registry's word of a pair -/

theorem encodeRing_eq_encW {m N q : ℕ} [NeZero q]
    (v : (Fin m → Cslib.Negacyclic (ZMod q) N) × (Fin m → Cslib.Negacyclic (ZMod q) N)) :
    SigabaNeo.Lattices.encodeRing v =
      encW (List.ofFn fun p : Fin (m * N) => List.ofFn fun c : Fin (1 * N) =>
          (Cslib.Crypto.expandModuleMatrix (SigabaNeo.Lattices.coeffPair v).1 p c).val)
        (List.ofFn fun c : Fin (m * N) =>
          (Cslib.Crypto.flattenPolyVec (SigabaNeo.Lattices.coeffPair v).2 c).val) := by
  rw [← encW_eq]
  rfl

/-! ### Lists of uniform pieces -/

theorem getD_flatMap_unif {α β : Type} (l : List α) (f : α → List β) (n : ℕ)
    (hf : ∀ a ∈ l, (f a).length = n) (i k : ℕ) (hi : i < l.length) (hk : k < n) (a0 : α)
    (d : β) : (l.flatMap f).getD (i * n + k) d = (f (l.getD i a0)).getD k d := by
  induction l generalizing i with
  | nil => simp at hi
  | cons a l ih =>
    have ha := hf a (by simp)
    rw [List.flatMap_cons]
    cases i with
    | zero =>
      simp only [Nat.zero_mul, Nat.zero_add, List.getD_cons_zero]
      rw [List.getD_append _ _ _ _ (by omega)]
    | succ i =>
      rw [List.getD_append_right _ _ _ _ (by rw [ha]; nlinarith), List.getD_cons_succ, ha,
        show (i + 1) * n + k - n = i * n + k by rw [Nat.succ_mul]; omega]
      exact ih (fun b hb => hf b (by simp [hb])) i (by simp at hi; omega)

theorem length_flatMap_unif {α β : Type} (l : List α) (f : α → List β) (n : ℕ)
    (hf : ∀ a ∈ l, (f a).length = n) : (l.flatMap f).length = l.length * n := by
  induction l with
  | nil => simp
  | cons a l ih =>
    rw [List.flatMap_cons, List.length_append, hf a (by simp),
      ih (fun b hb => hf b (by simp [hb]))]
    simp [Nat.succ_mul]; omega

/-! ### Negacyclic rows -/

/-- A row of `N` reduced registers of `K` bits. -/
def RowOK (N K : ℕ) (row : List (List Bool)) : Prop :=
  row.length = N ∧ ∀ x ∈ row, x.length = K ∧ lsbVal x < 2 ^ K - 1

theorem negrot_eq (row : List (List Bool)) (h : row ≠ []) :
    negrot row = negF (row.getLast h) :: row.dropLast := by
  rw [negrot, List.getLast?_eq_some_getLast h]

theorem RowOK_negrot {N K : ℕ} (hK : 0 < K) (row : List (List Bool)) (h : RowOK N K row)
    (hN : 0 < N) : RowOK N K (negrot row) := by
  have hne : row ≠ [] := by intro h'; rw [h'] at h; simp [RowOK] at h; omega
  rw [negrot_eq row hne]
  have hl := h.2 _ (List.getLast_mem hne)
  refine ⟨by simp [h.1]; omega, ?_⟩
  intro x hx
  rcases List.mem_cons.mp hx with rfl | hx
  · have hx0 : (row.getLast hne).map not ≠ [] := by
      intro h'; have := congrArg List.length h'; simp [hl.1] at this; omega
    refine ⟨by simp [hl.1], ?_⟩
    have := lsbVal_red_lt _ hx0
    simpa [negF, hl.1] using this
  · exact h.2 x (List.mem_of_mem_dropLast hx)

theorem RowOK_iter {N K : ℕ} (hK : 0 < K) (hN : 0 < N) (row : List (List Bool))
    (h : RowOK N K row) (j : ℕ) : RowOK N K (negrot^[j] row) := by
  induction j with
  | zero => exact h
  | succ j ih => rw [Function.iterate_succ_apply']; exact RowOK_negrot hK _ ih hN

theorem RowOK_red {N K : ℕ} (hK : 0 < K) (r0 : List (List Bool)) (hl : r0.length = N)
    (hr : ∀ x ∈ r0, x.length = K) : RowOK N K (r0.map red) := by
  refine ⟨by simp [hl], ?_⟩
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  have h1 := hr x hx
  refine ⟨by simp [h1], ?_⟩
  have := lsbVal_red_lt x (by intro h'; rw [h'] at h1; simp at h1; omega)
  rwa [h1] at this

/-- The value of entry `s` of row `j`. -/
noncomputable def ent (K : ℕ) (R : List (List Bool)) (j s : ℕ) : ZMod (2 ^ K - 1) :=
  ((lsbVal ((negrot^[j] R).getD s []) : ℕ) : ZMod (2 ^ K - 1))

theorem ent_succ_zero {N K : ℕ} (hK : 0 < K) (hN : 0 < N) (R : List (List Bool))
    (hR : RowOK N K R) (j : ℕ) : ent K R (j + 1) 0 = -ent K R j (N - 1) := by
  have h := RowOK_iter hK hN R hR j
  have hne : negrot^[j] R ≠ [] := by intro h'; rw [h'] at h; simp [RowOK] at h; omega
  unfold ent
  rw [Function.iterate_succ_apply', negrot_eq _ hne, List.getD_cons_zero,
    List.getLast_eq_getElem, ← List.getD_eq_getElem (d := [])]
  rw [h.1]
  apply cast_lsbVal_negF
  rw [List.getD_eq_getElem _ _ (by rw [h.1]; omega), (h.2 _ (List.getElem_mem _)).1]

theorem ent_succ_succ {N K : ℕ} (hK : 0 < K) (hN : 0 < N) (R : List (List Bool))
    (hR : RowOK N K R) (j s : ℕ) (hs : s + 1 < N) : ent K R (j + 1) (s + 1) = ent K R j s := by
  have h := RowOK_iter hK hN R hR j
  have hne : negrot^[j] R ≠ [] := by intro h'; rw [h'] at h; simp [RowOK] at h; omega
  unfold ent
  rw [Function.iterate_succ_apply', negrot_eq _ hne, List.getD_cons_succ,
    List.getD_eq_getElem _ _ (by simp [h.1]; omega), List.getElem_dropLast,
    ← List.getD_eq_getElem (d := [])]

theorem ent_shift {N K : ℕ} (hK : 0 < K) (hN : 0 < N) (R : List (List Bool))
    (hR : RowOK N K R) (s : ℕ) : ∀ j, s ≤ j → j < N → ent K R j s = ent K R (j - s) 0 := by
  induction s with
  | zero => intro j _ _; rfl
  | succ s ih =>
    intro j hs hj
    obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    rw [ent_succ_succ hK hN R hR j s (by omega), ih j (by omega) (by omega)]
    congr 1; omega

theorem ent_wrap {N K : ℕ} (hK : 0 < K) (hN : 0 < N) (R : List (List Bool))
    (hR : RowOK N K R) (j : ℕ) : ∀ s, j < s → s < N → ent K R j s = ent K R 0 (s - j) := by
  induction j with
  | zero => intro s _ _; rfl
  | succ j ih =>
    intro s hs hsN
    obtain ⟨s, rfl⟩ : ∃ s', s = s' + 1 := ⟨s - 1, by omega⟩
    rw [ent_succ_succ hK hN R hR j s (by omega), ih s (by omega) (by omega)]
    congr 1; omega

theorem ent_zero_of_pos {N K : ℕ} (hK : 0 < K) (hN : 0 < N) (R : List (List Bool))
    (hR : RowOK N K R) (j : ℕ) (hj : 0 < j) (hjN : j < N) :
    ent K R j 0 = -ent K R 0 (N - j) := by
  obtain ⟨j, rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  rw [ent_succ_zero hK hN R hR j]
  rcases Nat.lt_or_ge j (N - 1) with h | h
  · rw [ent_wrap hK hN R hR j (N - 1) h (by omega)]
    congr 2; omega
  · omega

/-- **The negacyclic matrix of the coefficients of a row's iterates.** -/
theorem rotMatrix_ent {N K : ℕ} (hK : 0 < K) (R : List (List Bool)) (hR : RowOK N K R)
    (r s : Fin N) :
    Cslib.rotMatrix (fun k : Fin N => ent K R k 0) r s = ent K R r s := by
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) r.2
  unfold Cslib.rotMatrix
  simp only [Matrix.of_apply]
  split
  · rename_i h
    exact (ent_shift hK hN R hR s r h r.2).symm
  · rename_i h
    rw [ent_zero_of_pos hK hN R hR _ (by omega) (by omega),
      ent_wrap hK hN R hR r s (by omega) s.2, neg_neg]
    congr 1; omega

theorem val_ent {N K : ℕ} (hK : 0 < K) (hN : 0 < N) (R : List (List Bool)) (hR : RowOK N K R)
    (j s : ℕ) (hs : s < N) :
    (ent K R j s).val = lsbVal ((negrot^[j] R).getD s []) := by
  have h := RowOK_iter hK hN R hR j
  unfold ent
  apply ZMod.val_cast_of_lt
  rw [List.getD_eq_getElem _ _ (by rw [h.1]; exact hs)]
  exact (h.2 _ (List.getElem_mem _)).2

/-! ### The pair of the registers -/

/-- **The ring-level pair of the registers** of the read pass: the coefficients `aOut` and the
values `bOut`. -/
noncomputable def pairOf (m N K : ℕ) (r0s : List (List (List Bool))) (bvs : List (List Bool)) :
    (Fin m → Cslib.Negacyclic (ZMod (2 ^ K - 1)) N) ×
      (Fin m → Cslib.Negacyclic (ZMod (2 ^ K - 1)) N) :=
  (fun i => Cslib.Negacyclic.ofCoeffs fun j =>
      ((lsbVal ((aOut N r0s).getD (i * N + j) []) : ℕ) : ZMod (2 ^ K - 1)),
    fun i => Cslib.Negacyclic.ofCoeffs fun j =>
      ((lsbVal ((bOut bvs).getD (i * N + j) []) : ℕ) : ZMod (2 ^ K - 1)))

theorem getD_rowsOf (N : ℕ) (R : List (List Bool)) (k : ℕ) (hk : k < N) :
    (rowsOf N R).getD k [] = negrot^[k] R := by
  rw [rowsOf, List.getD_eq_getElem _ _ (by simpa using hk)]
  simp

theorem length_rowsOf (N : ℕ) (R : List (List Bool)) : (rowsOf N R).length = N := by
  simp [rowsOf]

theorem getD_aOut (N : ℕ) (r0s : List (List (List Bool))) (i k : ℕ) (hi : i < r0s.length)
    (hk : k < N) :
    (aOut N r0s).getD (i * N + k) [] =
      (negrot^[k] ((r0s.getD i []).map red)).getD 0 [] := by
  rw [aOut, getD_flatMap_unif _ _ N (fun a _ => by simp [length_rowsOf]) i k hi hk []]
  rw [List.getD_eq_getElem _ _ (by simp [length_rowsOf]; exact hk)]
  simp only [List.getElem_map]
  rw [← List.getD_eq_getElem (d := []), getD_rowsOf N _ k hk]
  cases negrot^[k] ((r0s.getD i []).map red) <;> rfl

theorem coeffs_pairOf_fst (m N K : ℕ) (r0s : List (List (List Bool))) (bvs : List (List Bool))
    (hm : r0s.length = m) (i : Fin m) (k : Fin N) :
    ((pairOf m N K r0s bvs).1 i).coeffs k = ent K ((r0s.getD i []).map red) k 0 := by
  simp only [pairOf, Cslib.Negacyclic.coeffs_ofCoeffs]
  rw [getD_aOut N r0s i k (by omega) k.2]
  rfl

theorem coeffs_pairOf_snd (m N K : ℕ) (r0s : List (List (List Bool))) (bvs : List (List Bool))
    (i : Fin m) (k : Fin N) :
    ((pairOf m N K r0s bvs).2 i).coeffs k =
      ((lsbVal ((bOut bvs).getD (i * N + k) []) : ℕ) : ZMod (2 ^ K - 1)) := rfl

/-! ### The emitted word is the encoding of the pair -/

theorem div_lt_of_lt_mul' {p m N : ℕ} (h : p < m * N) : p / N < m :=
  Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])

theorem getD_mem_of_lt {α : Type} (l : List α) (i : ℕ) (d : α) (h : i < l.length) :
    l.getD i d ∈ l := by
  rw [List.getD_eq_getElem _ _ h]; exact List.getElem_mem _

theorem expand_apply {m N q : ℕ} (A : Matrix (Fin m) (Fin 1) (Fin N → ZMod q)) (p : Fin (m * N))
    (c : Fin (1 * N)) :
    Cslib.Crypto.expandModuleMatrix A p c =
      Cslib.rotMatrix (A ⟨p / N, div_lt_of_lt_mul' p.2⟩ 0)
        ⟨p % N, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by have := p.2; simp [h] at this)⟩
        ⟨c, by have := c.2; omega⟩ := by
  simp only [Cslib.Crypto.expandModuleMatrix, Matrix.of_apply, finProdFinEquiv_symm_apply]
  congr 2
  · exact Subsingleton.elim _ _
  · exact Fin.ext (by simp [Fin.modNat]; exact Nat.mod_eq_of_lt (by have := c.2; omega))

theorem flatten_apply {m N : ℕ} {α : Type} (z : Fin m → Fin N → α) (p : Fin (m * N)) :
    Cslib.Crypto.flattenPolyVec z p =
      z ⟨p / N, div_lt_of_lt_mul' p.2⟩
        ⟨p % N, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by have := p.2; simp [h] at this)⟩ := by
  simp only [Cslib.Crypto.flattenPolyVec, Function.comp_apply, finProdFinEquiv_symm_apply,
    Function.uncurry_apply_pair]
  rfl

/-- **(a) The check pass emits the registry's encoding of the pair of the registers.** -/
theorem emitted_p2chunks_eq (m N K : ℕ) [NeZero (2 ^ K - 1)] (r0s : List (List (List Bool)))
    (bvs : List (List Bool)) (hm : r0s.length = m) (hrow : ∀ r0 ∈ r0s, r0.length = N)
    (hreg : ∀ r0 ∈ r0s, ∀ x ∈ r0, x.length = K) (hb : bvs.length = m * N)
    (hbreg : ∀ x ∈ bvs, x.length = K) :
    emitted (p2chunks N r0s bvs) = SigabaNeo.Lattices.encodeRing (pairOf m N K r0s bvs) := by
  have hK : 0 < K := by
    rcases Nat.eq_zero_or_pos K with h | h
    · exfalso; have := NeZero.ne (2 ^ K - 1); simp [h] at this
    · exact h
  rw [emitted_p2chunks, encodeRing_eq_encW]
  congr 1
  · apply List.ext_getElem
    · rw [length_flatMap_unif _ _ N (fun a _ => by simp [length_rowsOf]), hm]; simp
    · intro p h1 h2
      simp only [List.length_ofFn] at h2
      have hN : 0 < N := Nat.pos_of_ne_zero fun h => by simp [h] at h2
      have hpN : p / N < m := div_lt_of_lt_mul' h2
      have hmem := getD_mem_of_lt r0s (p / N) [] (by omega)
      have hR := RowOK_red hK (r0s.getD (p / N) []) (hrow _ hmem) (hreg _ hmem)
      set R := (r0s.getD (p / N) []).map red with hRdef
      have hRi := RowOK_iter hK hN R hR (p % N)
      have hL : (r0s.flatMap fun r0 => (rowsOf N (r0.map red)).map (List.map lsbVal)).getD p [] =
          (negrot^[p % N] R).map lsbVal := by
        conv_lhs => rw [← Nat.div_add_mod' p N]
        rw [getD_flatMap_unif _ _ N (fun a _ => by simp [length_rowsOf]) _ _ (by omega)
            (Nat.mod_lt _ hN) [],
          List.getD_eq_getElem _ _ (by simp [length_rowsOf]; exact Nat.mod_lt _ hN)]
        simp only [List.getElem_map]
        rw [← List.getD_eq_getElem (d := []), getD_rowsOf N _ _ (Nat.mod_lt _ hN), ← hRdef]
      rw [← List.getD_eq_getElem (d := []), hL, List.getElem_ofFn]
      apply List.ext_getElem
      · simp [hRi.1]
      · intro c hc1 hc2
        simp only [List.length_map] at hc1
        rw [hRi.1] at hc1
        rw [List.getElem_map, List.getElem_ofFn, expand_apply]
        have hA : (SigabaNeo.Lattices.coeffPair (pairOf m N K r0s bvs)).1
            ⟨p / N, div_lt_of_lt_mul' h2⟩ 0 = fun k : Fin N => ent K R k 0 := by
          funext k
          simp only [SigabaNeo.Lattices.coeffPair, Matrix.of_apply]
          rw [coeffs_pairOf_fst m N K r0s bvs hm]
        rw [hA, rotMatrix_ent hK R hR]
        simp only
        rw [val_ent hK hN R hR _ _ (by omega), List.getD_eq_getElem _ _ (by rw [hRi.1]; omega)]
  · apply List.ext_getElem
    · simp [hb]
    · intro p h1 h2
      simp only [List.length_ofFn] at h2
      have hN : 0 < N := Nat.pos_of_ne_zero fun h => by simp [h] at h2
      rw [List.getElem_map, List.getElem_ofFn, flatten_apply]
      simp only [SigabaNeo.Lattices.coeffPair, coeffs_pairOf_snd, Nat.div_add_mod']
      have hp : p < bvs.length := by omega
      have hx := hbreg _ (List.getElem_mem hp)
      rw [bOut, List.getD_eq_getElem _ _ (by simpa using hp), List.getElem_map]
      symm
      apply ZMod.val_cast_of_lt
      have := lsbVal_red_lt bvs[p] (by intro h; rw [h] at hx; simp at hx; omega)
      rwa [hx] at this

/-! ### (b) The outputs -/

theorem K_pos_of_neZero (K : ℕ) [NeZero (2 ^ K - 1)] : 0 < K := by
  rcases Nat.eq_zero_or_pos K with h | h
  · exfalso; have := NeZero.ne (2 ^ K - 1); simp [h] at this
  · exact h

theorem length_aOut (m N : ℕ) (r0s : List (List (List Bool))) (hm : r0s.length = m) :
    (aOut N r0s).length = m * N := by
  rw [aOut, length_flatMap_unif _ _ N (fun a _ => by simp [length_rowsOf]), hm]

theorem length_bOut (m N : ℕ) (bvs : List (List Bool)) (hb : bvs.length = m * N) :
    (bOut bvs).length = m * N := by
  simp [bOut, hb]

theorem aOut_reg (N K : ℕ) [NeZero (2 ^ K - 1)] (r0s : List (List (List Bool)))
    (hrow : ∀ r0 ∈ r0s, r0.length = N) (hreg : ∀ r0 ∈ r0s, ∀ x ∈ r0, x.length = K) :
    ∀ x ∈ aOut N r0s, x.length = K ∧ lsbVal x < 2 ^ K - 1 := by
  have hK := K_pos_of_neZero K
  intro x hx
  simp only [aOut, List.mem_flatMap, List.mem_map, rowsOf, List.mem_range] at hx
  obtain ⟨r0, hr0, _, ⟨j, hj, rfl⟩, rfl⟩ := hx
  have hN : 0 < N := by omega
  have h := RowOK_iter hK hN _ (RowOK_red hK r0 (hrow r0 hr0) (hreg r0 hr0)) j
  have hne : negrot^[j] (r0.map red) ≠ [] := by
    intro h'; rw [h'] at h; simp [RowOK] at h; omega
  obtain ⟨y, l, hy⟩ := List.exists_cons_of_ne_nil hne
  rw [hy]
  exact h.2 y (by rw [hy]; simp)

theorem bOut_reg (K : ℕ) [NeZero (2 ^ K - 1)] (bvs : List (List Bool))
    (hbreg : ∀ x ∈ bvs, x.length = K) :
    ∀ x ∈ bOut bvs, x.length = K ∧ lsbVal x < 2 ^ K - 1 := by
  have hK := K_pos_of_neZero K
  intro y hy
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hy
  have h1 := hbreg x hx
  refine ⟨by simp [h1], ?_⟩
  have := lsbVal_red_lt x (by intro h'; rw [h'] at h1; simp at h1; omega)
  rwa [h1] at this

/-! ### The read pass on encoded words -/

/-- One generic slot: chunks with cell `P / 2` valid and set, the bit at `Q`, of `W` cell bits. -/
def rdG (P Q W : ℕ) (s : RS) : RS :=
  ⟨s.alive && bitAt P s.c, if s.alive && bitAt P s.c then rotL W s.c else s.c,
    shiftIn s.v ((s.alive && bitAt P s.c) && bitAt Q s.c)⟩

theorem rd3_eq : rd3 = rdG 7 15 16 := rfl
theorem rd1_eq : rd1 = rdG 1 3 4 := rfl

theorem rotL_fr (x u T : List Bool) :
    rotL (2 * x.length) (fr (x ++ u) ++ T) = fr u ++ (T ++ fr x) := by
  rw [rotL, fr_append, List.rotate_eq_drop_append_take (by simp)]
  have h : 2 * x.length = (fr x).length := by simp
  rw [List.append_assoc, h, List.drop_left, List.take_left]
  simp

theorem shiftIn_drop (v xs : List Bool) (b : Bool) :
    shiftIn ((v ++ xs).drop xs.length) b = (v ++ (xs ++ [b])).drop (xs ++ [b]).length := by
  rw [shiftIn, ← List.drop_append_of_le_length (by simp), List.tail_drop]
  simp [List.append_assoc]

section Generic

variable (P Q W : ℕ) (ch : Bool → List Bool) (cl : List Bool)
  (hP : ∀ b u T, bitAt P (fr (ch b ++ u) ++ T) = true)
  (hQ : ∀ b u T, bitAt Q (fr (ch b ++ u) ++ T) = b)
  (hW : ∀ b, 2 * (ch b).length = W)
  (hcl : ∀ u T, bitAt P (fr (cl ++ u) ++ T) = false)
include hP hQ hW

theorem rdG_alive (bs u T v xs : List Bool) :
    ∃ T', (rdG P Q W)^[bs.length] ⟨true, fr (bs.flatMap ch ++ u) ++ T, (v ++ xs).drop xs.length⟩ =
      ⟨true, fr u ++ T', (v ++ (xs ++ bs)).drop (xs ++ bs).length⟩ := by
  induction bs generalizing T xs with
  | nil => exact ⟨T, by simp⟩
  | cons b bs ih =>
    rw [List.length_cons, Function.iterate_succ_apply]
    have h1 : rdG P Q W ⟨true, fr ((b :: bs).flatMap ch ++ u) ++ T, (v ++ xs).drop xs.length⟩ =
        ⟨true, fr (bs.flatMap ch ++ u) ++ (T ++ fr (ch b)),
          (v ++ (xs ++ [b])).drop (xs ++ [b]).length⟩ := by
      rw [List.flatMap_cons, List.append_assoc]
      simp only [rdG, hP, hQ, Bool.true_and, ite_true]
      rw [← hW b, rotL_fr, shiftIn_drop]
    rw [h1]
    obtain ⟨T', hT'⟩ := ih (T ++ fr (ch b)) (xs ++ [b])
    exact ⟨T', by rw [hT']; simp [List.append_assoc]⟩

omit hP hQ hW in
theorem rdG_dead (c v xs : List Bool) (k : ℕ) :
    (rdG P Q W)^[k] ⟨false, c, (v ++ xs).drop xs.length⟩ =
      ⟨false, c, (v ++ (xs ++ List.replicate k false)).drop (xs ++ List.replicate k false).length⟩ := by
  induction k generalizing xs with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply]
    have h1 : rdG P Q W ⟨false, c, (v ++ xs).drop xs.length⟩ =
        ⟨false, c, (v ++ (xs ++ [false])).drop (xs ++ [false]).length⟩ := by
      simp only [rdG, Bool.false_and]
      rw [shiftIn_drop]; rfl
    rw [h1, ih]
    simp [List.replicate_succ, List.append_assoc]

include hcl in
theorem rdG_read (K : ℕ) (bs u T : List Bool) (hK : bs.length ≤ K) :
    ∃ a T', (rdG P Q W)^[K] ⟨true, fr (bs.flatMap ch ++ cl ++ u) ++ T, List.replicate K false⟩ =
      ⟨a, fr (cl ++ u) ++ T', bs ++ List.replicate (K - bs.length) false⟩ := by
  obtain ⟨k, rfl⟩ : ∃ k, K = k + bs.length := ⟨K - bs.length, by omega⟩
  rw [Function.iterate_add_apply]
  have h0 := rdG_alive P Q W ch hP hQ hW bs (cl ++ u) T (List.replicate (k + bs.length) false) []
  simp only [List.append_nil, List.length_nil, List.drop_zero, List.nil_append] at h0
  obtain ⟨T', hT'⟩ := h0
  rw [List.append_assoc, hT']
  cases k with
  | zero =>
    refine ⟨true, T', ?_⟩
    simp
  | succ k =>
    refine ⟨false, T', ?_⟩
    rw [Function.iterate_succ_apply]
    have h1 : rdG P Q W ⟨true, fr (cl ++ u) ++ T',
        (List.replicate (k + 1 + bs.length) false ++ bs).drop bs.length⟩ =
        ⟨false, fr (cl ++ u) ++ T',
          (List.replicate (k + 1 + bs.length) false ++ (bs ++ [false])).drop
            (bs ++ [false]).length⟩ := by
      simp only [rdG, hcl, Bool.true_and, Bool.false_and]
      rw [shiftIn_drop]; rfl
    rw [h1, rdG_dead]
    simp only [RS.mk.injEq, true_and]
    rw [List.drop_append_of_le_length (by simp; omega), List.drop_eq_nil_of_le (by simp; omega)]
    simp [List.replicate_succ, List.append_assoc]

end Generic

/-- The register the read pass returns for the value `n`. -/
def regOf (K n : ℕ) : List Bool := Nat.bits n ++ List.replicate (K - (Nat.bits n).length) false

theorem length_regOf (K n : ℕ) (h : n < 2 ^ K) : (regOf K n).length = K := by
  have := length_bits_le h
  simp [regOf]; omega

theorem lsbVal_red_regOf (K n : ℕ) (h : n < 2 ^ K - 1) : lsbVal (red (regOf K n)) = n := by
  have hl := length_regOf K n (by omega)
  have hv : lsbVal (regOf K n) = n := by
    rw [regOf, lsbVal_append_replicate_false, lsbVal_bits]
  unfold red
  split
  · rename_i ha
    have := (lsbVal_eq_max_iff _).mpr ha
    rw [hv, hl] at this; omega
  · exact hv

theorem readE_encE (K n : ℕ) (hn : n < 2 ^ K) (u T : List Bool) :
    ∃ T', readE K (fr (encE n ++ u) ++ T) = (regOf K n, fr u ++ T') := by
  obtain ⟨a, T', h⟩ := rdG_read 7 15 16 (fun b => [true, true, true, true, true, true, true, b])
    [true, true, true, false] (fun b u T => by simp [bitAt, fr])
    (fun b u T => by simp [bitAt, fr]) (fun b => rfl) (fun u T => by simp [bitAt, fr]) K
    (Nat.bits n) u T (length_bits_le hn)
  refine ⟨T' ++ fr [true, true, true, false], ?_⟩
  rw [readE, rd3_eq, encE, h]
  simp only [Prod.mk.injEq]
  exact ⟨rfl, rotL_fr [true, true, true, false] u T'⟩

theorem readB_encV (K n : ℕ) (hn : n < 2 ^ K) (u T : List Bool) :
    ∃ T', readB K (fr (encV n ++ u) ++ T) = (regOf K n, fr u ++ T') := by
  obtain ⟨a, T', h⟩ := rdG_read 1 3 4 (fun b => [true, b]) [false]
    (fun b u T => by simp [bitAt, fr]) (fun b u T => by simp [bitAt, fr]) (fun b => rfl)
    (fun u T => by simp [bitAt, fr]) K (Nat.bits n) u T (length_bits_le hn)
  refine ⟨T' ++ fr [false], ?_⟩
  rw [readB, rd1_eq, encV, h]
  simp only [Prod.mk.injEq]
  exact ⟨rfl, rotL_fr [false] u T'⟩

theorem readEs_enc (K : ℕ) (l : List ℕ) (hl : ∀ n ∈ l, n < 2 ^ K) (u T : List Bool) :
    ∃ T', readEs K l.length (fr (l.flatMap encE ++ u) ++ T) = (l.map (regOf K), fr u ++ T') := by
  induction l generalizing T with
  | nil => exact ⟨T, rfl⟩
  | cons n l ih =>
    obtain ⟨T1, h1⟩ := readE_encE K n (hl n (by simp)) (l.flatMap encE ++ u) T
    obtain ⟨T2, h2⟩ := ih (fun x hx => hl x (by simp [hx])) T1
    refine ⟨T2, ?_⟩
    rw [List.length_cons, readEs, List.flatMap_cons, List.append_assoc]
    simp only [h1, h2, List.map_cons]

theorem readRow_enc (K N : ℕ) (row : List ℕ) (hN : row.length = N) (hl : ∀ n ∈ row, n < 2 ^ K)
    (u T : List Bool) :
    ∃ T', readRow K N (fr (encRow row ++ u) ++ T) = (row.map (regOf K), fr u ++ T') := by
  obtain ⟨T1, h1⟩ := readEs_enc K row hl ([true, false] ++ u) T
  refine ⟨T1 ++ fr [true, false], ?_⟩
  rw [readRow, encRow, List.append_assoc, ← hN, h1]
  simp only [Prod.mk.injEq, true_and]
  exact rotL_fr [true, false] u T1

/-- A matrix of `N` rows of `N` entries below `2^K`. -/
def BlockOK (N K : ℕ) (rows : List (List ℕ)) : Prop :=
  ∀ row ∈ rows, row.length = N ∧ ∀ n ∈ row, n < 2 ^ K

theorem skipRows (K N : ℕ) (rows : List (List ℕ)) (h : BlockOK N K rows) (u T : List Bool) :
    ∃ T', (fun c => (readRow K N c).2)^[rows.length] (fr (rows.flatMap encRow ++ u) ++ T) =
      fr u ++ T' := by
  induction rows generalizing T with
  | nil => exact ⟨T, rfl⟩
  | cons row rows ih =>
    obtain ⟨T1, h1⟩ := readRow_enc K N row (h row (by simp)).1 (h row (by simp)).2
      (rows.flatMap encRow ++ u) T
    obtain ⟨T2, h2⟩ := ih (fun r hr => h r (by simp [hr])) T1
    refine ⟨T2, ?_⟩
    rw [List.length_cons, Function.iterate_succ_apply, List.flatMap_cons, List.append_assoc]
    simp only [h1, h2]

theorem readBlock_enc (K N : ℕ) (rows : List (List ℕ)) (hN : rows.length = N) (h0 : 0 < N)
    (h : BlockOK N K rows) (u T : List Bool) :
    ∃ T', readBlock K N (fr (rows.flatMap encRow ++ u) ++ T) =
      ((rows.headD []).map (regOf K), fr u ++ T') := by
  obtain ⟨row, rest, rfl⟩ := List.exists_cons_of_length_pos (by omega : 0 < rows.length)
  obtain ⟨T1, h1⟩ := readRow_enc K N row (h row (by simp)).1 (h row (by simp)).2
    (rest.flatMap encRow ++ u) T
  obtain ⟨T2, h2⟩ := skipRows K N rest (fun r hr => h r (by simp [hr])) u T1
  refine ⟨T2, ?_⟩
  rw [readBlock, List.flatMap_cons, List.append_assoc, h1]
  simp only [List.headD_cons, Prod.mk.injEq, true_and]
  rw [show N - 1 = rest.length by simp at hN; omega, h2]

theorem readBlocks_enc (K N : ℕ) (h0 : 0 < N) (blocks : List (List (List ℕ)))
    (h : ∀ b ∈ blocks, b.length = N ∧ BlockOK N K b) (u T : List Bool) :
    ∃ T', readBlocks K N blocks.length
        (fr (blocks.flatMap (fun b => b.flatMap encRow) ++ u) ++ T) =
      (blocks.map fun b => (b.headD []).map (regOf K), fr u ++ T') := by
  induction blocks generalizing T with
  | nil => exact ⟨T, rfl⟩
  | cons b blocks ih =>
    obtain ⟨T1, h1⟩ := readBlock_enc K N b (h b (by simp)).1 h0 (h b (by simp)).2
      (blocks.flatMap (fun b => b.flatMap encRow) ++ u) T
    obtain ⟨T2, h2⟩ := ih (fun r hr => h r (by simp [hr])) T1
    refine ⟨T2, ?_⟩
    rw [List.length_cons, readBlocks, List.flatMap_cons, List.append_assoc]
    simp only [h1, h2, List.map_cons]

theorem readBs_enc (K : ℕ) (l : List ℕ) (hl : ∀ n ∈ l, n < 2 ^ K) (u T : List Bool) :
    ∃ T', readBs K l.length (fr (l.flatMap encV ++ u) ++ T) = (l.map (regOf K), fr u ++ T') := by
  induction l generalizing T with
  | nil => exact ⟨T, rfl⟩
  | cons n l ih =>
    obtain ⟨T1, h1⟩ := readB_encV K n (hl n (by simp)) (l.flatMap encV ++ u) T
    obtain ⟨T2, h2⟩ := ih (fun x hx => hl x (by simp [hx])) T1
    refine ⟨T2, ?_⟩
    rw [List.length_cons, readBs, List.flatMap_cons, List.append_assoc]
    simp only [h1, h2, List.map_cons]

/-- **The read pass on the word of a matrix of `m` blocks and of values.** -/
theorem p1_encW (m N K : ℕ) (h0 : 0 < N) (blocks : List (List (List ℕ))) (vals : List ℕ)
    (hm : blocks.length = m) (h : ∀ b ∈ blocks, b.length = N ∧ BlockOK N K b)
    (hv : vals.length = m * N) (hvl : ∀ n ∈ vals, n < 2 ^ K) (junk : List Bool) :
    p1 m N K (cellsOf (encW blocks.flatten vals) junk) =
      (blocks.map fun b => (b.headD []).map (regOf K), vals.map (regOf K)) := by
  have hw : encW blocks.flatten vals =
      blocks.flatMap (fun b => b.flatMap encRow) ++ ([false] ++ vals.flatMap encV) := by
    rw [encW, List.append_assoc]
    congr 1
    clear h hm
    induction blocks with
    | nil => rfl
    | cons b bs ih => simp [List.flatten_cons, List.flatMap_append, ih]
  obtain ⟨T1, h1⟩ := readBlocks_enc K N h0 blocks h ([false] ++ vals.flatMap encV) (tailCells junk)
  obtain ⟨T2, h2⟩ := readBs_enc K vals hvl [] (T1 ++ fr [false])
  rw [p1, cellsOf_eq, hw, ← hm, h1]
  simp only [Prod.mk.injEq, true_and]
  have hr := rotL_fr [false] (vals.flatMap encV) T1
  simp only [List.length_singleton, Nat.mul_one] at hr
  simp only [List.append_nil] at h2
  rw [hr, hm, ← hv, h2]

/-! ### The shape of the read pass -/

theorem length_iter_v (f : RS → RS) (hf : ∀ s, (f s).v.length = s.v.length) (k : ℕ) (s : RS) :
    (f^[k] s).v.length = s.v.length := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply, ih, hf]

theorem length_shiftIn (v : List Bool) (b : Bool) : (shiftIn v b).length = v.length := by
  simp [shiftIn]

theorem length_readE (K : ℕ) (c : List Bool) : (readE K c).1.length = K := by
  simp only [readE]
  rw [length_iter_v rd3 (fun s => length_shiftIn _ _)]
  simp

theorem length_readB (K : ℕ) (c : List Bool) : (readB K c).1.length = K := by
  simp only [readB]
  rw [length_iter_v rd1 (fun s => length_shiftIn _ _)]
  simp

theorem shape_readEs (K n : ℕ) (c : List Bool) :
    (readEs K n c).1.length = n ∧ ∀ x ∈ (readEs K n c).1, x.length = K := by
  induction n generalizing c with
  | zero => simp [readEs]
  | succ n ih =>
    simp only [readEs, List.length_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨by rw [(ih _).1], length_readE K c, (ih _).2⟩

theorem shape_readBs (K n : ℕ) (c : List Bool) :
    (readBs K n c).1.length = n ∧ ∀ x ∈ (readBs K n c).1, x.length = K := by
  induction n generalizing c with
  | zero => simp [readBs]
  | succ n ih =>
    simp only [readBs, List.length_cons, List.mem_cons, forall_eq_or_imp]
    exact ⟨by rw [(ih _).1], length_readB K c, (ih _).2⟩

theorem shape_readBlocks (K N m : ℕ) (c : List Bool) :
    (readBlocks K N m c).1.length = m ∧ (∀ r0 ∈ (readBlocks K N m c).1, r0.length = N) ∧
      ∀ r0 ∈ (readBlocks K N m c).1, ∀ x ∈ r0, x.length = K := by
  induction m generalizing c with
  | zero => simp [readBlocks]
  | succ m ih =>
    simp only [readBlocks, List.length_cons, List.mem_cons, forall_eq_or_imp, readBlock, readRow]
    exact ⟨by rw [(ih _).1], ⟨(shape_readEs K N c).1, (ih _).2.1⟩, ⟨(shape_readEs K N c).2,
      (ih _).2.2⟩⟩

/-- **The shape of the read pass**, on any cell word. -/
theorem shape_p1 (m N K : ℕ) (cells : List Bool) :
    (p1 m N K cells).1.length = m ∧ (∀ r0 ∈ (p1 m N K cells).1, r0.length = N) ∧
      (∀ r0 ∈ (p1 m N K cells).1, ∀ x ∈ r0, x.length = K) ∧
      (p1 m N K cells).2.length = m * N ∧ ∀ x ∈ (p1 m N K cells).2, x.length = K :=
  ⟨(shape_readBlocks K N m cells).1, (shape_readBlocks K N m cells).2.1,
    (shape_readBlocks K N m cells).2.2, (shape_readBs K _ _).1, (shape_readBs K _ _).2⟩

/-! ### (c) The read pass on encoded words -/

section Encoded

variable {m N K : ℕ} [NeZero (2 ^ K - 1)]

theorem val_lt_two_pow (x : ZMod (2 ^ K - 1)) : x.val < 2 ^ K := by
  have := ZMod.val_lt x; omega

/-- The blocks of rows of the encoding of a pair. -/
def blocksOf (v : (Fin m → Cslib.Negacyclic (ZMod (2 ^ K - 1)) N) ×
    (Fin m → Cslib.Negacyclic (ZMod (2 ^ K - 1)) N)) : List (List (List ℕ)) :=
  List.ofFn fun i : Fin m => List.ofFn fun r : Fin N => List.ofFn fun s : Fin N =>
    (Cslib.rotMatrix (v.1 i).coeffs r s).val

/-- The values of the encoding of a pair. -/
def valsOf (v : (Fin m → Cslib.Negacyclic (ZMod (2 ^ K - 1)) N) ×
    (Fin m → Cslib.Negacyclic (ZMod (2 ^ K - 1)) N)) : List ℕ :=
  List.ofFn fun c : Fin (m * N) =>
    ((v.2 ⟨c / N, div_lt_of_lt_mul' c.2⟩).coeffs
      ⟨c % N, Nat.mod_lt _ (Nat.pos_of_ne_zero fun h => by have := c.2; simp [h] at this)⟩).val

theorem encodeRing_eq_blocks (v : (Fin m → Cslib.Negacyclic (ZMod (2 ^ K - 1)) N) ×
    (Fin m → Cslib.Negacyclic (ZMod (2 ^ K - 1)) N)) :
    SigabaNeo.Lattices.encodeRing v = encW (blocksOf v).flatten (valsOf v) := by
  rw [encodeRing_eq_encW, blocksOf, valsOf, List.ofFn_mul]
  congr 2
  congr 1
  funext i
  congr 1
  funext r
  rw [List.ofFn_congr (Nat.one_mul N)]
  congr 1
  funext s
  rw [expand_apply]
  congr 2
  · have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) r.2
    simp only [SigabaNeo.Lattices.coeffPair, Matrix.of_apply]
    refine congrArg (fun j => (v.1 j).coeffs) (Fin.ext ?_)
    show ((i : ℕ) * N + r) / N = i
    rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt r.2, Nat.zero_add]
  · apply Fin.ext
    show ((i : ℕ) * N + r) % N = r
    rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt r.2]

theorem blocksOf_ok (v : (Fin m → Cslib.Negacyclic (ZMod (2 ^ K - 1)) N) ×
    (Fin m → Cslib.Negacyclic (ZMod (2 ^ K - 1)) N)) :
    ∀ b ∈ blocksOf v, b.length = N ∧ BlockOK N K b := by
  intro b hb
  simp only [blocksOf, List.mem_ofFn] at hb
  obtain ⟨i, rfl⟩ := hb
  refine ⟨by simp, ?_⟩
  intro row hrow
  simp only [List.mem_ofFn] at hrow
  obtain ⟨r, rfl⟩ := hrow
  refine ⟨by simp, ?_⟩
  intro n hn
  simp only [List.mem_ofFn] at hn
  obtain ⟨s, rfl⟩ := hn
  exact val_lt_two_pow _

/-- **The read pass on the encoding of a pair**: row `0` of every block and the values, as
registers. -/
theorem p1_encodeRing (hN : 0 < N) (v : (Fin m → Cslib.Negacyclic (ZMod (2 ^ K - 1)) N) ×
    (Fin m → Cslib.Negacyclic (ZMod (2 ^ K - 1)) N)) (junk : List Bool) :
    p1 m N K (cellsOf (SigabaNeo.Lattices.encodeRing v) junk) =
      ((blocksOf v).map (fun b => (b.headD []).map (regOf K)), (valsOf v).map (regOf K)) := by
  rw [encodeRing_eq_blocks]
  apply p1_encW m N K hN _ _ (by simp [blocksOf]) (blocksOf_ok v) (by simp [valsOf])
  intro n hn
  simp only [valsOf, List.mem_ofFn] at hn
  obtain ⟨c, rfl⟩ := hn
  exact val_lt_two_pow _

theorem lsbVal_red_regOf_val (x : ZMod (2 ^ K - 1)) : lsbVal (red (regOf K x.val)) = x.val :=
  lsbVal_red_regOf K _ (ZMod.val_lt x)

theorem idx_div (i : Fin m) (k : Fin N) : ((i : ℕ) * N + k) / N = i := by
  have hN : 0 < N := Nat.lt_of_le_of_lt (Nat.zero_le _) k.2
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ hN, Nat.div_eq_of_lt k.2, Nat.zero_add]

theorem idx_mod (i : Fin m) (k : Fin N) : ((i : ℕ) * N + k) % N = k := by
  rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt k.2]

/-- **The pair of the registers read from the encoding of a pair is the pair.** -/
theorem pairOf_p1_encodeRing (hN : 0 < N) (v : (Fin m → Cslib.Negacyclic (ZMod (2 ^ K - 1)) N) ×
    (Fin m → Cslib.Negacyclic (ZMod (2 ^ K - 1)) N)) (junk : List Bool) :
    pairOf m N K (p1 m N K (cellsOf (SigabaNeo.Lattices.encodeRing v) junk)).1
      (p1 m N K (cellsOf (SigabaNeo.Lattices.encodeRing v) junk)).2 = v := by
  have hK := K_pos_of_neZero K
  rw [p1_encodeRing hN]
  refine Prod.ext (funext fun i => Cslib.Negacyclic.ext (funext fun k => ?_))
    (funext fun i => Cslib.Negacyclic.ext (funext fun k => ?_))
  · simp only
    rw [coeffs_pairOf_fst m N K _ _ (by simp [blocksOf])]
    set a := (v.1 i).coeffs with ha
    have hR0 : ((((blocksOf v).map fun b => (b.headD []).map (regOf K)).getD i []).map red) =
        List.ofFn (fun s : Fin N => red (regOf K (Cslib.rotMatrix a ⟨0, hN⟩ s).val)) := by
      rw [List.getD_eq_getElem _ _ (by simp [blocksOf])]
      simp only [List.getElem_map, blocksOf, List.getElem_ofFn]
      obtain ⟨N', rfl⟩ : ∃ N', N = N' + 1 := ⟨N - 1, by omega⟩
      rw [List.ofFn_succ, List.headD_cons]
      simp [List.map_ofFn, ha]
      rfl
    rw [hR0]
    set R := List.ofFn (fun s : Fin N => red (regOf K (Cslib.rotMatrix a ⟨0, hN⟩ s).val))
    have hRok : RowOK N K R := by
      refine ⟨by simp [R], ?_⟩
      intro x hx
      simp only [R, List.mem_ofFn] at hx
      obtain ⟨s, rfl⟩ := hx
      refine ⟨by rw [length_red, length_regOf _ _ (val_lt_two_pow _)], ?_⟩
      rw [lsbVal_red_regOf_val]; exact ZMod.val_lt _
    have h0 : ∀ s : Fin N, ent K R 0 s = Cslib.rotMatrix a ⟨0, hN⟩ s := by
      intro s
      simp only [ent, Function.iterate_zero, id]
      rw [List.getD_eq_getElem _ _ (by simp [R]), List.getElem_ofFn, lsbVal_red_regOf_val,
        ZMod.natCast_zmod_val]
    rcases Nat.eq_zero_or_pos (k : ℕ) with hk | hk
    · have hk' : k = ⟨0, hN⟩ := Fin.ext hk
      rw [hk']
      refine Eq.trans (h0 ⟨0, hN⟩) ?_
      simp [Cslib.rotMatrix]
    · rw [ent_zero_of_pos hK hN R hRok k hk k.2]
      have := h0 ⟨N - k, by omega⟩
      simp only at this
      rw [this]
      simp only [Cslib.rotMatrix, Matrix.of_apply]
      rw [dite_eq_right_of_eq_false (eq_false (show ¬ (N - (k : ℕ) ≤ 0) by omega)), neg_neg]
      congr 1
      exact Fin.ext (by simp; omega)
  · simp only
    rw [coeffs_pairOf_snd, bOut, List.getD_eq_getElem _ _ (by
      simp [valsOf]; have := i.2; have := k.2; nlinarith)]
    simp only [List.getElem_map, valsOf, List.getElem_ofFn]
    rw [lsbVal_red_regOf_val, ZMod.natCast_zmod_val]
    simp only [idx_div i k, idx_mod i k]

end Encoded

/-! ### The verdict -/

section Verdict

variable {m N K : ℕ} [NeZero (2 ^ K - 1)]

/-- The emitted word of the check pass after the read pass is the encoding of the pair read. -/
theorem emitted_p1 (w junk : List Bool) :
    emitted (p2chunks N (p1 m N K (cellsOf w junk)).1 (p1 m N K (cellsOf w junk)).2) =
      SigabaNeo.Lattices.encodeRing
        (pairOf m N K (p1 m N K (cellsOf w junk)).1 (p1 m N K (cellsOf w junk)).2) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := shape_p1 m N K (cellsOf w junk)
  exact emitted_p2chunks_eq m N K _ _ h1 h2 h3 h4 h5

/-- **(c) The read pass on encoded words**: the shape of its registers, and the pair it reads. -/
theorem p1_encodeRing_spec (hN : 0 < N)
    (v : (Fin m → Cslib.Negacyclic (ZMod (2 ^ K - 1)) N) ×
      (Fin m → Cslib.Negacyclic (ZMod (2 ^ K - 1)) N)) (junk : List Bool) :
    let r := p1 m N K (cellsOf (SigabaNeo.Lattices.encodeRing v) junk)
    r.1.length = m ∧ (∀ r0 ∈ r.1, r0.length = N) ∧ (∀ r0 ∈ r.1, ∀ x ∈ r0, x.length = K) ∧
      r.2.length = m * N ∧ (∀ x ∈ r.2, x.length = K) ∧ pairOf m N K r.1 r.2 = v :=
  let h := shape_p1 m N K (cellsOf (SigabaNeo.Lattices.encodeRing v) junk)
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2, pairOf_p1_encodeRing hN v junk⟩

/-- **The verdict of the two passes**: the check accepts exactly the encoded words. -/
theorem checkOk_p1_iff (hN : 0 < N) (w junk : List Bool) :
    checkOk N (p1 m N K (cellsOf w junk)).1 (p1 m N K (cellsOf w junk)).2 (cellsOf w junk) =
        true ↔
      ∃ v : (Fin m → Cslib.Negacyclic (ZMod (2 ^ K - 1)) N) ×
        (Fin m → Cslib.Negacyclic (ZMod (2 ^ K - 1)) N), SigabaNeo.Lattices.encodeRing v = w := by
  rw [checkOk, okOf_emits_cellsOf, emitted_p1, decide_eq_true_iff]
  constructor
  · exact fun h => ⟨_, h⟩
  · rintro ⟨v, rfl⟩
    rw [pairOf_p1_encodeRing hN v junk]

/-- **When the check accepts, the pair read encodes to the word.** -/
theorem encodeRing_pairOf_of_checkOk (w junk : List Bool)
    (h : checkOk N (p1 m N K (cellsOf w junk)).1 (p1 m N K (cellsOf w junk)).2 (cellsOf w junk) =
      true) :
    SigabaNeo.Lattices.encodeRing
      (pairOf m N K (p1 m N K (cellsOf w junk)).1 (p1 m N K (cellsOf w junk)).2) = w := by
  rw [checkOk, okOf_emits_cellsOf, emitted_p1, decide_eq_true_iff] at h
  exact h

end Verdict

end SigabaNeo.IRMachines.ExpLUTParse

import SigabaNeoStd.Machines.Prog.WordModBlocks
import SigabaNeoStd.Circuit.WordComponent

/-!
# Common facts for the column implementations of the word Components

The tapes of a scalar residue Component (`SigabaNeo.Circuit.Word.residueComponent`) at the start hold the
parameter `w` (in `Nat.size w` bits) and then one `w`-bit word per input; at the end, one `w`-bit
word per output. Programs pad residues with two leading zeros (`w + 2` bits, so a modulus
`q < 2^w < 2^(w + 1)` leaves room for sums below `2 q`) and drop them at the end.
-/

namespace SigabaNeo.Circuit.Word

open SigabaNeo.Tape SigabaNeo.Tape.Prog

/-! ### Inputs and outputs of the scalar residue Components with three inputs -/

/-- The admissible inputs of a Component on three residues. -/
theorem admissible_residue3 {name : String} {outs : List String} {f : List ℕ → List ℕ}
    {ps : List ℕ} {xs : List (List ℕ)}
    (h : (residueComponent name ["a", "b", "q"] outs f).Admissible ps xs) :
    ∃ w a b q, ps = [w] ∧ xs = [[a], [b], [q]] ∧ a < 2 ^ w ∧ b < 2 ^ w ∧ q < 2 ^ w ∧ 0 < q ∧
      a < q ∧ b < q := by
  obtain ⟨hps, ⟨hxl, hsh⟩, hreq⟩ := h
  match ps, xs, hps, hxl with
  | [w], [xa, xb, xq], _, _ =>
    simp only [residueComponent, port, List.map_cons, List.map_nil, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hsh
    obtain ⟨⟨ha1, ha⟩, ⟨hb1, hb⟩, ⟨hq1, hq⟩⟩ := hsh
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp ha1
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hb1
    obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp hq1
    simp only [residueComponent, List.length_cons, List.length_nil, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, List.mem_range] at hreq
    have h0 := hreq.2 0 (by omega)
    have h1 := hreq.2 1 (by omega)
    simp only [arg, List.getD_cons_zero, List.getD_cons_succ, List.headD_cons] at hreq h0 h1
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Size.eval] at ha hb hq
    refine ⟨w, a, b, q, rfl, rfl, ?_, ?_, ?_, hreq.1, h0, h1⟩ <;> simpa using ‹_›

theorem inputStore_residue3 {name : String} {outs : List String} {f : List ℕ → List ℕ}
    (k : ℕ) (w a b q : ℕ) :
    (residueComponent name ["a", "b", "q"] outs f).inputStore k [w] [[a], [b], [q]] =
      ofList [Component.bitsBE (Nat.size w) w, Component.bitsBE w a, Component.bitsBE w b, Component.bitsBE w q] := by
  funext i
  simp [Component.inputStore, Component.words, residueComponent, port, Component.env, Size.eval]

theorem outputStore_residue1 {name : String} {ins : List String} {f : List ℕ → List ℕ}
    (k : ℕ) (w r : ℕ) :
    (residueComponent name ins ["r"] f).outputStore0 k [w] [[r]] = ofList [Component.bitsBE w r] := by
  funext i
  simp [Component.outputStore0, Component.words, residueComponent, port, Component.env, Size.eval]

theorem admissible_residue4 {name : String} {x y z : String} {outs : List String}
    {f : List ℕ → List ℕ} {ps : List ℕ} {xs : List (List ℕ)}
    (h : (residueComponent name [x, y, z, "q"] outs f).Admissible ps xs) :
    ∃ w a b t q, ps = [w] ∧ xs = [[a], [b], [t], [q]] ∧ a < 2 ^ w ∧ b < 2 ^ w ∧ t < 2 ^ w ∧
      q < 2 ^ w ∧ 0 < q ∧ a < q ∧ b < q ∧ t < q := by
  obtain ⟨hps, ⟨hxl, hsh⟩, hreq⟩ := h
  match ps, xs, hps, hxl with
  | [w], [xa, xb, xt, xq], _, _ =>
    simp only [residueComponent, port, List.map_cons, List.map_nil, List.zip_cons_cons,
      List.zip_nil_right, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hsh
    obtain ⟨⟨ha1, ha⟩, ⟨hb1, hb⟩, ⟨ht1, ht⟩, ⟨hq1, hq⟩⟩ := hsh
    obtain ⟨a, rfl⟩ := List.length_eq_one_iff.mp ha1
    obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp hb1
    obtain ⟨t, rfl⟩ := List.length_eq_one_iff.mp ht1
    obtain ⟨q, rfl⟩ := List.length_eq_one_iff.mp hq1
    simp only [residueComponent, List.length_cons, List.length_nil, Bool.and_eq_true,
      decide_eq_true_eq, List.all_eq_true, List.mem_range] at hreq
    have h0 := hreq.2 0 (by omega)
    have h1 := hreq.2 1 (by omega)
    have h2 := hreq.2 2 (by omega)
    simp only [arg, List.getD_cons_zero, List.getD_cons_succ, List.headD_cons] at hreq h0 h1 h2
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq, Size.eval] at ha hb ht hq
    refine ⟨w, a, b, t, q, rfl, rfl, ?_, ?_, ?_, ?_, hreq.1, h0, h1, h2⟩ <;> simpa using ‹_›

theorem inputStore_residue4 {name : String} {x y z : String} {outs : List String}
    {f : List ℕ → List ℕ} (k : ℕ) (w a b t q : ℕ) :
    (residueComponent name [x, y, z, "q"] outs f).inputStore k [w] [[a], [b], [t], [q]] =
      ofList [Component.bitsBE (Nat.size w) w, Component.bitsBE w a, Component.bitsBE w b, Component.bitsBE w t,
        Component.bitsBE w q] := by
  funext i
  simp [Component.inputStore, Component.words, residueComponent, port, Component.env, Size.eval]

theorem outputStore_residue2 {name : String} {ins : List String} {f : List ℕ → List ℕ}
    (k : ℕ) (w u v : ℕ) :
    (residueComponent name ins ["u", "v"] f).outputStore0 k [w] [[u], [v]] =
      ofList [Component.bitsBE w u, Component.bitsBE w v] := by
  funext i
  simp [Component.outputStore0, Component.words, residueComponent, port, Component.env, Size.eval]

/-! ### Implementations from programs -/

/-- The copies of `relay` cost at most `5 · #outputs` times the program when every path of the
program starts with a primitive. -/
theorem exactTime_relay_le_mul' (component : Component) {k : ℕ} {p : Prog k} (hch : p.charges = true)
    (s : Store k) :
    exactTime (relay component p) s ≤ (5 * component.outputs.length + 1) * exactTime p s := by
  have h1 := exactTime_relay_le component p s
  have h2 := maxLen_run_le_add p s
  have h3 := maxLen_le_exactTime p hch s
  have h4 : component.outputs.length * (2 * maxLen (run p s) + 3) ≤
      component.outputs.length * (5 * exactTime p s) := Nat.mul_le_mul_left _ (by omega)
  nlinarith

/-- **A column implementation** from a program writing its outputs on the first tapes, given the
two-sided bound of the program. -/
def columnsImpl (component : Component) (hshape : component.OutputsShaped) {k : ℕ} (p : Prog k) (cost : Size)
    (himpl : (componentMachine (relay component p)).Implements component
      fun ps => exactTime (relay component p) (canonStore component k ps))
    (hch : p.charges = true)
    (htight : ∃ C, 0 < C ∧ ∀ ps, ps.length = component.params.length →
      exactTime p (canonStore component k ps) ≤ C * (cost.eval 0 (component.env ps) + 1) ∧
        cost.eval 0 (component.env ps) ≤ C * exactTime p (canonStore component k ps))
    (htapes : component.requiredTapes ≤ k := by decide) : Impl component where
  label := "columns"
  cost := cost
  steps ps := exactTime (relay component p) (canonStore component k ps)
  size := descLenP (relay component p)
  shaped := hshape
  machine := ⟨_, himpl, htapes, (descLen_componentMachine _).le⟩
  tight := by
    obtain ⟨C, hC, h⟩ := htight
    refine ⟨(5 * component.outputs.length + 2) * C, by positivity, fun ps hps => ⟨?_, ?_⟩⟩
    · have h1 := exactTime_relay_le_mul' component hch (canonStore component k ps)
      have h2 := Nat.mul_le_mul_left (5 * component.outputs.length + 1) (h ps hps).1
      calc _ ≤ _ := h1
        _ ≤ _ := h2
        _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _
            (by omega))
    · have h1 := le_exactTime_relay component p (canonStore component k ps)
      calc _ ≤ C * exactTime p (canonStore component k ps) := (h ps hps).2
        _ ≤ C * exactTime (relay component p) (canonStore component k ps) := Nat.mul_le_mul_left _ h1
        _ ≤ _ := by
          rw [Nat.mul_comm (5 * component.outputs.length + 2) C, Nat.mul_assoc]
          exact Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ (by omega))

/-- The hypothesis of `wf_seqs`, `obl_seqs` for a list of primitives. -/
macro "prims_tac" : tactic => `(tactic| (simp only [List.forall_mem_cons, List.not_mem_nil,
  false_implies, implies_true, and_true]; repeat' constructor))

theorem bitsVal_pad_bitsBE {w x : ℕ} (hx : x < 2 ^ w) :
    bitsVal (false :: false :: Component.bitsBE w x) = x := by
  simp [bitsVal_bitsBE, Nat.mod_eq_of_lt hx]

theorem tail_tail_eq_drop (r : List Bool) : r.tail.tail = r.drop 2 := by
  rcases r with _ | ⟨_, _ | ⟨_, _⟩⟩ <;> rfl

/-- A word of `w + 2` bits whose value is below `2^w` loses its two leading zeros. -/
theorem tail_tail_eq_bitsBE {r : List Bool} {w : ℕ} (hl : r.length = w + 2) (hv : bitsVal r < 2 ^ w) :
    r.tail.tail = Component.bitsBE w (bitsVal r) := by
  rw [tail_tail_eq_drop]
  refine eq_bitsBE (by simp [hl]) (bitsVal_drop 2 r ?_)
  rwa [hl, Nat.add_sub_cancel]

/-! ### Stores as lists -/

theorem maxLen_ofList_le {k : ℕ} {l : List (List Bool)} {L : ℕ} (h : ∀ x ∈ l, x.length ≤ L) :
    maxLen (ofList l : Store k) ≤ L := by
  refine (maxLen_le_iff _ _).mpr fun i => ?_
  simp only [ofList_apply, List.getD_eq_getElem?_getD]
  cases hi : l[i.val]? with
  | none => simp
  | some x => exact h x (List.mem_of_getElem? hi)

theorem size_le_self (w : ℕ) : Nat.size w ≤ w := Nat.size_le.mpr Nat.lt_two_pow_self

/-- The value of a Component's cost `"w"` at the parameters `[w]` of a residue Component. -/
theorem eval_w {name : String} {ins outs : List String} {f : List ℕ → List ℕ} (w : ℕ) :
    (("w" : Size).eval 0 ((residueComponent name ins outs f).env [w])) = w := by
  simp [Component.env, residueComponent, Size.eval]

theorem eval_ww {name : String} {ins outs : List String} {f : List ℕ → List ℕ} (w : ℕ) :
    ((("w" : Size) * "w").eval 0 ((residueComponent name ins outs f).env [w])) = w * w := by
  change Size.eval 0 _ (.mul (.var "w") (.var "w")) = w * w
  simp [Component.env, residueComponent, Size.eval]

theorem eq_singleton_of_length {ps : List ℕ} (h : ps.length = 1) : ∃ w, ps = [w] := by
  match ps, h with
  | [w], _ => exact ⟨w, rfl⟩

end SigabaNeo.Circuit.Word

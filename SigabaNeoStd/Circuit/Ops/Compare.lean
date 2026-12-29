import SigabaNeoStd.Circuit.Ops.Shapes
import SigabaNeoStd.Circuit.Ops.Logic

/-!
# `Lt`, `EqW`, `Inc` on column primitives

Three tapes: `0` the parameter `W`, `1` and `2` the `W`-bit inputs. Each machine is a straight
line of primitives, `Θ(W)` steps:

* `Lt`: prefix both words with a `0` digit and subtract; the leading digit is the borrow.
* `EqW`: one `eq` primitive.
* `Inc`: build the word `0…01` of `W` bits and add.
-/

namespace SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines LogicTM

namespace CompareTM

/-! ### Inputs of the shape `W`, `a : 1 × W`, `b : 1 × W` -/

theorem admissible2 {component : Component} (hp : component.params = ["W"])
    (hi : component.inputs = [pt "a" 1 "W", pt "b" 1 "W"]) {ps : List ℕ} {xs : List (List ℕ)}
    (h : component.Admissible ps xs) :
    ∃ W a b, ps = [W] ∧ xs = [[a], [b]] ∧ a < 2 ^ W ∧ b < 2 ^ W := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  rw [hp] at hps
  rw [hi] at hxl hsh
  match ps, xs, hps, hxl with
  | [W], [aa, bb], _, _ =>
    simp only [pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq_or_imp, forall_eq, Size.eval] at hsh
    obtain ⟨⟨ha, ha'⟩, ⟨hb, hb'⟩⟩ := hsh
    have e : component.env [W] "W" = W := by simp [Component.env, hp]
    rw [e] at ha' hb'
    match aa, bb, ha, hb with
    | [a], [b], _, _ => exact ⟨W, a, b, rfl, rfl, by simpa using ha', by simpa using hb'⟩

theorem inputStore2 {component : Component} (hp : component.params = ["W"])
    (hi : component.inputs = [pt "a" 1 "W", pt "b" 1 "W"]) (W a b : ℕ) :
    component.inputStore 3 [W] [[a], [b]] =
      ofList [Component.bitsBE (Nat.size W) W, Component.bitsBE W a, Component.bitsBE W b] := by
  have e : component.env [W] "W" = W := by simp [Component.env, hp]
  funext i
  fin_cases i <;> simp [Component.inputStore, Component.words, hi, pt, Size.eval, e]

theorem outputStore1 {component : Component} (ho : component.outputs = [pt "c" 1 1]) (ps : List ℕ) (x : Bool) :
    component.outputStore0 3 ps [[x.toNat]] = ofList [[x]] := by
  funext i
  fin_cases i <;> simp [Component.outputStore0, Component.words, ho, pt, Size.eval, bitsBE_toNat]

theorem maxLen_ofList3 (W : ℕ) (A B : List Bool) (hA : A.length = W) (hB : B.length = W) :
    W ≤ maxLen (ofList [Component.bitsBE (Nat.size W) W, A, B] : Tape.Store 3) ∧
      maxLen (ofList [Component.bitsBE (Nat.size W) W, A, B] : Tape.Store 3) ≤ W := by
  constructor
  · have := le_maxLen_ofList (k := 3) [Component.bitsBE (Nat.size W) W, A, B] 1
    simpa [hA] using this
  · refine maxLen_ofList_le ?_
    have := size_le_self W
    simp [Component.length_bitsBE, hA, hB, this]

theorem canon2 {component : Component} (hp : component.params = ["W"])
    (hi : component.inputs = [pt "a" 1 "W", pt "b" 1 "W"]) (W : ℕ) :
    canon component 3 [W] = ofList [Component.bitsBE (Nat.size W) W, Component.bitsBE W 0, Component.bitsBE W 0] := by
  rw [canon, show component.zeroInputs [W] = [[0], [0]] by simp [Component.zeroInputs, hi, pt, Size.eval],
    inputStore2 hp hi]

theorem maxLen_canon2 {component : Component} (hp : component.params = ["W"])
    (hi : component.inputs = [pt "a" 1 "W", pt "b" 1 "W"]) (W : ℕ) :
    W ≤ maxLen (canon component 3 [W]) ∧ maxLen (canon component 3 [W]) ≤ W := by
  rw [canon2 hp hi]
  exact maxLen_ofList3 W _ _ (Component.length_bitsBE _ _) (Component.length_bitsBE _ _)

/-! ### `Lt` -/

def primsLt : List (Prim 3) := [.cons 2 false, .carry subBit 1 2, .pop 1 0, .clear 1, .clear 2]

def progLt : Prog 3 := line (.cons 1 false) primsLt

theorem run_progLt (A0 A B : List Bool) :
    run progLt (ofList [A0, A, B] : Tape.Store 3) = ofList [[(carryOp subBit A B).1]] := by
  funext i
  fin_cases i <;> simp [progLt, primsLt, line, run_prim, Prim.apply, ofList, carryOp, subBit]

theorem implementsLt :
    (toComponent (progM (relay Lt progLt))).Implements Lt
      fun ps => exactTime (relay Lt progLt) (canon Lt 3 ps) :=
  implements_prog Lt progLt (wf_line _ _) (coinFree_line _ _) (P := ∅) (by simp)
    (obp_line _ _) (fun _ => rfl) (by decide) fun ps xs h => by
    obtain ⟨W, a, b, rfl, rfl, ha, hb⟩ := admissible2 (component := Lt) rfl rfl h
    rw [inputStore2 (component := Lt) rfl rfl, run_progLt,
      subC_borrow _ _ (by simp [Component.length_bitsBE]), bitsVal_bitsBE, bitsVal_bitsBE,
      Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb]
    exact (outputStore1 (component := Lt) rfl _ _).symm

/-! ### `EqW` -/

def progEq : Prog 3 := line (.eq 1 2 0) [.clear 1, .clear 2]

theorem run_progEq (A0 A B : List Bool) :
    run progEq (ofList [A0, A, B] : Tape.Store 3) = ofList [[decide (A = B)]] := by
  funext i
  fin_cases i <;> simp [progEq, line, run_prim, Prim.apply, ofList]

theorem bitsBE_inj {W a b : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) :
    Component.bitsBE W a = Component.bitsBE W b ↔ a = b := by
  constructor
  · intro h
    have := congrArg bitsVal h
    rwa [bitsVal_bitsBE, bitsVal_bitsBE, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · rintro rfl; rfl

theorem implementsEq :
    (toComponent (progM (relay EqW progEq))).Implements EqW
      fun ps => exactTime (relay EqW progEq) (canon EqW 3 ps) :=
  implements_prog EqW progEq (wf_line _ _) (coinFree_line _ _) (P := ∅) (by simp)
    (obp_line _ _) (fun _ => rfl) (by decide) fun ps xs h => by
    obtain ⟨W, a, b, rfl, rfl, ha, hb⟩ := admissible2 (component := EqW) rfl rfl h
    rw [inputStore2 (component := EqW) rfl rfl, run_progEq]
    have e : decide (Component.bitsBE W a = Component.bitsBE W b) = decide (a = b) := by
      simp only [bitsBE_inj ha hb]
    rw [e]
    exact (outputStore1 (component := EqW) rfl _ _).symm

/-! ### `Inc` -/

def zOp : DigitOp := fun _ _ _ => (false, false)

theorem carryOp_zeroOp : ∀ xs ys : List Bool,
    (carryOp zOp xs ys).2 = List.replicate xs.length false
  | [], _ => rfl
  | x :: xs, ys => by simp [carryOp, zOp, carryOp_zeroOp xs, List.replicate_succ]

def progInc : Prog 3 :=
  line (.copy 2 1) [.carry zOp 2 2, .snoc 2 true, .tail 2, .carry addBit 1 2, .copy 0 1,
    .clear 1, .clear 2]

/-- The word `0…01` of `n` bits (empty for `n = 0`). -/
def oneW (n : ℕ) : List Bool := (List.replicate n false ++ [true]).tail

theorem length_oneW (n : ℕ) : (oneW n).length = n := by simp [oneW]

theorem bitsVal_replicate_false_append (n : ℕ) (l : List Bool) :
    bitsVal (List.replicate n false ++ l) = bitsVal l := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, bitsVal_cons_false, ih]

theorem bitsVal_oneW (n : ℕ) (hn : 0 < n) : bitsVal (oneW n) = 1 := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  simp only [oneW, List.replicate_succ, List.cons_append, List.tail_cons,
    bitsVal_replicate_false_append]
  rfl

theorem run_progInc (A0 A : List Bool) :
    run progInc (ofList [A0, A] : Tape.Store 3) =
      ofList [(carryOp addBit A (oneW A.length)).2] := by
  funext i
  fin_cases i <;> simp [progInc, line, run_prim, Prim.apply, ofList, carryOp_zeroOp, oneW]

theorem inc_word (W a : ℕ) :
    (carryOp addBit (Component.bitsBE W a) (oneW (Component.bitsBE W a).length)).2 =
      Component.bitsBE W ((a % 2 ^ W + 1) % 2 ^ W) := by
  refine eq_bitsBE (by simp [Component.length_bitsBE]) ?_
  rw [bitsVal_add _ _ (by simp [length_oneW]), bitsVal_bitsBE, Component.length_bitsBE]
  rcases Nat.eq_zero_or_pos W with rfl | hW
  · simp only [pow_zero, Nat.mod_one]
  · rw [bitsVal_oneW W hW]

theorem admissibleInc {ps : List ℕ} {xs : List (List ℕ)} (h : Inc.Admissible ps xs) :
    ∃ W a, ps = [W] ∧ xs = [[a]] ∧ a < 2 ^ W := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [W], [aa], _, _ =>
    simp only [Inc, pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons, List.not_mem_nil,
      or_false, forall_eq, Size.eval] at hsh
    obtain ⟨ha, ha'⟩ := hsh
    match aa, ha with
    | [a], _ => exact ⟨W, a, rfl, rfl, by simpa [Component.env, List.lookup] using ha'⟩

theorem inputStoreInc (W a : ℕ) :
    Inc.inputStore 3 [W] [[a]] = ofList [Component.bitsBE (Nat.size W) W, Component.bitsBE W a] := by
  funext i
  fin_cases i <;> simp [Component.inputStore, Component.words, Inc, pt, Size.eval, Component.env]

theorem implementsInc :
    (toComponent (progM (relay Inc progInc))).Implements Inc
      fun ps => exactTime (relay Inc progInc) (canon Inc 3 ps) :=
  implements_prog Inc progInc (wf_line _ _) (coinFree_line _ _) (P := ∅) (by simp)
    (obp_line _ _) (fun _ => rfl) (by decide) fun ps xs h => by
    obtain ⟨W, a, rfl, rfl, ha⟩ := admissibleInc h
    rw [inputStoreInc, run_progInc, inc_word, Nat.mod_eq_of_lt ha]
    funext i
    fin_cases i <;> simp [Component.outputStore0, Component.words, Inc, pt, Size.eval, Component.env, par,
      elem, port]

theorem maxLen_canonInc (W : ℕ) :
    W ≤ maxLen (canon Inc 3 [W]) ∧ maxLen (canon Inc 3 [W]) ≤ W := by
  rw [canon, show Inc.zeroInputs [W] = [[0]] by simp [Component.zeroInputs, Inc, pt, Size.eval],
    inputStoreInc]
  constructor
  · have := le_maxLen_ofList (k := 3) [Component.bitsBE (Nat.size W) W, Component.bitsBE W 0] 1
    simpa [Component.length_bitsBE] using this
  · refine maxLen_ofList_le ?_
    have := size_le_self W
    simp [Component.length_bitsBE, this]

/-! ### Running time -/

theorem steps_bounds (p : Prim 3) (ps : List (Prim 3)) (s : Tape.Store 3) (W : ℕ)
    (h : W ≤ maxLen s ∧ maxLen s ≤ W) :
    W ≤ exactTime (line p ps) s ∧
      exactTime (line p ps) s ≤ (ps.length + 1) * (2 * (ps.length + 1) + 3) * (W + 1) := by
  constructor
  · have := le_exactTime_line p ps s
    omega
  · refine (exactTime_line_le p ps s h.2).trans ?_
    have h1 : 2 * (W + ps.length + 1) + 3 ≤ (2 * (ps.length + 1) + 3) * (W + 1) := by nlinarith
    calc (ps.length + 1) * (2 * (W + ps.length + 1) + 3)
        ≤ (ps.length + 1) * ((2 * (ps.length + 1) + 3) * (W + 1)) := Nat.mul_le_mul_left _ h1
      _ = _ := by ring

end CompareTM

open CompareTM in
/-- **`Lt` on column primitives**: six primitives, `Θ(W)` steps. -/
def Lt.tm : Impl Lt :=
  progImpl Lt Lt.shaped progLt "W" implementsLt rfl
    ⟨100, by norm_num, fun ps hps => by
    match ps, hps with
    | [W], _ =>
      have h : W ≤ exactTime progLt (canon Lt 3 [W]) ∧ exactTime progLt (canon Lt 3 [W]) ≤
          (primsLt.length + 1) * (2 * (primsLt.length + 1) + 3) * (W + 1) :=
        steps_bounds (.cons 1 false) primsLt _ W (maxLen_canon2 (component := Lt) rfl rfl W)
      have e : Lt.env [W] "W" = W := rfl
      simp only [Size.eval, e]
      simp only [primsLt, List.length_cons, List.length_nil] at h
      constructor <;> omega⟩

open CompareTM in
/-- **`EqW` on column primitives**: three primitives, `Θ(W)` steps. -/
def EqW.tm : Impl EqW :=
  progImpl EqW EqW.shaped progEq "W" implementsEq rfl
    ⟨100, by norm_num, fun ps hps => by
    match ps, hps with
    | [W], _ =>
      have h : W ≤ exactTime progEq (canon EqW 3 [W]) ∧ exactTime progEq (canon EqW 3 [W]) ≤
          (2 + 1) * (2 * (2 + 1) + 3) * (W + 1) :=
        steps_bounds (.eq 1 2 0) [.clear 1, .clear 2] _ W (maxLen_canon2 (component := EqW) rfl rfl W)
      have e : EqW.env [W] "W" = W := rfl
      simp only [Size.eval, e]
      constructor <;> omega⟩

open CompareTM in
/-- **`Inc` on column primitives**: eight primitives, `Θ(W)` steps. -/
def Inc.tm : Impl Inc :=
  progImpl Inc Inc.shaped progInc "W" implementsInc rfl
    ⟨200, by norm_num, fun ps hps => by
    match ps, hps with
    | [W], _ =>
      have h : W ≤ exactTime progInc (canon Inc 3 [W]) ∧ exactTime progInc (canon Inc 3 [W]) ≤
          (7 + 1) * (2 * (7 + 1) + 3) * (W + 1) :=
        steps_bounds (.copy 2 1) [.carry zOp 2 2, .snoc 2 true, .tail 2, .carry addBit 1 2,
          .copy 0 1, .clear 1, .clear 2] _ W (maxLen_canonInc W)
      have e : Inc.env [W] "W" = W := rfl
      simp only [Size.eval, e]
      constructor <;> omega⟩

end SigabaNeo.Circuit.Ops

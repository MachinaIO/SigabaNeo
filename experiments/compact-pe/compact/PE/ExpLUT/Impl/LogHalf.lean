import PE.ExpLUT.Impl.Short

/-!
# Halving and logarithmic multiplication of words modulo `2^K - 1`

`WordHalf` rotates a `K`-bit word right by one bit. Modulo the Mersenne
number `q = 2^K - 1` this is multiplication by `2^(K-1)`, the inverse of two.
`LogMul` orients its first operand like `ShortMul`, reduces the second operand,
and runs exactly `Nat.size K` double-and-add rounds over the low bits of the
first operand, counted by a copy of the width tape.
-/

namespace AdvancedCryptography.ExpLUT.Arch.LogHalf
open Cslib Turing SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog
open SigabaNeo.ComponentMachines SigabaNeo.ComponentMachines.ExpLUTArith

/-! ### Shared bit facts -/

/-- Broadcast the last digit of a word whose marker word has its single set bit last. -/
def lowOp : DigitOp := fun x y c => ((if y then x else c), (if y then x else c))

theorem carryOp_lowOp (b : Bool) : ∀ a : List Bool,
    carryOp lowOp (a ++ [b]) (List.replicate a.length false ++ [true]) =
      (b, List.replicate (a.length + 1) b)
  | [] => by simp [carryOp, lowOp]
  | x :: a => by
    have ih := carryOp_lowOp b a
    simp only [List.cons_append, List.length_cons, List.replicate_succ, carryOp,
      List.headD_cons, List.tail_cons, ih, lowOp, Bool.false_eq_true, ite_false]

theorem bitsBE_succ (n x : ℕ) :
    Component.bitsBE (n + 1) x = Component.bitsBE n (x / 2) ++ [x.testBit 0] := by
  unfold Component.bitsBE
  rw [List.range_succ_eq_map, List.map_cons, List.reverse_cons, List.map_map]
  congr 2
  apply List.map_congr_left
  intro i _
  simp [Nat.testBit_div_two]

theorem carryOp_takeOp'_take : ∀ (xs ys : List Bool), xs.length ≤ ys.length →
    (carryOp takeOp' xs ys).2 = ys.take xs.length
  | [], _, _ => rfl
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [carryOp, takeOp', List.headD_cons, List.tail_cons, List.length_cons,
      List.take_succ_cons]
    rw [carryOp_takeOp'_take xs ys (by simpa using h)]

theorem toNat_testBit_zero (x : ℕ) : (x.testBit 0).toNat = x % 2 := by
  rw [Nat.testBit_zero]
  rcases Nat.mod_two_eq_zero_or_one x with h | h <;> simp [h]

/-! ### WordHalf -/

/-- Rotation of a `K`-bit word by one bit to the right. -/
def half (K x : ℕ) : ℕ := if K = 0 then 0 else x % 2 * 2 ^ (K - 1) + x / 2

def halfIr : Component where
  name := "WordHalf"
  params := ["K"]
  inputs := [pt "x" 1 "K", pt "y" 1 "K"]
  outputs := [pt "z" 1 "K"]
  meaning ps xs _ := [[half (par ps 0) ((port xs 0).getD 0 0)]]

theorem half_lt (K x : ℕ) (hx : x < 2 ^ K) : half K x < 2 ^ K := by
  unfold half
  split_ifs with h
  · positivity
  · obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    rw [pow_succ] at hx ⊢
    have : x / 2 < 2 ^ n := by omega
    rcases Nat.mod_two_eq_zero_or_one x with h2 | h2 <;> rw [h2] <;> omega

theorem halfIr_env (K : ℕ) : halfIr.env [K] "K" = K := by simp [halfIr, Component.env]

theorem half_inputs {ps : List ℕ} {xs : List (List ℕ)} (h : halfIr.Admissible ps xs) :
    ∃ K x y, ps = [K] ∧ xs = [[x], [y]] ∧ x < 2 ^ K ∧ y < 2 ^ K := by
  obtain ⟨hps, ⟨hxs, hs⟩, -⟩ := h
  change ps.length = 1 at hps
  change xs.length = 2 at hxs
  match ps, xs, hps, hxs with
  | [K], [X, Y], _, _ =>
    simp [halfIr, pt, Component.env, Size.eval] at hs
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hs.1.1
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hs.2.1
    exact ⟨K, x, y, rfl, rfl, hs.1.2 x (by simp), hs.2.2 y (by simp)⟩

theorem half_shaped : halfIr.OutputsShaped := by
  intro ps xs h cs _
  obtain ⟨K, x, y, rfl, rfl, hx, -⟩ := half_inputs h
  simp [Component.Shaped, halfIr, pt, Component.env, Size.eval, par, port, half_lt K x hx]

/-- Tape 0 holds the width, tapes 1 and 2 the operands, tape 3 is scratch. -/
abbrev HP := Prog 4
abbrev HS := Tape.Store 4

def halfBody : HP := seqs (setZero 2)
  [.prim (.snoc 2 true), .prim (.tail 2), .prim (.copy 3 1), .prim (.carry lowOp 3 2),
   .prim (.consHead 1 3), .prim (.carry takeOp' 3 1), .prim (.copy 1 3),
   .prim (.clear 2), .prim (.clear 3)]

def halfProg : HP := .seq (.prim (.clear 0)) (.ifBlank 1 (.prim (.clear 0)) halfBody)

theorem half_wf : halfProg.WF := by
  simp only [halfProg, halfBody, seqs, setZero, WF, and_self]

theorem half_cf : halfProg.CoinFree := rfl

theorem half_free : halfProg.LoopFree := by
  simp [halfProg, halfBody, seqs, setZero, LoopFree]

theorem half_ob : halfProg.Obl := by
  have hb : halfBody.Obl := by
    apply obl_seqs (.prim _)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    repeat' constructor
  exact .seq (.prim _) (.ifBlank _ (.prim _) hb)

def halfInit (K x y : ℕ) : HS :=
  fun i => [Component.bitsBE (Nat.size K) K, Component.bitsBE K x, Component.bitsBE K y].getD i.val []

theorem half_input_eq (K x y : ℕ) : halfIr.inputStore 4 [K] [[x],[y]] = halfInit K x y := by
  funext i
  simp [halfInit, Component.inputStore, Component.words, halfIr, pt, Size.eval, Component.env]

theorem half_output_eq (K v : ℕ) :
    halfIr.outputStore 4 [K] [[v]] = fun i => [[], Component.bitsBE K v].getD i.val [] := by
  funext i
  simp [Component.outputStore, Component.words, halfIr, pt, Size.eval, Component.env]

theorem rotate_word (n x : ℕ) (hx : x < 2 ^ (n + 1)) :
    x.testBit 0 :: Component.bitsBE n (x / 2) = Component.bitsBE (n + 1) (half (n + 1) x) := by
  apply eq_bitsBE (by simp)
  have hx2 : x / 2 < 2 ^ n := by rw [pow_succ] at hx; omega
  rw [bitsVal, Component.length_bitsBE, bitsVal_bitsBE_of_lt hx2, toNat_testBit_zero]
  simp [half]

theorem half_run (ps : List ℕ) (xs : List (List ℕ)) (h : halfIr.Admissible ps xs) :
    run halfProg (halfIr.inputStore 4 ps xs) = halfIr.outputStore 4 ps (halfIr.meaning ps xs []) := by
  obtain ⟨K, x, y, rfl, rfl, hx, hy⟩ := half_inputs h
  change _ = halfIr.outputStore 4 [K] [[half K x]]
  rw [half_input_eq, half_output_eq, halfProg, run_seq, run_prim, Prim.apply, run_ifBlank]
  by_cases hk : K = 0
  · subst K
    rw [ite_eq_left (by rfl), run_prim, Prim.apply]
    funext i
    fin_cases i <;> rfl
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  have hn : (Function.update (halfInit (n+1) x y) 0 []) 1 ≠ [] := by
    simp [halfInit, Component.bitsBE]
  rw [ite_eq_right hn]
  have h1 : (halfInit (n+1) x y) 1 = Component.bitsBE n (x / 2) ++ [x.testBit 0] := by
    rw [← bitsBE_succ]; rfl
  have h2 : (halfInit (n+1) x y) 2 = Component.bitsBE (n+1) y := rfl
  have h3 : (halfInit (n+1) x y) 3 = [] := rfl
  have hz : (carryOp zeroOp (Component.bitsBE (n+1) y) (Component.bitsBE (n+1) y)).2 =
      List.replicate (n+1) false := by
    rw [carryOp_zeroOp_snd, Component.length_bitsBE]
  rw [← rotate_word n x hx]
  generalize x.testBit 0 = b at h1 ⊢
  have hlA : (Component.bitsBE n (x / 2)).length = n := Component.length_bitsBE _ _
  generalize Component.bitsBE n (x / 2) = a at h1 hlA ⊢
  subst hlA
  have hm : (List.replicate (a.length+1) false ++ [true]).tail =
      List.replicate a.length false ++ [true] := by
    simp [List.replicate_succ]
  have hl := carryOp_lowOp b a
  have ht : (carryOp takeOp' (List.replicate (a.length + 1) b) (b :: (a ++ [b]))).2 = b :: a := by
    rw [carryOp_takeOp'_take _ _ (by simp)]
    simp
  funext i
  fin_cases i <;>
    simp [halfBody, seqs, setZero, run_prim, Prim.apply, h1, h2, hz, hm, hl, ht]

theorem half_canon (K : ℕ) : canon halfIr 4 [K] = halfInit K 0 0 := by
  rw [canon, ← half_input_eq]
  rfl

theorem half_width (K : ℕ) : maxLen (halfInit K 0 0) = K := by
  apply le_antisymm
  · apply (maxLen_le_iff _ _).mpr
    intro i
    apply ArithAddTM.length_getD_le
    simp [ArithAddTM.size_le_self]
  · have h := length_le_maxLen (halfInit K 0 0) 1
    change (Component.bitsBE K 0).length ≤ _ at h
    rwa [Component.length_bitsBE] at h

theorem half_time :
    ∃ C, 0 < C ∧ ∀ ps, ps.length = halfIr.params.length →
      exactTime halfProg (canon halfIr 4 ps) ≤ C * ((Size.var "K").eval 0 (halfIr.env ps) + 1) ∧
      (Size.var "K").eval 0 (halfIr.env ps) ≤ C * exactTime halfProg (canon halfIr 4 ps) := by
  let n := pcount halfProg
  let C := n * (2 * n + 7) + 1
  have hc : 0 < C := Nat.succ_pos _
  refine ⟨C, hc, fun ps hp => ?_⟩
  obtain ⟨K, rfl⟩ := List.length_eq_one_iff.mp (show ps.length = 1 from hp)
  simp only [half_canon, Size.eval, halfIr_env]
  constructor
  · refine (exactTime_le_timeBound _ half_cf K _ (half_width K).le).trans ?_
    refine (timeBound_le_pcount _ half_free K).trans ?_
    change n * (2 * (K + n) + 5) ≤ C * (K + 1)
    calc
      _ ≤ n * ((2 * n + 7) * (K + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  · refine le_trans ?_ (Nat.le_mul_of_pos_left _ hc)
    rw [halfProg, exactTime_seq, exactTime_prim, half_width]
    omega

noncomputable def halfImpl : Impl halfIr where
  label := "tm"
  cost := "K"
  steps ps := exactTime halfProg (canon halfIr 4 ps)
  size := 6 * halfProg.size * 3 ^ 4 * ComponentMachine.entryBits 4 halfProg.size
  shaped := half_shaped
  machine := ⟨_, implements_prog_direct _ _ half_wf half_cf (P := ∅) (by simp)
    (ObP.of_obl half_ob half_cf (by simp)) (fun _ => rfl) half_run,
    show (3 : ℕ) ≤ 4 by decide, by rw [descLen_toComponent, card_state]⟩
  tight := half_time

section HalfField
open SigabaNeo.Lattices

theorem half_eq {K : ℕ} [NeZero (modQ K)] (hk : 0 < K) (x : ZMod (modQ K)) :
    half K x.val = ((2 : ZMod (modQ K)) ^ (K - 1) * x).val := by
  obtain ⟨n, rfl⟩ : ∃ n, K = n + 1 := ⟨K - 1, by omega⟩
  have hv := ZMod.val_lt x
  set v := x.val with hvdef
  have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by rw [pow_succ]; ring
  have hq : modQ (n + 1) = 2 ^ (n + 1) - 1 := rfl
  have h1 : 1 ≤ 2 ^ n := Nat.one_le_two_pow
  simp only [half, Nat.add_sub_cancel, Nat.add_one_ne_zero, ite_false]
  have hlt : v % 2 * 2 ^ n + v / 2 < modQ (n + 1) := by
    rcases Nat.mod_two_eq_zero_or_one v with h | h <;> rw [h] <;> omega
  have h2 : 2 * (v % 2 * 2 ^ n + v / 2) = v + v % 2 * modQ (n + 1) := by
    rcases Nat.mod_two_eq_zero_or_one v with h | h <;> rw [h] <;> omega
  generalize hh : v % 2 * 2 ^ n + v / 2 = h at hlt h2 ⊢
  have hcast : (2 : ZMod (modQ (n + 1))) * (h : ZMod (modQ (n + 1))) = x := by
    have := congrArg (fun t : ℕ => (t : ZMod (modQ (n + 1)))) h2
    simp only [Nat.cast_mul, Nat.cast_add, ZMod.natCast_self, mul_zero, add_zero,
      Nat.cast_ofNat] at this
    rw [this, hvdef, ZMod.natCast_zmod_val]
  have hpow : (2 : ZMod (modQ (n + 1))) ^ (n + 1) = 1 := by
    have : ((2 ^ (n + 1) : ℕ) : ZMod (modQ (n + 1))) = ((modQ (n + 1) + 1 : ℕ) : ZMod (modQ (n + 1))) := by
      congr 1; rw [hq]; omega
    simpa [ZMod.natCast_self] using this
  rw [← hcast, ← mul_assoc, ← pow_succ, hpow, one_mul, ZMod.val_natCast, Nat.mod_eq_of_lt hlt]

end HalfField

/-! ### LogMul -/

/-- The oriented magnitude of `x`, truncated to `Nat.size K` bits, times the oriented `y`. -/
def mulValue (K x y : ℕ) : ℕ :=
  let b := hd (Component.bitsBE K x)
  if K = 0 then 0 else
    Short.adjust K x b % 2 ^ Nat.size K * Short.adjust K y b % modQ K

def mulIr : Component where
  name := "LogMul"
  params := ["K"]
  inputs := [pt "x" 1 "K", pt "y" 1 "K"]
  outputs := [pt "z" 1 "K"]
  meaning ps xs _ :=
    [[mulValue (par ps 0) ((port xs 0).getD 0 0) ((port xs 1).getD 0 0)]]

theorem mulValue_lt (K x y : ℕ) : mulValue K x y < 2 ^ K := by
  by_cases h : K = 0
  · simp [mulValue, h]
  have ⟨hl, hu⟩ := Short.modulus (Nat.pos_of_ne_zero h)
  simp only [mulValue, h, ite_false]
  exact (Nat.mod_lt _ hl).trans hu

theorem mulIr_env (K : ℕ) : mulIr.env [K] "K" = K := by simp [mulIr, Component.env]

theorem mul_shaped : mulIr.OutputsShaped := by
  intro ps xs h cs _
  have hps : ps.length = 1 := h.1
  obtain ⟨K, rfl⟩ := List.length_eq_one_iff.mp hps
  simp [Component.Shaped, mulIr, pt, Component.env, Size.eval, par, mulValue_lt]

theorem mul_inputs {ps : List ℕ} {xs : List (List ℕ)} (h : mulIr.Admissible ps xs) :
    ∃ K x y, ps = [K] ∧ xs = [[x], [y]] ∧ x < 2 ^ K ∧ y < 2 ^ K := by
  obtain ⟨hps, ⟨hxs, hs⟩, -⟩ := h
  change ps.length = 1 at hps
  change xs.length = 2 at hxs
  match ps, xs, hps, hxs with
  | [K], [X, Y], _, _ =>
    simp [mulIr, pt, Component.env, Size.eval] at hs
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hs.1.1
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hs.2.1
    exact ⟨K, x, y, rfl, rfl, hs.1.2 x (by simp), hs.2.2 y (by simp)⟩

/-- Tapes as in `Short`, plus the round counter on tape 8. Tape 7 is scratch. -/
def lowBit : Short.P := seqs (.prim (.copy 7 1)) [.prim (.carry lowOp 7 6)]
def accum : Short.P := .seq (.ifBit 7 (add 4 2) (.prim (.carry keepOp 4 2))) (condSub 4 3 7)
def dbl : Short.P := .seq (add 2 2) (condSub 2 3 7)
def shift : Short.P :=
  seqs (.prim (.copy 7 1)) [.prim (.cons 7 false), .prim (.carry takeOp' 1 7), .prim (.clear 7)]
def mulStep : Short.P := seqs lowBit [accum, dbl, shift]
def pre : Short.P := seqs (Short.orient .times) [Short.pad, condSub 2 3 7]
def post : Short.P := .seq (.prim (.copy 1 4)) Short.finish
def mulMain : Short.P := seqs pre [.loop 8 mulStep, post]
def mulProg : Short.P :=
  seqs (.prim (.copy 8 0)) [.prim (.clear 0), .ifBlank 1 (.prim (.clear 8)) mulMain]

theorem step_pres8 : mulStep.Preserves 8 := by
  simp [mulStep, lowBit, accum, dbl, shift, seqs, condSub, Preserves, Prim.writes]

theorem step_cf : mulStep.CoinFree := rfl
theorem pre_cf : pre.CoinFree := rfl
theorem post_cf : post.CoinFree := rfl
theorem mul_cf : mulProg.CoinFree := rfl

theorem step_free : mulStep.LoopFree := by
  simp [mulStep, lowBit, accum, dbl, shift, seqs, condSub, LoopFree]

theorem pre_free : pre.LoopFree := by
  simp [pre, seqs, Short.orient, Short.changeSigns, Short.pad, setZero, condSub, LoopFree]

theorem post_free : post.LoopFree := by
  simp [post, Short.finish, seqs, LoopFree]

theorem pre_pres8 : pre.Preserves 8 := by
  simp [pre, seqs, Short.orient, Short.changeSigns, Short.pad, setZero, condSub, Preserves,
    Prim.writes]

theorem mul_wf : mulProg.WF := by
  have hs : mulStep.WF := by
    simp only [mulStep, lowBit, accum, dbl, shift, seqs, WF, wf_condSub, and_self]
  have hp : pre.WF := by
    simp only [pre, seqs, Short.orient, Short.changeSigns, Short.pad, setZero, WF,
      wf_condSub, and_self]
  have hq : post.WF := by
    simp only [post, Short.finish, seqs, WF, and_self]
  exact ⟨trivial, trivial, trivial, hp, ⟨hs, step_pres8⟩, hq⟩

theorem mul_ob : mulProg.Obl := by
  have hs : mulStep.Obl :=
    .seq (.seq (.prim _) (.prim _)) (.seq (.seq (.ifBit _ (.prim _) (.prim _) rfl)
      (obl_condSub ..)) (.seq (.seq (.prim _) (obl_condSub ..))
        (.seq (.prim _) (.seq (.prim _) (.seq (.prim _) (.prim _))))))
  have hp : pre.Obl := by
    refine .seq (.ifBit _ (.seq (.prim _) (.prim _)) (.seq (.prim _) (.prim _)) rfl)
      (.seq ?_ (obl_condSub ..))
    apply obl_seqs (.prim _)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    repeat' constructor
  have hq : post.Obl := by
    refine .seq (.prim _) ?_
    apply obl_seqs (.prim _)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    repeat' constructor
  exact .seq (.prim _) (.seq (.prim _) (.ifBlank _ (.prim _) (.seq hp (.seq (.loop _ hs) hq))))

section MulRun
open Short

variable {K x y r : ℕ}

theorem one_word (K : ℕ) : List.replicate K false ++ [true] = wide K 1 :=
  wide_eq (by simp) (bitsVal_rep_append K true)

theorem run_lowBit {s : S} (h : Holds K x y r s) :
    run lowBit s = Function.update s 7 (List.replicate (K + 1) (x.testBit 0)) := by
  have h1 : s 1 = Component.bitsBE K (x / 2) ++ [x.testBit 0] := by rw [h.lhs, wide, bitsBE_succ]
  have h6 : s 6 = List.replicate (Component.bitsBE K (x / 2)).length false ++ [true] := by
    rw [h.one, Component.length_bitsBE, one_word]
  have hl := carryOp_lowOp (x.testBit 0) (Component.bitsBE K (x / 2))
  rw [← h1, ← h6, Component.length_bitsBE] at hl
  simp only [lowBit, run_seqs_cons, run_seqs_nil, run_prim, Prim.apply, Function.update_self,
    Function.update_of_ne (show (6 : Fin 9) ≠ 7 by decide), hl, Function.update_idem]

theorem run_accum (hk : 0 < K) (hy : y < modQ K) (hr : r < modQ K) {s : S}
    (h : Holds K x y r s) (b : Bool) (hb : hd (s 7) = b) :
    Holds K x y ((r + b.toNat * y) % modQ K) (run accum s) := by
  have hq := (modulus hk).2
  let t := run (.ifBit 7 (add 4 2) (.prim (.carry keepOp 4 2)) : S → S |> fun _ => P) s
  have ht : Holds K x y (r + b.toNat * y)
      (run (.ifBit 7 (add 4 2) (.prim (.carry keepOp 4 2)) : P) s) := by
    rw [run_ifBit, hb]
    cases b
    · constructor <;> simp [run_prim, Prim.apply, carryOp_keepOp, h.blank, h.lhs, h.rhs,
        h.modulus, h.acc, h.zero, h.one]
    · constructor <;> simp [run_prim, Prim.apply, h.blank, h.lhs, h.rhs,
        h.modulus, h.acc, h.zero, h.one, add_words (hr.trans hq) (hy.trans hq)]
  rw [accum, run_seq, red (by decide) (by decide) _ ht.modulus ht.acc hk
    (by cases b <;> simp <;> omega)]
  constructor <;> simp [ht.blank, ht.lhs, ht.rhs, ht.modulus, ht.zero, ht.one]

theorem run_dbl (hk : 0 < K) (hy : y < modQ K) {s : S} (h : Holds K x y r s) :
    Holds K x (2 * y % modQ K) r (run dbl s) := by
  have hq := (modulus hk).2
  have ht : Holds K x (y + y) r (run (add 2 2 : P) s) := by
    constructor <;> simp [run_prim, Prim.apply, h.blank, h.lhs, h.rhs,
      h.modulus, h.acc, h.zero, h.one, add_words (hy.trans hq) (hy.trans hq)]
  rw [dbl, run_seq, red (by decide) (by decide) _ ht.modulus ht.rhs hk (by omega), two_mul]
  constructor <;> simp [ht.blank, ht.lhs, ht.acc, ht.modulus, ht.zero, ht.one]

theorem run_shift (hx : x < 2 ^ K) {s : S} (h : Holds K x y r s) :
    Holds K (x / 2) y r (run shift s) := by
  have h1 : s 1 = Component.bitsBE K (x / 2) ++ [x.testBit 0] := by rw [h.lhs, wide, bitsBE_succ]
  have hx2 : x / 2 < 2 ^ K := by omega
  have ht : (carryOp takeOp' (s 1) (false :: s 1)).2 = wide K (x / 2) := by
    rw [carryOp_takeOp'_take _ _ (by simp), h1, ← widen hx2]
    simp
  constructor <;> simp [shift, seqs, run_prim, Prim.apply, ht, h.blank, h.rhs,
    h.modulus, h.acc, h.zero, h.one]

theorem run_mulStep (hk : 0 < K) (hx : x < 2 ^ K) (hy : y < modQ K) (hr : r < modQ K)
    {s : S} (h : Holds K x y r s) :
    Holds K (x / 2) (2 * y % modQ K) ((r + x % 2 * y) % modQ K) (run mulStep s) := by
  have hl := run_lowBit h
  have hl' : Holds K x y r (run lowBit s) := by
    rw [hl]
    constructor <;> simp [h.blank, h.lhs, h.rhs, h.modulus, h.acc, h.zero, h.one]
  have ha := run_accum hk hy hr hl' (x.testBit 0) (by rw [hl]; simp [hd, List.replicate_succ])
  rw [toNat_testBit_zero] at ha
  have hd' := run_dbl hk hy ha
  have hs := run_shift hx hd'
  simpa [mulStep, seqs] using hs

theorem holds_tailAt {s : S} (h : Holds K x y r s) : Holds K x y r (tailAt 8 s) := by
  constructor <;> simp [tailAt, h.blank, h.lhs, h.rhs, h.modulus, h.acc, h.zero, h.one]

theorem acc_step (q a y j : ℕ) :
    (a % 2 ^ j * y % q + a / 2 ^ j % 2 * (2 ^ j * y % q)) % q = a % 2 ^ (j + 1) * y % q := by
  have e : a % 2 ^ (j + 1) = a % 2 ^ j + 2 ^ j * (a / 2 ^ j % 2) := Nat.mod_pow_succ
  have m : a % 2 ^ j * y % q + a / 2 ^ j % 2 * (2 ^ j * y % q) ≡
      a % 2 ^ j * y + a / 2 ^ j % 2 * (2 ^ j * y) [MOD q] :=
    (Nat.mod_modEq _ q).add ((Nat.mod_modEq _ q).mul_left _)
  rw [e]
  have : (a % 2 ^ j + 2 ^ j * (a / 2 ^ j % 2)) * y =
      a % 2 ^ j * y + a / 2 ^ j % 2 * (2 ^ j * y) := by ring
  rw [this]
  exact m

theorem dbl_step (q y j : ℕ) : 2 * (2 ^ j * y % q) % q = 2 ^ (j + 1) * y % q := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, pow_succ]
  ring_nf

theorem run_rounds (hk : 0 < K) (a y0 : ℕ) (ha : a < 2 ^ K) (_hy0 : y0 < modQ K) :
    ∀ n j (s : S), Holds K (a / 2 ^ j) (2 ^ j * y0 % modQ K) (a % 2 ^ j * y0 % modQ K) s →
      (s 8).length = n →
      Holds K (a / 2 ^ (j + n)) (2 ^ (j + n) * y0 % modQ K) (a % 2 ^ (j + n) * y0 % modQ K)
        ((roundStep 8 mulStep)^[n] s) ∧ ((roundStep 8 mulStep)^[n] s) 8 = [] := by
  have hl := (modulus hk).1
  intro n
  induction n with
  | zero =>
    intro j s h hn
    exact ⟨by simpa using h, List.length_eq_zero_iff.mp hn⟩
  | succ n ih =>
    intro j s h hn
    rw [Function.iterate_succ_apply]
    have hx : a / 2 ^ j < 2 ^ K := lt_of_le_of_lt (Nat.div_le_self _ _) ha
    have hr := run_mulStep hk hx (Nat.mod_lt _ hl) (Nat.mod_lt _ hl) (holds_tailAt h)
    rw [Nat.div_div_eq_div_mul, ← pow_succ, dbl_step, acc_step] at hr
    have h8 : run mulStep (tailAt 8 s) 8 = (s 8).tail := by
      rw [run_eq_of_preserves _ step_cf step_pres8]; simp [tailAt]
    have := ih (j + 1) _ hr (by rw [h8, List.length_tail, hn]; rfl)
    rwa [show j + 1 + n = j + (n + 1) by omega] at this

/-- The store before the loop. -/
def start (K x y : ℕ) : S :=
  Function.update (Function.update (initial K x y) 8 (Component.bitsBE (Nat.size K) K)) 0 []

theorem run_pre (hk : 0 < K) (hx : x < 2 ^ K) (hy : y < 2 ^ K) :
    Holds K (adjust K x (hd (Component.bitsBE K x))) (adjust K y (hd (Component.bitsBE K x)) % modQ K) 0
      (run pre (start K x y)) ∧ run pre (start K x y) 8 = Component.bitsBE (Nat.size K) K := by
  have ⟨hl, hu⟩ := modulus hk
  have sx : start K x y 1 = Component.bitsBE K x := rfl
  have sy : start K x y 2 = Component.bitsBE K y := rfl
  obtain ⟨h0, h1, h2⟩ := run_orient .times (start K x y) sx sy hx hy
  have hp := run_pad _ (h0.trans rfl) h1 h2 (adjust_lt hx _) (adjust_lt hy _)
  simp only [flipX, flipY] at hp
  have hya : adjust K y (hd (Component.bitsBE K x)) < 2 * modQ K := by
    have := adjust_lt hy (hd (Component.bitsBE K x))
    have e : modQ K = 2 ^ K - 1 := rfl
    omega
  refine ⟨?_, ?_⟩
  · simp only [pre, run_seqs_cons, run_seqs_nil]
    rw [red (by decide) (by decide) _ hp.modulus hp.rhs hk hya]
    constructor <;> simp [hp.blank, hp.lhs, hp.acc, hp.modulus, hp.zero, hp.one]
  · rw [run_eq_of_preserves _ pre_cf pre_pres8]; rfl

theorem run_main (hk : 0 < K) (hx : x < 2 ^ K) (hy : y < 2 ^ K) :
    run mulMain (start K x y) = fun i => [[], Component.bitsBE K (mulValue K x y)].getD i.val [] := by
  obtain ⟨hp, h8⟩ := run_pre hk hx hy
  set b := hd (Component.bitsBE K x)
  have ⟨hl, hu⟩ := modulus hk
  have h0 : Holds K (adjust K x b / 2 ^ 0) (2 ^ 0 * (adjust K y b % modQ K) % modQ K)
      (adjust K x b % 2 ^ 0 * (adjust K y b % modQ K) % modQ K) (run pre (start K x y)) := by
    simpa [Nat.mod_mod, Nat.mod_one] using hp
  have hr := run_rounds hk (adjust K x b) (adjust K y b % modQ K) (adjust_lt hx _)
    (Nat.mod_lt _ hl) (Nat.size K) 0 _ h0 (by rw [h8, Component.length_bitsBE])
  simp only [zero_add] at hr
  rw [mulMain, run_seqs_cons, run_seqs_cons, run_seqs_nil, run_loop_roundStep, h8,
    Component.length_bitsBE, post, run_seq]
  have hv : adjust K x b % 2 ^ Nat.size K * (adjust K y b % modQ K) % modQ K =
      mulValue K x y := by
    simp only [mulValue, Nat.ne_of_gt hk, ite_false, Nat.mul_mod_mod, b]
  rw [hv] at hr
  refine finish_run _ (by simp [run_prim, Prim.apply, hr.1.blank])
    (by simp [run_prim, Prim.apply, hr.1.acc]) (mulValue_lt K x y)

def mulInit (K x y : ℕ) : S := initial K x y

theorem mul_input_eq (K x y : ℕ) : mulIr.inputStore 9 [K] [[x],[y]] = initial K x y := by
  funext i
  simp [initial, Component.inputStore, Component.words, mulIr, pt, Size.eval, Component.env]

theorem mul_output_eq (K v : ℕ) :
    mulIr.outputStore 9 [K] [[v]] = fun i => [[], Component.bitsBE K v].getD i.val [] := by
  funext i
  simp [Component.outputStore, Component.words, mulIr, pt, Size.eval, Component.env]

theorem start_eq (K x y : ℕ) :
    run (.seq (.prim (.copy 8 0)) (.prim (.clear 0)) : P) (initial K x y) = start K x y := rfl

theorem mul_run (ps : List ℕ) (xs : List (List ℕ)) (h : mulIr.Admissible ps xs) :
    run mulProg (mulIr.inputStore 9 ps xs) = mulIr.outputStore 9 ps (mulIr.meaning ps xs []) := by
  obtain ⟨K, x, y, rfl, rfl, hx, hy⟩ := mul_inputs h
  change _ = mulIr.outputStore 9 [K] [[mulValue K x y]]
  rw [mul_input_eq, mul_output_eq]
  change run (.ifBlank 1 (.prim (.clear 8)) mulMain : P) (start K x y) = _
  rw [run_ifBlank]
  by_cases hk : K = 0
  · subst K
    rw [ite_eq_left (by rfl), run_prim, Prim.apply]
    funext i
    fin_cases i <;> rfl
  have hn : start K x y 1 ≠ [] := by
    intro he; have := congrArg List.length he; simp [start, initial, hk] at this
  rw [ite_eq_right hn, run_main (Nat.pos_of_ne_zero hk) hx hy]

end MulRun

section MulTime
open Short

theorem lf_bound {k : ℕ} (p : Prog k) (hc : p.CoinFree) (hl : p.LoopFree) {s : Tape.Store k} {L : ℕ}
    (hs : maxLen s ≤ L) :
    exactTime p s ≤ pcount p * (2 * (L + pcount p) + 5) ∧ maxLen (run p s) ≤ L + pcount p :=
  ⟨(exactTime_le_timeBound p hc L s hs).trans (timeBound_le_pcount p hl L),
   (maxLen_run_le p hc hs).trans (lenBound_le_pcount p hl L)⟩

theorem iter_len {k : ℕ} (i : Fin k) (body : Prog k) (hc : body.CoinFree) (hl : body.LoopFree)
    {s : Tape.Store k} {L : ℕ} (hs : maxLen s ≤ L) :
    ∀ j, maxLen ((roundStep i body)^[j] s) ≤ L + j * pcount body
  | 0 => by simpa using hs
  | j + 1 => by
    rw [Function.iterate_succ_apply', roundStep]
    have := (maxLen_run_le body hc ((maxLen_tailAt i _).trans
      (iter_len i body hc hl hs j))).trans (lenBound_le_pcount body hl _)
    rw [add_mul, one_mul]
    omega

theorem loop_le {k : ℕ} (i : Fin k) (body : Prog k) (hc : body.CoinFree) (hl : body.LoopFree)
    {s : Tape.Store k} {L : ℕ} (hs : maxLen s ≤ L) :
    exactTime (loop i body) s ≤ 2 + (s i).length * (2 * (L + (s i).length * pcount body) + 4 +
      pcount body * (2 * (L + (s i).length * pcount body + pcount body) + 5)) := by
  rw [exactTime_loop]
  split_ifs with h0
  · omega
  · have hterm : ∀ j ∈ Finset.range (s i).length,
        (2 * maxLen ((roundStep i body)^[j] s) + 3 +
          exactTime body (tailAt i ((roundStep i body)^[j] s))) + 1 ≤
        2 * (L + (s i).length * pcount body) + 4 +
          pcount body * (2 * (L + (s i).length * pcount body + pcount body) + 5) := by
      intro j hj
      have hjn : j < (s i).length := Finset.mem_range.mp hj
      have hm := iter_len i body hc hl hs j
      have hjc : j * pcount body ≤ (s i).length * pcount body :=
        Nat.mul_le_mul_right _ hjn.le
      have hm' : maxLen ((roundStep i body)^[j] s) ≤ L + (s i).length * pcount body := by omega
      have ht := (exactTime_le_timeBound body hc (L + (s i).length * pcount body) _
        ((maxLen_tailAt i _).trans hm')).trans (timeBound_le_pcount body hl _)
      omega
    have hsum := Finset.sum_le_sum hterm
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at hsum
    omega

theorem loop_len {k : ℕ} (i : Fin k) (body : Prog k) (hc : body.CoinFree) (hl : body.LoopFree)
    {s : Tape.Store k} {L : ℕ} (hs : maxLen s ≤ L) :
    maxLen (run (loop i body) s) ≤ L + (s i).length * pcount body := by
  rw [run_loop_roundStep]
  exact iter_len i body hc hl hs _

theorem step_pres3 : mulStep.Preserves 3 := by
  simp [mulStep, lowBit, accum, dbl, shift, seqs, condSub, Preserves, Prim.writes]

theorem mul_canon (K : ℕ) : canon mulIr 9 [K] = initial K 0 0 := by
  rw [canon, ← mul_input_eq]
  rfl

theorem mul_time_eq (K x y : ℕ) : exactTime mulProg (initial K x y) =
    exactTime (.prim (.copy 8 0) : P) (initial K x y) +
      (exactTime (.prim (.clear 0) : P) (run (.prim (.copy 8 0) : P) (initial K x y)) +
        (1 + if start K x y 1 = [] then exactTime (.prim (.clear 8) : P) (start K x y) else
          exactTime pre (start K x y) + (exactTime (.loop 8 mulStep) (run pre (start K x y)) +
            exactTime post (run (.loop 8 mulStep : P) (run pre (start K x y)))))) := rfl

theorem pcount_pre : pcount pre = 23 := rfl
theorem pcount_step : pcount mulStep = 24 := rfl
theorem pcount_post : pcount post = 9 := rfl

theorem size_le_clog (K : ℕ) : Nat.size K ≤ Nat.clog 2 K + 1 := by
  apply Nat.size_le.mpr
  have := Nat.le_pow_clog (by norm_num : 1 < 2) K
  have h1 := Nat.two_pow_pos (Nat.clog 2 K)
  rw [pow_succ]
  omega

theorem clog_le_size (K : ℕ) : Nat.clog 2 K ≤ Nat.size K :=
  Nat.clog_le_of_le_pow (Nat.lt_size_self K).le

/-- The order of the exact time: `K (⌈log₂ K⌉ + 1)`. -/
def mulCost : Size := .mul (.var "K") (.add (.clog2 (.var "K")) (.const 1))

theorem mul_time :
    ∃ C, 0 < C ∧ ∀ ps, ps.length = mulIr.params.length →
      exactTime mulProg (canon mulIr 9 ps) ≤ C * (mulCost.eval 0 (mulIr.env ps) + 1) ∧
      mulCost.eval 0 (mulIr.env ps) ≤ C * exactTime mulProg (canon mulIr 9 ps) := by
  refine ⟨10000, by norm_num, fun ps hp => ?_⟩
  obtain ⟨K, rfl⟩ := List.length_eq_one_iff.mp (show ps.length = 1 from hp)
  simp only [mul_canon, mulCost, Size.eval, mulIr_env]
  have hs0 : maxLen (initial K 0 0) ≤ K := (initial_width K).le
  have h1 := lf_bound (.prim (.copy 8 0) : P) rfl trivial hs0
  have h2 := lf_bound (.prim (.clear 0) : P) rfl trivial h1.2
  simp only [pcount] at h1 h2
  rw [mul_time_eq]
  by_cases hk : K = 0
  · subst K
    have hb : start 0 0 0 1 = [] := rfl
    have h3 := lf_bound (.prim (.clear 8) : P) rfl trivial h2.2
    simp only [pcount] at h3
    simp only [hb, ↓reduceIte]
    constructor
    · have : exactTime (.prim (.clear 8) : P) (start 0 0 0) ≤ 1 * (2 * (0 + 1 + 1 + 1) + 5) := h3.1
      omega
    · simp
  have hkp : 0 < K := Nat.pos_of_ne_zero hk
  have hb : start K 0 0 1 ≠ [] := by
    intro he; have := congrArg List.length he; simp [start, initial, hk] at this
  simp only [hb, ↓reduceIte]
  have h2' : maxLen (start K 0 0) ≤ K + 1 + 1 := h2.2
  have h3 := lf_bound pre pre_cf pre_free h2'
  have h4 := loop_le 8 mulStep step_cf step_free h3.2
  have h4' := loop_len 8 mulStep step_cf step_free h3.2
  have h5 := lf_bound post post_cf post_free h4'
  obtain ⟨hp, h8⟩ := run_pre hkp (show 0 < 2 ^ K by positivity) (show 0 < 2 ^ K by positivity)
  rw [h8, Component.length_bitsBE] at h4 h4' h5
  rw [pcount_pre] at h3 h4 h4' h5
  rw [pcount_step] at h4 h4' h5
  rw [pcount_post] at h5
  have hlow := le_exactTime_loop 8 3 mulStep step_cf (by decide) step_pres3 (run pre (start K 0 0))
  rw [h8, Component.length_bitsBE, hp.modulus, length_wide] at hlow
  set n := Nat.size K
  set c := Nat.clog 2 K
  have hn1 : n ≤ c + 1 := size_le_clog K
  have hc1 : c ≤ n := clog_le_size K
  have hnK : n ≤ K := ArithAddTM.size_le_self K
  have hnpos : 1 ≤ n := Nat.size_pos.mpr hkp
  generalize exactTime (.prim (.copy 8 0) : P) (initial K 0 0) = E1 at h1 ⊢
  generalize exactTime (.prim (.clear 0) : P) (run (.prim (.copy 8 0) : P) (initial K 0 0)) = E2
    at h2 ⊢
  generalize exactTime pre (start K 0 0) = E3 at h3 ⊢
  generalize exactTime (.loop 8 mulStep) (run pre (start K 0 0)) = E4 at h4 hlow ⊢
  generalize exactTime post (run (.loop 8 mulStep : P) (run pre (start K 0 0))) = E5 at h5 ⊢
  have hX1 : n * K ≤ K * (c + 1) := by rw [mul_comm K]; exact Nat.mul_le_mul_right K hn1
  have hX2 : n * n ≤ K * (c + 1) := (Nat.mul_le_mul_left n hnK).trans hX1
  have hX3 : K ≤ K * (c + 1) := Nat.le_mul_of_pos_right K (Nat.succ_pos _)
  have hX4 : K * (c + 1) ≤ n * (2 * (K + 1) + 4) := by
    have e1 : K * (c + 1) ≤ K * (2 * n) := Nat.mul_le_mul_left K (by omega)
    have e2 : K * (2 * n) ≤ n * (2 * (K + 1) + 4) := by nlinarith
    exact e1.trans e2
  have h4' : E4 ≤ 2 + 50 * (n * K) + 1200 * (n * n) + 2526 * n :=
    h4.trans (le_of_eq (by ring))
  have h1' := h1.1
  have h2' := h2.1
  have h3' := h3.1
  have h5' := h5.1
  constructor
  · omega
  · have := hX4.trans hlow
    omega

end MulTime

noncomputable def mulImpl : Impl mulIr where
  label := "tm"
  cost := mulCost
  steps ps := exactTime mulProg (canon mulIr 9 ps)
  size := 6 * mulProg.size * 3 ^ 9 * ComponentMachine.entryBits 9 mulProg.size
  shaped := mul_shaped
  machine := ⟨_, implements_prog_direct _ _ mul_wf mul_cf (P := ∅) (by simp)
    (ObP.of_obl mul_ob mul_cf (by simp)) (fun _ => rfl) mul_run,
    show (3 : ℕ) ≤ 9 by decide, by rw [descLen_toComponent, card_state]⟩
  tight := mul_time

section MulField
open SigabaNeo.Lattices

/-- On signed operands with `zabs x ≤ K` the Component multiplies in `ZMod (2^K - 1)`. -/
theorem mul_eq {K : ℕ} [NeZero (modQ K)] (hk : 0 < K) (x y : ZMod (modQ K))
    (hx : zabs x ≤ K) : mulValue K x.val y.val = (x * y).val := by
  have hmag := Short.magnitude hk x
  have hlt : zabs x < 2 ^ Nat.size K :=
    lt_of_le_of_lt hx (Nat.lt_size_self K)
  simp only [mulValue, Nat.ne_of_gt hk, ite_false]
  rw [hmag, Nat.mod_eq_of_lt hlt, ← hmag, ← ZMod.val_natCast (modQ K) _, Nat.cast_mul,
    Short.cast_adjust x, Short.cast_adjust y]
  split <;> simp

end MulField

end AdvancedCryptography.ExpLUT.Arch.LogHalf

namespace AdvancedCryptography.ExpLUT.Arch
open SigabaNeo.Circuit

def LogMul := LogHalf.mulIr
def WordHalf := LogHalf.halfIr

noncomputable def LogMul.tm : Impl LogMul := LogHalf.mulImpl
noncomputable def WordHalf.tm : Impl WordHalf := LogHalf.halfImpl

end AdvancedCryptography.ExpLUT.Arch

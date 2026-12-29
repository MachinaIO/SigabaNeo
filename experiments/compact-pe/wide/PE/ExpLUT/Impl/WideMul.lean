import PE.ExpLUT.Impl.LogHalf
import PE.ExpLUT.Impl.Words.F1
import PE.ExpLUT.Impl.Words.Cond
import PE.ExpLUT.Impl.Ring.Gate

/-!
# Multiplying by an unsigned radix digit

The two inputs are K-bit words. Only the low h bits of the first word
participate. The machine expands the public parameter h to unary on tape 0
and consumes it in exactly h rounds of double-and-add with in-place modular reductions.
There is no sign adjustment, even for a digit with its top bit set.
Including conversion of h from binary, the exact time is Θ((K+h+1)(h+1)).
-/

namespace AdvancedCryptography.ExpLUT.Arch.WideMulTM

open Cslib Turing SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog
open SigabaNeo.ComponentMachines SigabaNeo.ComponentMachines.ExpLUTArith SigabaNeo.ComponentMachines.ExpLUTWords

/-- The only K = 0 input is (0,0), for which the product is also zero. -/
def value (K h x y : ℕ) : ℕ := x % 2 ^ h * y % modQ K

def component : Component where
  name := "WideMul"
  params := ["K", "h"]
  inputs := [pt "x" 1 "K", pt "y" 1 "K"]
  outputs := [pt "z" 1 "K"]
  meaning ps xs _ :=
    [[value (par ps 0) (par ps 1) ((port xs 0).getD 0 0) ((port xs 1).getD 0 0)]]

theorem inputs {ps : List ℕ} {xs : List (List ℕ)} (ha : component.Admissible ps xs) :
    ∃ K h x y, ps = [K,h] ∧ xs = [[x],[y]] ∧ x < 2 ^ K ∧ y < 2 ^ K := by
  obtain ⟨hps, ⟨hxs, hs⟩, -⟩ := ha
  change ps.length = 2 at hps
  change xs.length = 2 at hxs
  match ps, xs, hps, hxs with
  | [K,h], [X,Y], _, _ =>
    simp [component, pt, Component.env, Size.eval] at hs
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hs.1.1
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hs.2.1
    exact ⟨K, h, x, y, rfl, rfl, hs.1.2 x (by simp), hs.2.2 y (by simp)⟩

theorem value_lt {K x : ℕ} (h y : ℕ) (hx : x < 2 ^ K) : value K h x y < 2 ^ K := by
  rcases Nat.eq_zero_or_pos K with rfl | hk
  · simp at hx
    simp [value, hx]
  · have ⟨hl, hu⟩ := Short.modulus hk
    exact (Nat.mod_lt _ hl).trans hu

theorem shaped : component.OutputsShaped := by
  intro ps xs ha cs _
  obtain ⟨K, h, x, y, rfl, rfl, hx, -⟩ := inputs ha
  simp [Component.Shaped, component, pt, Component.env, Size.eval, par, port, value_lt h y hx]

theorem mul_eq {K h : ℕ} (x y : ZMod (modQ K)) (hx : x.val < 2 ^ h) :
    value K h x.val y.val = (x * y).val := by
  rw [value, Nat.mod_eq_of_lt hx, ZMod.val_mul]

/-- Applicability to the digit at any offset, including an empty digit. -/
theorem digit_eq {K : ℕ} (h i : ℕ) (x y : ZMod (modQ K)) :
    value K h (x.val / 2 ^ (h * i) % 2 ^ h) y.val =
      (((x.val / 2 ^ (h * i) % 2 ^ h : ℕ) : ZMod (modQ K)) * y).val := by
  rw [value, Nat.mod_mod, ZMod.val_mul, ZMod.val_natCast, Nat.mod_mul_mod]

/-! ### The seven tapes -/

abbrev P := Prog 7
abbrev S := Tape.Store 7

/-- Tape 0 holds the round counter. Tapes 1 and 4 are reused for the
modulus and accumulator after decoding h. Tape 5 is scratch. -/
structure Holds (K x y r : ℕ) (s : S) : Prop where
  modulus : s 1 = wide K (modQ K)
  lhs : s 2 = wide K x
  rhs : s 3 = wide K y
  acc : s 4 = wide K r
  one : s 6 = wide K 1

def count : P := .seq (.prim (.clear 0)) (unaryB 1 4 5 0 6)

/-- Subtract the modulus in place. A set guard bit indicates a borrow,
in which case adding the modulus back restores the original word. -/
def reduce (i : Fin 7) : P :=
  .seq (sub i 1) (.ifBit i (add i 1) (.prim (.carry keepOp i 1)))

def accum : P := .seq (.ifBit 5 (add 4 3) (.prim (.carry keepOp 4 3))) (reduce 4)
def double : P := .seq (add 3 3) (reduce 3)

/-- Tape 5 starts each round as a copy of tape 2. Broadcast its low bit,
then reuse its width to truncate the right shift of tape 2. -/
def lowBit : P := .prim (.carry LogHalf.lowOp 5 6)
def shift : P := seqs (.prim (.cons 2 false)) [.prim (.carry takeOp' 5 2), .prim (.copy 2 5)]
def mulStep : P := seqs lowBit [accum, double, shift]

theorem step_pres0 : mulStep.Preserves 0 := preserves_of_preservesB rfl
theorem step_pres1 : mulStep.Preserves 1 := preserves_of_preservesB rfl
theorem step_cf : mulStep.CoinFree := rfl
theorem step_free : mulStep.LoopFree := by
  simp [mulStep, lowBit, accum, double, shift, reduce, seqs, LoopFree]

theorem pcount_step : pcount mulStep = 16 := rfl

theorem run_reduce {i : Fin 7} (hi : i ≠ 1) {K v : ℕ} (s : S)
    (sq : s 1 = wide K (modQ K)) (sv : s i = wide K v) (hv : v < 2 * modQ K) :
    run (reduce i) s = Function.update s i (wide K (v % modQ K)) := by
  have hq : modQ K < 2 ^ K := by
    unfold modQ
    have : 1 ≤ 2 ^ K := Nat.one_le_two_pow
    omega
  have hpow := two_pow_succ_eq K
  have vv : bitsVal (s i) = v := by rw [sv, bitsVal_wide (by omega)]
  have vq : bitsVal (s 1) = modQ K := by rw [sq, bitsVal_wide (by omega)]
  let w := (carryOp subBit (s i) (s 1)).2
  have hlen : (s i).length = (s 1).length := by simp [sv, sq]
  have hw : w.length = K + 1 := by simp [w, sv]
  have ht : run (sub i 1) s = Function.update s i w := rfl
  rw [reduce, run_seq, ht, run_ifBit, Function.update_self]
  by_cases h : modQ K ≤ v
  · have hdif := bitsVal_carryOp_sub_of_le hlen (by rw [vv, vq]; exact h)
    rw [vv, vq] at hdif
    have hb : hd w ≠ true := by rw [ne_eq, hd_eq_true_iff hw]; unfold w; omega
    rw [ite_eq_right hb, run_prim]
    have hvw : w = wide K (v % modQ K) := by
      apply wide_eq hw
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
      exact hdif
    simp [Prim.apply, carryOp_keepOp, hvw]
  · have hdif := bitsVal_carryOp_sub_of_lt hlen (by rw [vv, vq]; omega)
    rw [vv, vq, show (s i).length = K + 1 by simp [sv]] at hdif
    have hb : hd w = true := by rw [hd_eq_true_iff hw]; unfold w; omega
    have hs : bitsVal w + bitsVal (s 1) = v + 2 ^ (K + 1) := by
      rw [vq]; unfold w; omega
    have ha : (carryOp addBit w (s 1)).2 = wide K (v % modQ K) := by
      refine wide_eq (by simp [hw]) ?_
      rw [bitsVal_add _ _ (by simp [hw, sq]), hs, hw, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega : v < 2 ^ (K + 1)), Nat.mod_eq_of_lt (by omega)]
    rw [ite_eq_left hb]
    simp [run_prim, Prim.apply, Function.update_of_ne hi.symm, ha]

/-- Form the constants from the length of x. Both operands stay in
their input registers until the result is ready. -/
def pad : P := seqs (.prim (.copy 4 2))
  [setZero 4, .prim (.copy 6 4), .prim (.snoc 6 true), .prim (.copy 1 4),
   .prim (.carry notOp 1 1), .prim (.cons 1 false), .prim (.cons 4 false),
   .prim (.cons 2 false), .prim (.cons 3 false)]

def prepare : P := seqs pad [reduce 3, .prim (.copy 5 2)]

/-- Drop the guard bit of the accumulator and return it on output tape 2. -/
def emit : P := seqs (.prim (.tail 4))
  [.prim (.copy 2 4), .prim (.clear 1), .prim (.clear 3), .prim (.clear 4),
   .prim (.clear 5), .prim (.clear 6)]

def body : P := .seq prepare (.seq (.loop 0 mulStep) emit)
def prog : P := .seq count body

theorem wf : prog.WF := wf_of_wfB rfl
theorem cf : prog.CoinFree := rfl

def pub : Finset (Fin 7) := {1, 4}

theorem count_ob : ObP pub count := by
  refine .seq ?_ (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide))
  obp_tac

theorem body_ob : body.Obl := by
  simp only [body, prepare, pad, setZero, mulStep, lowBit, accum,
    double, shift, reduce, emit, seqs]
  oblTac

def init (K h x y : ℕ) : S :=
  fun i => [Component.bitsBE (Nat.size K) K, Component.bitsBE (Nat.size h) h,
    Component.bitsBE K x, Component.bitsBE K y].getD i.val []

def start (K h x y : ℕ) : S :=
  Function.update (init K h x y) 0 (List.replicate h true)

theorem input_eq (K h x y : ℕ) : component.inputStore 7 [K,h] [[x],[y]] = init K h x y := by
  funext i
  simp [init, Component.inputStore, Component.words, component, pt, Size.eval, Component.env]

theorem output_eq (K h z : ℕ) :
    component.outputStore 7 [K,h] [[z]] = fun i => [[], [], Component.bitsBE K z].getD i.val [] := by
  funext i
  simp [Component.outputStore, Component.words, component, pt, Size.eval, Component.env]

theorem run_count (K h x y : ℕ) : run count (init K h x y) = start K h x y := by
  rw [count, run_seq, run_prim, Prim.apply,
    run_unaryB (src := 1) (rem := 4) (cnt := 5) (dst := 0) (tmp := 6)
      (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl]
  rw [show bitsVal (Function.update (init K h x y) 0 [] 1) = h from
    bitsVal_bitsBE_of_lt (Nat.lt_size_self h), Function.update_idem]
  rfl

theorem prep_counter (s : S) : run prepare s 0 = s 0 :=
  run_eq_of_preserves prepare rfl (preserves_of_preservesB rfl) s

theorem prep_modulus_length (s : S) : (run prepare s 1).length = (s 2).length + 1 := by
  simp [prepare, seqs, pad, setZero, reduce, run_prim, Prim.apply,
    carryOp_zeroOp_snd, carryOp_notOp]
  rw [run_ifBit]
  split <;> simp [run_prim, Prim.apply]

theorem run_pad {K x y : ℕ} (h : ℕ) (hx : x < 2 ^ K) (hy : y < 2 ^ K) :
    Holds K x y 0 (run pad (start K h x y)) := by
  have hq : false :: List.replicate K true = wide K (modQ K) := by
    have he : false :: (List.replicate K false).map (!·) = wide K (modQ K) := by
      apply wide_eq (by simp)
      rw [bitsVal_cons_false, Pointwise.bitsVal_map_not, List.length_replicate,
        bitsVal_replicate_false, Nat.sub_zero]
    simpa using he
  have hz : false :: List.replicate K false = wide K 0 := by
    rw [wide_zero, List.replicate_succ]
  have sx : start K h x y 2 = Component.bitsBE K x := rfl
  have sy : start K h x y 3 = Component.bitsBE K y := rfl
  constructor <;> simp only [pad, run_seqs_cons, run_seqs_nil, run_prim, Prim.apply, setZero,
    Function.update_apply, carryOp_zeroOp_snd, carryOp_notOp] <;>
    simp [sx, sy, hq, LogHalf.one_word, hz, Short.widen hx, Short.widen hy]

theorem run_prepare {K x y : ℕ} (h : ℕ) (hk : 0 < K) (hx : x < 2 ^ K) (hy : y < 2 ^ K) :
    Holds K x (y % modQ K) 0 (run prepare (start K h x y)) := by
  have hp := run_pad h hx hy
  have hy' : y < 2 * modQ K := by
    have := (Short.modulus hk).1
    unfold modQ at *
    omega
  simp only [prepare, run_seqs_cons, run_seqs_nil]
  rw [run_reduce (by decide) _ hp.modulus hp.rhs hy']
  constructor <;> simp [run_prim, Prim.apply, hp.lhs, hp.acc, hp.modulus, hp.one]

theorem run_emit {K z : ℕ} (s : S) (h0 : s 0 = []) (ha : s 4 = wide K z)
    (hz : z < 2 ^ K) :
    run emit s = fun i => [[], [], Component.bitsBE K z].getD i.val [] := by
  rw [← Short.widen hz] at ha
  funext i
  fin_cases i <;> simp [emit, seqs, run_prim, Prim.apply, h0, ha]

section Rounds
variable {K x y r : ℕ}

theorem run_accum (hk : 0 < K) (hy : y < modQ K) (hr : r < modQ K) {s : S}
    (h : Holds K x y r s) (b : Bool) (hb : hd (s 5) = b) :
    Holds K x y ((r + b.toNat * y) % modQ K) (run accum s) := by
  have hq := (Short.modulus hk).2
  have ht : Holds K x y (r + b.toNat * y)
      (run (.ifBit 5 (add 4 3) (.prim (.carry keepOp 4 3)) : P) s) := by
    rw [run_ifBit, hb]
    cases b
    · constructor <;> simp [run_prim, Prim.apply, carryOp_keepOp, h.lhs, h.rhs,
        h.modulus, h.acc, h.one]
    · constructor <;> simp [run_prim, Prim.apply, h.lhs, h.rhs,
        h.modulus, h.acc, h.one, Short.add_words (hr.trans hq) (hy.trans hq)]
  rw [accum, run_seq, run_reduce (by decide) _ ht.modulus ht.acc (by cases b <;> simp <;> omega)]
  constructor <;> simp [ht.lhs, ht.rhs, ht.modulus, ht.one]

theorem run_double (hk : 0 < K) (hy : y < modQ K) {s : S} (h : Holds K x y r s) :
    Holds K x (2 * y % modQ K) r (run double s) := by
  have hy' := hy.trans (Short.modulus hk).2
  have ht : Holds K x (y + y) r (run (add 3 3 : P) s) := by
    constructor <;> simp [run_prim, Prim.apply, h.lhs, h.rhs,
      h.modulus, h.acc, h.one, Short.add_words hy' hy']
  rw [double, run_seq, run_reduce (by decide) _ ht.modulus ht.rhs (by omega), two_mul]
  constructor <;> simp [ht.lhs, ht.acc, ht.modulus, ht.one]

theorem run_shift (hx : x < 2 ^ K) {s : S} (h : Holds K x y r s)
    (h5 : (s 5).length = K + 1) :
    Holds K (x / 2) y r (run shift s) ∧ run shift s 5 = run shift s 2 := by
  have h1 : s 2 = Component.bitsBE K (x / 2) ++ [x.testBit 0] := by
    rw [h.lhs, wide, LogHalf.bitsBE_succ]
  have ht : (carryOp takeOp' (s 5) (false :: s 2)).2 = wide K (x / 2) := by
    rw [LogHalf.carryOp_takeOp'_take _ _ (by simp [h5, h1]), h5, h1,
      ← Short.widen (show x / 2 < 2 ^ K by omega)]
    simp
  constructor
  · constructor <;> simp [shift, seqs, run_prim, Prim.apply, ht, h.rhs,
      h.modulus, h.acc, h.one]
  · rfl

theorem run_step (hk : 0 < K) (hx : x < 2 ^ K) (hy : y < modQ K) (hr : r < modQ K)
    {s : S} (h : Holds K x y r s) (h5 : s 5 = s 2) :
    Holds K (x / 2) (2 * y % modQ K) ((r + x % 2 * y) % modQ K) (run mulStep s) ∧
      run mulStep s 5 = run mulStep s 2 := by
  have hl : run lowBit s = Function.update s 5 (List.replicate (K + 1) (x.testBit 0)) := by
    have h2 : s 5 = Component.bitsBE K (x / 2) ++ [x.testBit 0] := by
      rw [h5, h.lhs, wide, LogHalf.bitsBE_succ]
    have h6 : s 6 = List.replicate (Component.bitsBE K (x / 2)).length false ++ [true] := by
      rw [h.one, Component.length_bitsBE, LogHalf.one_word]
    have he := LogHalf.carryOp_lowOp (x.testBit 0) (Component.bitsBE K (x / 2))
    rw [← h2, ← h6, Component.length_bitsBE] at he
    simp only [lowBit, run_prim, Prim.apply, he]
  have hl' : Holds K x y r (run lowBit s) := by
    rw [hl]
    constructor <;> simp [h.lhs, h.rhs, h.modulus, h.acc, h.one]
  have ha := run_accum hk hy hr hl' (x.testBit 0) (by rw [hl]; simp [hd, List.replicate_succ])
  rw [LogHalf.toNat_testBit_zero] at ha
  refine run_shift hx (run_double hk hy ha) ?_
  rw [run_eq_of_preserves double rfl (i := 5) (preserves_of_preservesB rfl),
      run_eq_of_preserves accum rfl (i := 5) (preserves_of_preservesB rfl), hl,
      Function.update_self, List.length_replicate]

/-- After j rounds the low j bits have been accumulated and the next
summand is the product of y with the next power of two. -/
theorem run_rounds (hk : 0 < K) (a y : ℕ) (ha : a < 2 ^ K) (n j : ℕ) (s : S)
    (hs : Holds K (a / 2 ^ j) (2 ^ j * y % modQ K) (a % 2 ^ j * y % modQ K) s) (h5 : s 5 = s 2) :
    Holds K (a / 2 ^ (j + n)) (2 ^ (j + n) * y % modQ K) (a % 2 ^ (j + n) * y % modQ K)
      ((roundStep 0 mulStep)^[n] s) := by
  induction n generalizing j s with
  | zero => exact hs
  | succ n ih =>
    have hl := (Short.modulus hk).1
    have hx : a / 2 ^ j < 2 ^ K := lt_of_le_of_lt (Nat.div_le_self _ _) ha
    have ht : Holds K (a / 2 ^ j) (2 ^ j * y % modQ K) (a % 2 ^ j * y % modQ K)
        (tailAt 0 s) := by
      constructor <;> simp [tailAt, hs.lhs, hs.rhs, hs.modulus, hs.acc, hs.one]
    obtain ⟨hr, hr5⟩ := run_step hk hx (Nat.mod_lt _ hl) (Nat.mod_lt _ hl) ht
      (by simp [tailAt, h5])
    rw [Nat.div_div_eq_div_mul, ← pow_succ, LogHalf.dbl_step, LogHalf.acc_step] at hr
    rw [Function.iterate_succ_apply, show j + (n + 1) = j + 1 + n by omega]
    exact ih (j + 1) _ hr hr5

end Rounds

/-- With K = 0 the guard bits are the whole registers. The same loop
still consumes h bits and leaves all data registers zero. -/
def zeros (w : List Bool) : S :=
  fun i => [w, [false], [false], [false], [false], [false], [true]].getD i.val []

theorem prep_zero (h : ℕ) :
    run prepare (start 0 h 0 0) = zeros (List.replicate h true) := by
  funext i
  fin_cases i <;> rfl

theorem step_zero (w : List Bool) : roundStep 0 mulStep (zeros w) = zeros w.tail := by
  funext i
  fin_cases i <;> rfl

theorem loop_zero (w : List Bool) :
    (roundStep 0 mulStep)^[w.length] (zeros w) = zeros [] := by
  induction w with
  | nil => rfl
  | cons b w ih =>
    rw [List.length_cons, Function.iterate_succ_apply, step_zero]
    exact ih

theorem counter_length {k : ℕ} (i : Fin k) (p : Prog k) (hc : p.CoinFree)
    (hp : p.Preserves i) (s : Tape.Store k) (j : ℕ) :
    (((roundStep i p)^[j] s) i).length = (s i).length - j := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [Function.iterate_succ_apply', roundStep, run_eq_of_preserves p hc hp]
    simp [tailAt, ih, Nat.sub_sub]

theorem run_body {K x y : ℕ} (h : ℕ) (hx : x < 2 ^ K) (hy : y < 2 ^ K) :
    run body (start K h x y) = fun i => [[], [], Component.bitsBE K (value K h x y)].getD i.val [] := by
  rw [body, run_seq, run_seq, run_loop_roundStep]
  rcases Nat.eq_zero_or_pos K with rfl | hk
  · simp at hx hy
    subst x y
    rw [prep_zero]
    change run emit ((roundStep 0 mulStep)^[(List.replicate h true).length] _) = _
    rw [loop_zero]
    rw [show value 0 h 0 0 = 0 by simp [value]]
    exact run_emit _ rfl rfl (by decide)
  have hp := run_prepare h hk hx hy
  have hlen : (run prepare (start K h x y) 0).length = h := by
    rw [prep_counter]; exact List.length_replicate
  have h0 : Holds K (x / 2 ^ 0) (2 ^ 0 * y % modQ K)
      (x % 2 ^ 0 * y % modQ K) (run prepare (start K h x y)) := by
    simpa [Nat.mod_one] using hp
  have hr := run_rounds hk x y hx h 0 _ h0 rfl
  simp only [zero_add] at hr
  rw [hlen]
  refine run_emit _ ?_ hr.acc (value_lt h y hx)
  apply List.length_eq_zero_iff.mp
  rw [counter_length 0 mulStep step_cf step_pres0, hlen, Nat.sub_self]

theorem run_prog (ps : List ℕ) (xs : List (List ℕ)) (ha : component.Admissible ps xs) :
    run prog (component.inputStore 7 ps xs) = component.outputStore 7 ps (component.meaning ps xs []) := by
  obtain ⟨K,h,x,y,rfl,rfl,hx,hy⟩ := inputs ha
  change _ = component.outputStore 7 [K,h] [[value K h x y]]
  rw [input_eq, output_eq, prog, run_seq, run_count, run_body h hx hy]

theorem implements : (toComponent (progM prog)).Implements component
    (fun ps => exactTime prog (canon component 7 ps)) := by
  refine implements_toComponent (progM prog) component _ fun ps xs ha => ?_
  refine ⟨PMF.pure (run prog (component.inputStore 7 ps xs)), ?_, ?_⟩
  · have hp : ∀ i ∈ pub, ParamOrBlank component i.val := by
      intro i hi
      simp only [pub, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [ParamOrBlank, component]
    have ht := ExpLUTRing.ObP.agree_seq count_ob
      (ObP.of_obl body_ob rfl (P := ∅) (by simp)) (Finset.empty_subset _) (agree_canon component hp ha)
    change exactTime prog (component.inputStore 7 ps xs) = exactTime prog (canon component 7 ps) ∧ _ at ht
    rw [← ht.1]
    exact exact_progM prog wf cf _
  · rw [ComponentMachines.law_of_randAt_eq_zero component (show component.randAt ps = 0 from rfl) xs,
      PMF.pure_map, PMF.pure_map, run_prog ps xs ha]
    rfl

/-! ### Tight time, including parameter decoding -/

def cost : Size := .mul (.add (.add "K" "h") (.const 1)) (.add "h" (.const 1))

theorem init_bound (K h x y : ℕ) : maxLen (init K h x y) ≤ K + h := by
  apply (maxLen_le_iff _ _).mpr
  intro i
  apply ArithAddTM.length_getD_le
  have hk := ArithAddTM.size_le_self K
  have hh := ArithAddTM.size_le_self h
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  rintro w (rfl | rfl | rfl | rfl) <;> rw [Component.length_bitsBE] <;> omega

theorem start_bound (K h x y : ℕ) : maxLen (start K h x y) ≤ K + h :=
  maxLen_update_le _ _ _ (init_bound K h x y) (by simp)

theorem count_time (K h x y : ℕ) :
    K + 1 ≤ exactTime count (init K h x y) ∧
    exactTime count (init K h x y) ≤ 50 * ((K + h + 1) * (h + 1)) := by
  let s := Function.update (init K h x y) 0 []
  have hs : maxLen s ≤ K + h := maxLen_update_le _ _ _ (init_bound K h x y) (by simp)
  have hv : bitsVal (s 1) = h := bitsVal_bitsBE_of_lt (Nat.lt_size_self h)
  have ht := exactTime_unaryB_le (src := 1) (rem := 4) (cnt' := 5) (dst := 0) (tmp := 6)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    s rfl rfl rfl rfl hs (by rw [hv]; omega)
  rw [hv, show (s 1).length = Nat.size h from Component.length_bitsBE _ _] at ht
  have hk := length_le_maxLen (init K h x y) 2
  change (Component.bitsBE K x).length ≤ _ at hk
  rw [Component.length_bitsBE] at hk
  rw [count, exactTime_seq, exactTime_prim]
  change _ ≤ 2 * (maxLen (init K h x y) + 0) + 3 + exactTime (unaryB 1 4 5 0 6) s ∧
    2 * (maxLen (init K h x y) + 0) + 3 + exactTime (unaryB 1 4 5 0 6) s ≤ _
  constructor
  · omega
  · have hu := Nat.mul_le_mul_right (K + h + 1)
      (show 20 * (Nat.size h + h + 1) ≤ 40 * (h + 1) by
        have := ArithAddTM.size_le_self h
        omega)
    have hm := init_bound K h x y
    nlinarith

/-- Even if the operands are empty, each loop sweep scans at least the
remaining counter. Summing the lengths gives a quadratic lower bound. -/
theorem counter_lower {k : ℕ} (i : Fin k) (p : Prog k) (hc : p.CoinFree)
    (hp : p.Preserves i) (s : Tape.Store k) :
    (s i).length * (s i).length ≤ exactTime (.loop i p) s := by
  let n := (s i).length
  have hl := counter_length i p hc hp s
  rw [exactTime_loop]
  split_ifs with hb
  · simp [hb]
  let t := fun j => (roundStep i p)^[j] s
  have he : ∀ j ∈ Finset.range n, 2 * n ≤
      (2 * maxLen (t j) + 3 + exactTime p (tailAt i (t j)) + 1) + j * 2 := by
    intro j _
    have hm := length_le_maxLen (t j) i
    have hj : (t j i).length = n - j := hl j
    omega
  have hu := Finset.sum_le_sum he
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.sum_mul, Finset.sum_range_id_mul_two] at hu
  have hn : n * (n - 1) ≤ n * n := Nat.mul_le_mul_left _ (by omega)
  rw [show n * (2 * n) = 2 * (n * n) by ring] at hu
  unfold t n at hu hn
  omega

theorem prepare_free : prepare.LoopFree := by
  simp [prepare, seqs, pad, setZero, reduce, LoopFree]

theorem emit_free : emit.LoopFree := by simp [emit, seqs, LoopFree]

theorem prep_count : pcount prepare = 15 := rfl
theorem emit_count : pcount emit = 7 := rfl

theorem body_time (K h x y : ℕ) :
    h * (2 * (K + 1) + 4) + h * h ≤ 2 * exactTime body (start K h x y) ∧
    exactTime body (start K h x y) ≤ 900 * ((K + h + 1) * (h + 1)) := by
  let s := start K h x y
  let t := run prepare s
  have hlen : (t 0).length = h := by
    rw [show t 0 = s 0 from prep_counter s]
    exact List.length_replicate
  have hq : (t 1).length = K + 1 := by
    exact (prep_modulus_length s).trans (congrArg (· + 1) (Component.length_bitsBE K x))
  rw [body, exactTime_seq, exactTime_seq]
  constructor
  · have hm := le_exactTime_loop 0 1 mulStep step_cf (by decide) step_pres1 t
    have hc := counter_lower 0 mulStep step_cf step_pres0 t
    rw [hlen, hq] at hm
    rw [hlen] at hc
    refine (Nat.add_le_add hm hc).trans ?_
    rw [two_mul]
    apply Nat.add_le_add <;> exact le_trans (Nat.le_add_right _ _) (Nat.le_add_left _ _)
  · have hp := LogHalf.lf_bound prepare rfl prepare_free (start_bound K h x y)
    rw [prep_count] at hp
    have hm : maxLen t ≤ K + h + 15 := hp.2
    have hl := LogHalf.loop_le 0 mulStep step_cf step_free hm
    have he := (LogHalf.lf_bound emit rfl emit_free
      (LogHalf.loop_len 0 mulStep step_cf step_free hm)).1
    rw [hlen, pcount_step] at hl he
    rw [emit_count] at he
    refine (Nat.add_le_add hp.1 (Nat.add_le_add hl he)).trans ?_
    nlinarith

theorem bounds (K h x y : ℕ) :
    (K + h + 1) * (h + 1) ≤ 2 * exactTime prog (init K h x y) ∧
    exactTime prog (init K h x y) ≤ 950 * ((K + h + 1) * (h + 1)) := by
  obtain ⟨cl, cu⟩ := count_time K h x y
  obtain ⟨bl, bu⟩ := body_time K h x y
  rw [prog, exactTime_seq, run_count]
  constructor
  · nlinarith
  · exact (Nat.add_le_add cu bu).trans (le_of_eq (by ring))

theorem tight : ∃ C, 0 < C ∧ ∀ ps, ps.length = component.params.length →
    exactTime prog (canon component 7 ps) ≤ C * (cost.eval 0 (component.env ps) + 1) ∧
    cost.eval 0 (component.env ps) ≤ C * exactTime prog (canon component 7 ps) := by
  refine ⟨950, by decide, fun ps hp => ?_⟩
  change ps.length = 2 at hp
  match ps, hp with
  | [K,h], _ =>
    have hc : canon component 7 [K,h] = init K h 0 0 := by rw [canon, ← input_eq]; rfl
    have he : cost.eval 0 (component.env [K,h]) = (K + h + 1) * (h + 1) := rfl
    rw [hc, he]
    obtain ⟨hl, hu⟩ := bounds K h 0 0
    exact ⟨hu.trans (Nat.mul_le_mul_left _ (Nat.le_succ _)),
      hl.trans (Nat.mul_le_mul_right _ (by decide))⟩

noncomputable def impl : Impl component where
  label := "tm"
  cost := cost
  steps ps := exactTime prog (canon component 7 ps)
  size := 6 * prog.size * 3 ^ 7 * ComponentMachine.entryBits 7 prog.size
  shaped := shaped
  machine := ⟨_, implements, show (4 : ℕ) ≤ 7 by decide, by rw [descLen_toComponent, card_state]⟩
  tight := tight

end AdvancedCryptography.ExpLUT.Arch.WideMulTM

namespace AdvancedCryptography.ExpLUT.Arch
open SigabaNeo SigabaNeo.Circuit

def WideMul := WideMulTM.component
noncomputable def WideMul.tm : Impl WideMul := WideMulTM.impl

theorem WideMul.meaning_mul {K h : ℕ} (x y : ZMod (modQ K)) (hx : x.val < 2 ^ h) :
    WideMul.meaning [K,h] [[x.val],[y.val]] [] = [[(x * y).val]] := by
  change [[WideMulTM.value K h x.val y.val]] = _
  rw [WideMulTM.mul_eq x y hx]

/-- A canonical coefficient yields an admissible digit at every index.
This includes h = 0, h > K, and offsets beyond the input word. -/
theorem WideMul.radix_digit {K : ℕ} [NeZero (modQ K)] (h i : ℕ) (x y : ZMod (modQ K)) :
    let d := x.val / 2 ^ (h * i) % 2 ^ h
    WideMul.Admissible [K,h] [[d],[y.val]] ∧
    WideMul.meaning [K,h] [[d],[y.val]] [] = [[((d : ZMod (modQ K)) * y).val]] := by
  intro d
  have hq : modQ K ≤ 2 ^ K := Nat.sub_le _ _
  have hd : d < 2 ^ K := lt_of_le_of_lt
    ((Nat.mod_le _ _).trans (Nat.div_le_self _ _)) ((ZMod.val_lt x).trans_le hq)
  have hy := (ZMod.val_lt y).trans_le hq
  constructor
  · simp [WideMul, WideMulTM.component, Component.Admissible, Component.Shaped, pt, Size.eval, Component.env, hd, hy]
  · change [[WideMulTM.value K h d y.val]] = _
    rw [WideMulTM.digit_eq h i x y]

end AdvancedCryptography.ExpLUT.Arch

import PE.ExpLUT.Impl.ArithAdd
import SigabaNeoStd.Lattices.Homomorphic.Norm
import SigabaNeoStd.Machines.Prog.Macros
import SigabaNeoStd.Machines.Prog.ExactBounds
import SigabaNeoStd.Machines.Prog.WordModBlocks

/-!
# Linear time on individual coefficients

These tape programs use balanced bit branches and a constant number of column
sweeps. A short signed multiplier is complemented along with its multiplicand
when its top digit is set. Sixteen saturating decrements then suffice, even for
the two endpoints of the support of the centered binomial distribution.
The Component specifies the saturation on all possible input words.
-/

namespace AdvancedCryptography.ExpLUT.Arch.Short
open Cslib Turing SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog
open SigabaNeo.ComponentMachines SigabaNeo.ComponentMachines.ExpLUTArith

inductive Op where
  | plus | minus | times

def name : Op → String
  | .plus => "WordAdd"
  | .minus => "WordSub"
  | .times => "ShortMul"

def flipX : Op → Bool → Bool
  | .times, b => b
  | _, _ => false

def flipY : Op → Bool → Bool
  | .times, b => b
  | .minus, _ => true
  | .plus, _ => false

def adjust (K x : ℕ) (b : Bool) := if b then modQ K - x else x

def combine : Op → ℕ → ℕ → ℕ → ℕ
  | .times, K, x, y => min 16 x * y % modQ K
  | _, K, x, y => (x + y) % modQ K

def value (op : Op) (K x y : ℕ) : ℕ :=
  let b := hd (Component.bitsBE K x)
  if K = 0 then 0 else
    combine op K (adjust K x (flipX op b)) (adjust K y (flipY op b))

def component (op : Op) : Component where
  name := name op
  params := ["K"]
  inputs := [pt "x" 1 "K", pt "y" 1 "K"]
  outputs := [pt "z" 1 "K"]
  meaning ps xs _ :=
    [[value op (par ps 0) ((port xs 0).getD 0 0) ((port xs 1).getD 0 0)]]

theorem modulus {K : ℕ} (h : 0 < K) : 0 < modQ K ∧ modQ K < 2 ^ K := by
  have : 1 < 2 ^ K := Nat.one_lt_two_pow (by omega)
  unfold modQ
  omega

theorem value_lt (op : Op) (K x y : ℕ) : value op K x y < 2 ^ K := by
  by_cases h : K = 0
  · simp [value, h]
  have ⟨hl, hu⟩ := modulus (Nat.pos_of_ne_zero h)
  cases op <;> simp only [value, h, ite_false, combine] <;>
    exact (Nat.mod_lt _ hl).trans hu

theorem env_K (op : Op) (K : ℕ) : (component op).env [K] "K" = K := by simp [component, Component.env]

theorem shaped (op : Op) : (component op).OutputsShaped := by
  intro ps xs h cs _
  have hps : ps.length = 1 := h.1
  obtain ⟨K, rfl⟩ := List.length_eq_one_iff.mp hps
  simp [Component.Shaped, component, pt, Component.env, Size.eval, par, value_lt]

theorem inputs (op : Op) {ps : List ℕ} {xs : List (List ℕ)} (h : (component op).Admissible ps xs) :
    ∃ K x y, ps = [K] ∧ xs = [[x], [y]] ∧ x < 2 ^ K ∧ y < 2 ^ K := by
  obtain ⟨hps, ⟨hxs, hs⟩, -⟩ := h
  change ps.length = 1 at hps
  change xs.length = 2 at hxs
  match ps, xs, hps, hxs with
  | [K], [X, Y], _, _ =>
    simp [component, pt, Component.env, Size.eval] at hs
    obtain ⟨x, rfl⟩ := List.length_eq_one_iff.mp hs.1.1
    obtain ⟨y, rfl⟩ := List.length_eq_one_iff.mp hs.2.1
    exact ⟨K, x, y, rfl, rfl, hs.1.2 x (by simp), hs.2.2 y (by simp)⟩

/-- Tapes 1, 2 hold the operands, 3 the modulus, 4 the accumulator, 5 and 6
the constants zero and one. Tapes 7 and 8 hold the temporary difference and
the zero flag. Tape 0 initially holds the width. -/
abbrev P := Prog 9
abbrev S := Tape.Store 9

def changeSigns (x y : Bool) : P :=
  .seq (.prim (.carry (if x then notOp else keepOp) 1 1))
    (.prim (.carry (if y then notOp else keepOp) 2 2))

def orient (op : Op) : P := .ifBit 1
  (changeSigns (flipX op true) (flipY op true))
  (changeSigns (flipX op false) (flipY op false))

def pad : P := seqs (.prim (.copy 5 1))
  [setZero 5, .prim (.copy 6 5), .prim (.snoc 6 true), .prim (.copy 3 5),
   .prim (.carry notOp 3 3), .prim (.cons 3 false), .prim (.cons 5 false),
   .prim (.copy 4 5), .prim (.cons 1 false), .prim (.cons 2 false)]

def step : P := seqs (.prim (.eq 1 5 8))
  [.ifBit 8 (.prim (.carry keepOp 1 6)) (sub 1 6),
   .ifBit 8 (.prim (.carry keepOp 4 2)) (add 4 2),
   condSub 4 3 7]

def rounds : ℕ → P
  | 0 => .prim (.clear 8)
  | n+1 => .seq (rounds n) step

def compute : Op → P
  | .times => .seq (rounds 16) (.prim (.copy 1 4))
  | _ => .seq (condSub 1 3 7) (.seq (add 1 2) (condSub 1 3 7))

def finish : P := seqs (.prim (.tail 1))
  [.prim (.clear 2), .prim (.clear 3), .prim (.clear 4), .prim (.clear 5),
    .prim (.clear 6), .prim (.clear 7), .prim (.clear 8)]

def prog (op : Op) : P :=
  .seq (.prim (.clear 0)) (.ifBlank 1 (.prim (.clear 0))
    (seqs (orient op) [pad, compute op, finish]))

theorem wf_rounds (n : ℕ) : (rounds n).WF := by
  induction n with
  | zero => trivial
  | succ n ih => exact ⟨ih, trivial, ⟨trivial, trivial⟩, ⟨trivial, trivial⟩, wf_condSub ..⟩

theorem wf (op : Op) : (prog op).WF := by
  have hc : (compute op).WF := by
    cases op
    · exact ⟨wf_condSub .., trivial, wf_condSub ..⟩
    · exact ⟨wf_condSub .., trivial, wf_condSub ..⟩
    · exact ⟨wf_rounds _, trivial⟩
  simp only [prog, seqs, orient, changeSigns, pad, finish, setZero, WF, hc, and_self]

theorem obl_rounds (n : ℕ) : (rounds n).Obl := by
  induction n with
  | zero => exact .prim _
  | succ n ih =>
    exact .seq ih (.seq (.prim _) (.seq (.ifBit _ (.prim _) (.prim _) rfl)
      (.seq (.ifBit _ (.prim _) (.prim _) rfl) (obl_condSub ..))))

theorem ob (op : Op) : (prog op).Obl := by
  have hc : (compute op).Obl := by
    cases op
    · exact .seq (obl_condSub ..) (.seq (.prim _) (obl_condSub ..))
    · exact .seq (obl_condSub ..) (.seq (.prim _) (obl_condSub ..))
    · exact .seq (obl_rounds _) (.prim _)
  have hp : pad.Obl := by
    apply obl_seqs (.prim _)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    repeat' constructor
  have hf : finish.Obl := by
    apply obl_seqs (.prim _)
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    repeat' constructor
  exact .seq (.prim _) (.ifBlank _ (.prim _)
    (.seq (.ifBit _ (.seq (.prim _) (.prim _)) (.seq (.prim _) (.prim _)) rfl)
      (.seq hp (.seq hc hf))))

theorem cf (op : Op) : (prog op).CoinFree := by cases op <;> rfl

theorem free (op : Op) : (prog op).LoopFree := by
  have hr : ∀ n, (rounds n).LoopFree := by
    intro n
    induction n with
    | zero => trivial
    | succ n ih =>
      exact ⟨ih, by simp [step, seqs, condSub, LoopFree, sub, add]⟩
  cases op <;> simp [prog, seqs, orient, changeSigns, pad, setZero, compute, finish,
    LoopFree, condSub, sub, add, hr]

section Run

variable {K x y r : ℕ}

theorem adjust_lt (h : x < 2^K) (b : Bool) : adjust K x b < 2^K := by
  have : 0 < 2 ^ K := by positivity
  unfold adjust modQ
  split <;> omega

theorem extend {v : ℕ} (h : v < 2 ^ K) : v < 2 ^ (K + 1) := by
  rw [pow_succ]; omega

theorem orient_word (b : Bool) (hx : x < 2 ^ K) :
    (carryOp (if b then notOp else keepOp) (Component.bitsBE K x) (Component.bitsBE K x)).2 =
      Component.bitsBE K (adjust K x b) := by
  cases b
  · exact carryOp_keepOp _ _
  · rw [ite_eq_left rfl, carryOp_notOp]
    apply eq_bitsBE
    · simp
    · rw [Pointwise.bitsVal_map_not, Component.length_bitsBE, bitsVal_bitsBE_of_lt hx]
      rfl

theorem run_orient (op : Op) (s : S) (sx : s 1 = Component.bitsBE K x) (sy : s 2 = Component.bitsBE K y)
    (hx : x < 2 ^ K) (hy : y < 2 ^ K) :
    let t := run (orient op) s
    let b := hd (Component.bitsBE K x)
    t 0 = s 0 ∧ t 1 = Component.bitsBE K (adjust K x (flipX op b)) ∧
      t 2 = Component.bitsBE K (adjust K y (flipY op b)) := by
  simp only [orient, run_ifBit, sx]
  cases h : hd (Component.bitsBE K x) <;>
    simp [changeSigns, run_prim, Prim.apply, sx, sy,
      orient_word _ hx, orient_word _ hy]

structure Holds (K x y r : ℕ) (s : S) : Prop where
  blank : s 0 = []
  lhs : s 1 = wide K x
  rhs : s 2 = wide K y
  modulus : s 3 = wide K (modQ K)
  acc : s 4 = wide K r
  zero : s 5 = wide K 0
  one : s 6 = wide K 1

theorem widen (hx : x < 2 ^ K) : false :: Component.bitsBE K x = wide K x :=
  wide_eq (by simp) (by rw [bitsVal_cons_false, bitsVal_bitsBE_of_lt hx])

theorem run_pad (s : S) (h0 : s 0 = []) (sx : s 1 = Component.bitsBE K x)
    (sy : s 2 = Component.bitsBE K y) (hx : x < 2^K) (hy : y < 2^K) :
    Holds K x y 0 (run pad s) := by
  have hq : false :: (List.replicate K false).map (!·) = wide K (modQ K) := by
    apply wide_eq
    · simp
    · rw [bitsVal_cons_false, Pointwise.bitsVal_map_not, List.length_replicate,
        bitsVal_replicate_false, Nat.sub_zero]
  have hqt : false :: List.replicate K true = wide K (modQ K) := by simpa using hq
  have hone : List.replicate K false ++ [true] = wide K 1 :=
    wide_eq (by simp) (bitsVal_rep_append K true)
  have hz : false :: List.replicate K false = wide K 0 := by
    rw [wide_zero, List.replicate_succ]
  constructor <;> simp only [pad, run_seqs_cons, run_seqs_nil, run_prim, Prim.apply, setZero,
    Function.update_apply, carryOp_zeroOp_snd, carryOp_notOp] <;>
    simp [h0, sx, sy, hqt, hone, hz, widen hx, widen hy]

theorem red {i : Fin 9} (hi : i ≠ 3) (hic : i ≠ 7)
    (s : S) (sq : s 3 = wide K (modQ K)) (sx : s i = wide K x)
    (hk : 0 < K) (hx : x < 2 * modQ K) :
    run (condSub i 3 7) s =
      Function.update (Function.update s 7 []) i (wide K (x % modQ K)) := by
  have hq := (modulus hk).2
  have vx : bitsVal (s i) = x := by
    rw [sx, bitsVal_wide (by rw [pow_succ]; omega)]
  have vq : bitsVal (s 3) = modQ K := by rw [sq, bitsVal_wide (extend hq)]
  obtain ⟨w, hw, hv, hr⟩ := run_condSub hi hic (by decide) s (n := K)
    (by simp [sx]) (by simp [sq]) (by rwa [vq]) (by rwa [vx, vq])
  rw [vx, vq] at hv
  rw [hr, wide_eq hw hv]

theorem add_words (hx : x < 2^K) (hy : y < 2^K) :
    (carryOp addBit (wide K x) (wide K y)).2 = wide K (x + y) := by
  apply wide_eq (by simp)
  rw [bitsVal_carryOp_add (by simp) (by
    rw [bitsVal_wide (extend hx), bitsVal_wide (extend hy), length_wide, pow_succ]
    omega), bitsVal_wide (extend hx), bitsVal_wide (extend hy)]

theorem dec_word (hx : x < 2^K) (hp : x ≠ 0) :
    (carryOp subBit (wide K x) (wide K 1)).2 = wide K (x - 1) := by
  have h1 : 1 < 2 ^ (K + 1) := Nat.one_lt_two_pow (by omega)
  apply wide_eq (by simp)
  rw [bitsVal_carryOp_sub_of_le (by simp) (by
    rw [bitsVal_wide (extend hx), bitsVal_wide h1]
    omega), bitsVal_wide (extend hx), bitsVal_wide h1]

theorem run_step (hk : 0 < K) (hx : x < 2^K) (hy : y < 2^K) (hr : r < modQ K)
    {s : S} (h : Holds K x y r s) :
    Holds K (x - 1) y ((r + if x = 0 then 0 else y) % modQ K) (run step s) := by
  have hi := hr.trans (modulus hk).2
  have he : s 1 = s 5 ↔ x = 0 := by
    rw [h.lhs, h.zero]
    refine ⟨fun e => ?_, by rintro rfl; rfl⟩
    have eq := congrArg bitsVal e
    rwa [bitsVal_wide (extend hx), bitsVal_wide (by positivity)] at eq
  have hb : y ≤ modQ K := by unfold modQ; omega
  let body := seqs (.prim (.eq 1 5 8) : P)
    [.ifBit 8 (.prim (.carry keepOp 1 6)) (sub 1 6),
     .ifBit 8 (.prim (.carry keepOp 4 2)) (add 4 2)]
  let t := run body s
  have hs : Holds K (x - 1) y (r + if x = 0 then 0 else y) t := by
    by_cases z : x = 0
    · have he' := he.mpr z
      constructor <;> simp [t, body, seqs, run_prim, Prim.apply, run_ifBit,
        he', hd, carryOp_keepOp, z, h.blank, h.rhs, h.modulus, h.acc, h.zero, h.one]
    · have he' := mt he.mp z
      have hne : wide K x ≠ wide K 0 := by rw [← h.lhs, ← h.zero]; exact he'
      constructor <;> simp [t, body, seqs, run_prim, Prim.apply, run_ifBit,
        sub, add, hd, z, hne, h.blank, h.lhs, h.rhs, h.modulus, h.acc, h.zero,
        h.one, dec_word hx z, add_words hi hy]
  change Holds _ _ _ _ (run (condSub 4 3 7) t)
  rw [red (by decide) (by decide) t hs.modulus hs.acc hk (by split <;> omega)]
  constructor <;> simp [hs.blank, hs.lhs, hs.rhs, hs.modulus, hs.zero, hs.one]

theorem run_rounds (hk : 0 < K) (hx : x < 2^K) (hy : y < 2^K)
    {s : S} (h : Holds K x y 0 s) (n : ℕ) :
    Holds K (x - n) y (min n x * y % modQ K) (run (rounds n) s) := by
  induction n with
  | zero =>
    constructor <;> simp [rounds, run_prim, Prim.apply,
      h.blank, h.lhs, h.rhs, h.modulus, h.acc, h.zero, h.one]
  | succ n ih =>
    have hstep := run_step hk (by omega : x - n < 2^K) hy (Nat.mod_lt _ (modulus hk).1) ih
    rw [Nat.sub_sub, Nat.mod_add_mod] at hstep
    rw [rounds, run_seq]
    by_cases hl : x ≤ n
    · simpa [Nat.sub_eq_zero_of_le hl, min_eq_right hl, min_eq_right (show x ≤ n + 1 by omega)]
        using hstep
    · simpa [show x - n ≠ 0 by omega, min_eq_left (show n ≤ x by omega),
        min_eq_left (show n + 1 ≤ x by omega), Nat.succ_mul] using hstep

theorem run_sum (hk : 0 < K) (hx : x < 2^K) (hy : y < 2^K)
    {s : S} (h : Holds K x y 0 s) :
    let t := run (.seq (condSub 1 3 7) (.seq (add 1 2) (condSub 1 3 7))) s
    t 0 = [] ∧ t 1 = wide K ((x + y) % modQ K) := by
  have ⟨hl,hu⟩ := modulus hk
  have hx' : x ≤ modQ K := by unfold modQ; omega
  have hy' : y ≤ modQ K := by unfold modQ; omega
  have hm := Nat.mod_lt x hl
  let u := run (condSub 1 3 7) s
  have hu' : u = Function.update (Function.update s 7 []) 1 (wide K (x % modQ K)) :=
    red (by decide) (by decide) s h.modulus h.lhs hk (by omega)
  let t := run (add 1 2) u
  have ht : t = Function.update u 1 (wide K (x % modQ K + y)) := by
    simp [t, run_prim, Prim.apply, hu', h.rhs, add_words (hm.trans hu) hy]
  change (run (condSub 1 3 7) t) 0 = [] ∧ (run (condSub 1 3 7) t) 1 = _
  rw [red (by decide) (by decide) t (by simp [ht, hu', h.modulus] : t 3 = wide K (modQ K))
    (by simp [ht] : t 1 = wide K (x % modQ K + y)) hk (by omega)]
  simp [ht, hu', h.blank, Nat.mod_add_mod]

theorem run_compute (op : Op) (hk : 0 < K) (hx : x < 2^K) (hy : y < 2^K)
    {s : S} (h : Holds K x y 0 s) :
    let t := run (compute op) s
    t 0 = [] ∧ t 1 = wide K (combine op K x y) := by
  cases op
  · exact run_sum hk hx hy h
  · exact run_sum hk hx hy h
  · have a := run_rounds hk hx hy h 16
    simp [compute, combine, run_prim, Prim.apply, a.blank, a.acc]

theorem finish_run (s : S) (h0 : s 0 = []) (hx : s 1 = wide K x) (hx' : x < 2^K) :
    run finish s = fun i => [[], Component.bitsBE K x].getD i.val [] := by
  rw [← widen hx'] at hx
  funext i
  fin_cases i <;> simp [finish, seqs, run_prim, Prim.apply, h0, hx]

def initial (K x y : ℕ) : S :=
  fun i => [Component.bitsBE (Nat.size K) K, Component.bitsBE K x, Component.bitsBE K y].getD i.val []

theorem input_eq (op : Op) (K x y : ℕ) :
    (component op).inputStore 9 [K] [[x],[y]] = initial K x y := by
  funext i
  simp [initial, Component.inputStore, Component.words, component, pt, Size.eval, Component.env]

theorem output_eq (op : Op) (K v : ℕ) :
    (component op).outputStore 9 [K] [[v]] = fun i => [[], Component.bitsBE K v].getD i.val [] := by
  funext i
  simp [Component.outputStore, Component.words, component, pt, Size.eval, Component.env]

theorem run_prog (op : Op) (ps : List ℕ) (xs : List (List ℕ)) (h : (component op).Admissible ps xs) :
    run (prog op) ((component op).inputStore 9 ps xs) =
      (component op).outputStore 9 ps ((component op).meaning ps xs []) := by
  obtain ⟨K, x, y, rfl, rfl, hx, hy⟩ := inputs op h
  change _ = (component op).outputStore 9 [K] [[value op K x y]]
  rw [input_eq, output_eq, prog, run_seq, run_prim, Prim.apply, run_ifBlank]
  by_cases hk : K = 0
  · subst K
    rw [ite_eq_left (by rfl), run_prim, Prim.apply]
    funext i
    fin_cases i <;> rfl
  let s := Function.update (initial K x y) 0 []
  have sx : s 1 = Component.bitsBE K x := by simp [s]; rfl
  have sy : s 2 = Component.bitsBE K y := by simp [s]; rfl
  have hn : s 1 ≠ [] := by intro he; have := congrArg List.length he; simp [sx, hk] at this
  rw [ite_eq_right hn, run_seqs_cons, run_seqs_cons, run_seqs_cons, run_seqs_nil]
  obtain ⟨h0, h1, h2⟩ := run_orient op s sx sy hx hy
  have hp := run_pad _ (h0.trans (by simp [s])) h1 h2 (adjust_lt hx _) (adjust_lt hy _)
  have hc := run_compute op (Nat.pos_of_ne_zero hk) (adjust_lt hx _) (adjust_lt hy _) hp
  have hl := value_lt op K x y
  simp only [value, hk, ite_false] at hl ⊢
  exact finish_run _ hc.1 hc.2 hl

end Run

theorem canon_eq (op : Op) (K : ℕ) : canon (component op) 9 [K] = initial K 0 0 := by
  rw [canon, ← input_eq]
  rfl

theorem initial_width (K : ℕ) : maxLen (initial K 0 0) = K := by
  apply le_antisymm
  · apply (maxLen_le_iff _ _).mpr
    intro i
    apply ArithAddTM.length_getD_le
    simp [ArithAddTM.size_le_self]
  · have h := length_le_maxLen (initial K 0 0) 1
    change (Component.bitsBE K 0).length ≤ _ at h
    rwa [Component.length_bitsBE] at h

theorem time (op : Op) :
    ∃ C, 0 < C ∧ ∀ ps, ps.length = (component op).params.length →
      exactTime (prog op) (canon (component op) 9 ps) ≤ C * ((Size.var "K").eval 0 ((component op).env ps) + 1) ∧
      (Size.var "K").eval 0 ((component op).env ps) ≤ C * exactTime (prog op) (canon (component op) 9 ps) := by
  let n := pcount (prog op)
  let C := n * (2 * n + 7) + 1
  have hc : 0 < C := Nat.succ_pos _
  refine ⟨C, hc, fun ps hp => ?_⟩
  obtain ⟨K, rfl⟩ := List.length_eq_one_iff.mp (show ps.length = 1 from hp)
  simp only [canon_eq, Size.eval, env_K]
  constructor
  · refine (exactTime_le_timeBound _ (cf op) K _ (initial_width K).le).trans ?_
    refine (timeBound_le_pcount _ (free op) K).trans ?_
    change n * (2 * (K + n) + 5) ≤ C * (K + 1)
    calc
      _ ≤ n * ((2 * n + 7) * (K + 1)) := Nat.mul_le_mul_left _ (by nlinarith)
      _ ≤ _ := by rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_succ _)
  · refine le_trans ?_ (Nat.le_mul_of_pos_left _ hc)
    rw [prog, exactTime_seq, exactTime_prim, initial_width]
    omega

noncomputable def impl (op : Op) : Impl (component op) where
  label := "tm"
  cost := "K"
  steps ps := exactTime (prog op) (canon (component op) 9 ps)
  size := 6 * (prog op).size * 3 ^ 9 * ComponentMachine.entryBits 9 (prog op).size
  shaped := shaped op
  machine := ⟨_, implements_prog_direct _ _ (wf op) (cf op) (P := ∅) (by simp)
    (ObP.of_obl (ob op) (cf op) (by simp)) (fun _ => rfl) (run_prog op),
    show (3 : ℕ) ≤ 9 by decide, by rw [descLen_toComponent, card_state]⟩
  tight := time op

section Field
open SigabaNeo.Lattices

variable {K : ℕ} [NeZero (modQ K)]

theorem cast_adjust (x : ZMod (modQ K)) (b : Bool) :
    (adjust K x.val b : ZMod (modQ K)) = if b then -x else x := by
  cases b
  · exact ZMod.natCast_zmod_val _
  · change ((modQ K - x.val : ℕ) : ZMod (modQ K)) = -x
    rw [Nat.cast_sub (ZMod.val_lt _).le, ZMod.natCast_self, ZMod.natCast_zmod_val, zero_sub]

theorem magnitude (hk : 0 < K) (x : ZMod (modQ K)) :
    adjust K x.val (hd (Component.bitsBE K x.val)) = zabs x := by
  have hs := hd_eq_true_iff (l := Component.bitsBE K x.val) (n := K-1) (by simp; omega)
  rw [bitsVal_bitsBE_of_lt ((ZMod.val_lt x).trans (modulus hk).2)] at hs
  have hp : modQ K + 1 = 2 ^ (K - 1) * 2 := by
    rw [← pow_succ, Nat.sub_add_cancel hk]
    exact Nat.sub_add_cancel (Nat.two_pow_pos K)
  rw [zabs, ZMod.valMinAbs_natAbs_eq_min]
  unfold adjust
  split_ifs with hb
  · have := hs.mp hb
    rw [min_eq_right (by omega)]
  · have := mt hs.mpr hb
    rw [min_eq_left (by omega)]

theorem plus_eq (hk : 0 < K) (x y : ZMod (modQ K)) :
    value .plus K x.val y.val = (x + y).val := by
  simp only [value, Nat.ne_of_gt hk, ite_false, combine, flipX, flipY]
  rw [← ZMod.val_natCast (modQ K) _, Nat.cast_add, cast_adjust x, cast_adjust y]
  rfl

theorem minus_eq (hk : 0 < K) (x y : ZMod (modQ K)) :
    value .minus K x.val y.val = (x - y).val := by
  simp only [value, Nat.ne_of_gt hk, ite_false, combine, flipX, flipY]
  rw [← ZMod.val_natCast (modQ K) _, Nat.cast_add, cast_adjust x, cast_adjust y]
  exact congrArg ZMod.val (sub_eq_add_neg x y).symm

theorem times_eq (hk : 0 < K) (x y : ZMod (modQ K)) (hx : zabs x ≤ 16) :
    value .times K x.val y.val = (x * y).val := by
  have hmag := magnitude hk x
  simp only [value, Nat.ne_of_gt hk, ite_false, combine, flipX, flipY]
  rw [min_eq_right (hmag.le.trans hx), ← ZMod.val_natCast (modQ K) _, Nat.cast_mul,
      cast_adjust x, cast_adjust y]
  split <;> simp

end Field

end AdvancedCryptography.ExpLUT.Arch.Short

namespace AdvancedCryptography.ExpLUT.Arch
open SigabaNeo.Circuit

def ShortMul := Short.component .times
def WordAdd := Short.component .plus
def WordSub := Short.component .minus

noncomputable def ShortMul.tm : Impl ShortMul := Short.impl .times
noncomputable def WordAdd.tm : Impl WordAdd := Short.impl .plus
noncomputable def WordSub.tm : Impl WordSub := Short.impl .minus

end AdvancedCryptography.ExpLUT.Arch

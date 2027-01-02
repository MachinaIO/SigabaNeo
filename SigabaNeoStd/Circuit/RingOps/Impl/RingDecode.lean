import SigabaNeoStd.Circuit.RingOps.Shapes
import SigabaNeoStd.Circuit.RingOps.Component
import SigabaNeoStd.Circuit.Ops.Mux
import SigabaNeoStd.Machines.ComponentMachine.BranchGate

/-!
# `Decode` on column primitives

`Decode⟨N, K⟩` reads the constant coefficient `x` (the first `K` bits of the input) modulo
`q = 2^K − 1` and decodes it: `true` iff `4 |c| ≥ q` for the centered representative `c`. For
`K ≥ 2` this is the exclusive or of the two most significant bits of `x` (`decode_bits`: with
`Q = 2^{K−2}`, decoding gives `true` exactly on `[Q, 3Q)`, and `x = q` reads as `0`). For `K = 0`
the ring `ℤ_0 = ℤ` decodes `0` to `true`; for `K = 1` and for `N = 0` the bit is `false`.

Six tapes: `0` `N`, `1` `K`, `2` the input `v`, then scratch. The machine first reads tape `2`.
If it is blank (`N K = 0`) it reads tape `1` and writes the bit (`true` iff `K = 0`) on tape `2`
alone: a constant number of steps, the parameter words never swept. Otherwise the program `prog`
(branches on blank tapes choose the case `K = 1` or `K ≥ 2`; the main case pops the two first bits
of `v` and combines them with one `carry`) runs, and `relay` moves the bit to tape `2`. A constant
number of primitives over words shorter than `N K` (for `N, K ≥ 1`): `Θ(N K)` steps.
-/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.Lattices SigabaNeo.Circuit.Ops.LogicTM SigabaNeo.ComponentMachines.BranchGate Cslib Turing

namespace DecodeTM

/-! ### Decoding modulo `2^K − 1` -/

/-- **Decoding modulo `4 Q − 1`** of `(2 a + b) Q + r`, `r < Q`, is `a xor b`. -/
theorem decode_bits (Q r : ℕ) (hQ : 1 ≤ Q) (hr : r < Q) (a b : Bool) :
    decodeZMod (4 * Q - 1) (((2 * a.toNat + b.toNat) * Q + r : ℕ) : ZMod (4 * Q - 1)) =
      xor a b := by
  have : NeZero (4 * Q - 1) := ⟨by omega⟩
  set x := (2 * a.toNat + b.toNat) * Q + r with hx
  rw [decodeZMod, ZMod.valMinAbs_def_pos, ZMod.val_natCast]
  cases a <;> cases b <;> simp only [Bool.toNat_true, Bool.toNat_false] at hx <;>
    simp only [Bool.xor_false, Bool.xor_true, Bool.not_false, Bool.not_true]
  · rw [Nat.mod_eq_of_lt (by omega)]
    split_ifs with h
    · simp only [decide_eq_false_iff_not, not_le]
      rw [abs_of_nonneg (by positivity)]; omega
    · omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    split_ifs with h
    · simp only [decide_eq_true_eq]
      rw [abs_of_nonneg (by positivity)]; omega
    · omega
  · rw [Nat.mod_eq_of_lt (by omega)]
    split_ifs with h
    · omega
    · simp only [decide_eq_true_eq]
      rw [abs_of_nonpos (by omega)]; omega
  · by_cases hxq : x < 4 * Q - 1
    · rw [Nat.mod_eq_of_lt hxq]
      split_ifs with h
      · omega
      · simp only [decide_eq_false_iff_not, not_le]
        rw [abs_of_nonpos (by omega)]; omega
    · rw [show x = 4 * Q - 1 by omega, Nat.mod_self]
      split_ifs with h
      · simp; omega
      · omega

/-- Decoding the value of a word of `k + 2` bits. -/
theorem decode_word (k : ℕ) (a b : Bool) (l : List Bool) (hl : l.length = k) :
    decodeZMod (modQ (k + 2)) ((bitsVal (a :: b :: l) : ℕ) : ZMod (modQ (k + 2))) = xor a b := by
  have h := decode_bits (2 ^ k) (bitsVal l) (Nat.one_le_two_pow) (hl ▸ bitsVal_lt l) a b
  have e1 : 4 * 2 ^ k - 1 = modQ (k + 2) := by simp only [modQ]; ring_nf
  have e2 : (2 * a.toNat + b.toNat) * 2 ^ k + bitsVal l = bitsVal (a :: b :: l) := by
    simp only [bitsVal, List.length_cons, hl, pow_succ]; ring
  rw [e1, e2] at h
  exact h

/-! ### The program -/

def xorOp : DigitOp := fun x y _ => (xor x y, false)

/-- `3 := K` without its first bit: blank iff `K < 2`. -/
def tst : Prog 6 := .seq (.prim (.copy 3 1)) (.prim (.tail 3))

/-- The main case: the exclusive or of the two first bits of `v`. -/
def main : Prog 6 := line (.pop 2 4) [.pop 2 5, .carry xorOp 4 5, .copy 0 4]

def body : Prog 6 :=
  .ifBlank 1 (.seq (.prim (.clear 0)) (.prim (.cons 0 true)))
    (.ifBlank 3 (.seq (.prim (.clear 0)) (.prim (.cons 0 false)))
      (.ifBlank 0 (.seq (.prim (.clear 0)) (.prim (.cons 0 false))) main))

def fin : Prog 6 := line (.clear 1) [.clear 2, .clear 3, .clear 4, .clear 5]

def prog : Prog 6 := .seq tst (.seq body fin)

theorem wf : prog.WF := by
  simp [prog, tst, body, main, fin, line, Prog.WF]

theorem coinFree : prog.CoinFree := rfl

theorem obp : ObP ∅ prog := by
  unfold prog tst body main fin line
  obp_tac

theorem run_K0 (A0 A2 : List Bool) :
    run prog (ofList [A0, [], A2] : Tape.Store 6) = ofList [[true]] := by
  funext i
  fin_cases i <;> simp [prog, tst, body, fin, line, run_ifBlank, run_prim, Prim.apply, ofList]

theorem run_K1 (A0 A2 : List Bool) (x : Bool) :
    run prog (ofList [A0, [x], A2] : Tape.Store 6) = ofList [[false]] := by
  funext i
  fin_cases i <;> simp [prog, tst, body, fin, line, run_ifBlank, run_prim, Prim.apply, ofList]

theorem run_N0 (A2 : List Bool) (x y : Bool) (z : List Bool) :
    run prog (ofList [[], x :: y :: z, A2] : Tape.Store 6) = ofList [[false]] := by
  funext i
  fin_cases i <;> simp [prog, tst, body, fin, line, run_ifBlank, run_prim, Prim.apply, ofList]

theorem run_main (u : Bool) (us : List Bool) (x y : Bool) (z : List Bool) (a b : Bool)
    (rest : List Bool) :
    run prog (ofList [u :: us, x :: y :: z, a :: b :: rest] : Tape.Store 6) =
      ofList [[xor a b]] := by
  funext i
  fin_cases i <;> simp [prog, tst, body, main, fin, line, run_ifBlank, run_prim, Prim.apply, ofList,
    carryOp, xorOp]

/-! ### Inputs and outputs -/

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : Decode.Admissible ps xs) :
    ∃ N K v, ps = [N, K] ∧ xs = [v] ∧ v.length = N ∧ ∀ x ∈ v, x < 2 ^ K := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [N, K], [v], _, _ =>
    simp only [Decode, pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq, Size.eval] at hsh
    obtain ⟨hv, hv'⟩ := hsh
    exact ⟨N, K, v, rfl, rfl, by simpa [Component.env, List.lookup] using hv,
      by simpa [Component.env, List.lookup] using hv'⟩

theorem inputStore_eq (N K : ℕ) (v : List ℕ) :
    Decode.inputStore 6 [N, K] [v] =
      ofList [Component.bitsBE (Nat.size N) N, Component.bitsBE (Nat.size K) K, v.flatMap (Component.bitsBE K)] := by
  funext i
  fin_cases i <;> simp [Component.inputStore, Component.words, Decode, pt, Size.eval, Component.env, List.lookup]

theorem outputStore_eq (N K : ℕ) (xs : List (List ℕ)) (b : Bool)
    (h : decodeZMod (modQ K) (((port xs 0).getD 0 0 : ℕ) : ZMod (modQ K)) = b) :
    Decode.outputStore0 6 [N, K] (Decode.meaning [N, K] xs []) = ofList [[b]] := by
  have e : Decode.meaning [N, K] xs [] = [[b.toNat]] := by
    rw [← h]; rfl
  rw [e]
  funext i
  cases b <;> fin_cases i <;> simp [Component.outputStore0, Component.words, Decode, pt, Size.eval, Component.bitsBE]

theorem outputStore_eq' (N K : ℕ) (xs : List (List ℕ)) (b : Bool)
    (h : decodeZMod (modQ K) (((port xs 0).getD 0 0 : ℕ) : ZMod (modQ K)) = b) :
    Decode.outputStore 6 [N, K] (Decode.meaning [N, K] xs []) = ofList [[], [], [b]] := by
  have e : Decode.meaning [N, K] xs [] = [[b.toNat]] := by
    rw [← h]; rfl
  rw [e]
  funext i
  cases b <;> fin_cases i <;> simp [Component.outputStore, Component.words, Decode, pt, Size.eval, Component.bitsBE]

/-- The bit of the zero coefficient: `true` iff `K = 0`. -/
theorem decode_zero (K : ℕ) : decodeZMod (modQ K) ((0 : ℕ) : ZMod (modQ K)) = decide (K = 0) := by
  rcases Nat.lt_or_ge K 2 with hK | hK
  · interval_cases K
    · simp [decodeZMod]; exact abs_nonneg _
    · simp [decodeZMod, modQ]
  · have h4 : 4 ≤ 2 ^ K := by
      calc 4 = 2 ^ 2 := rfl
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) hK
    have h4' : (4 : ℤ) ≤ 2 ^ K := by exact_mod_cast h4
    simp [decodeZMod, modQ, show K ≠ 0 by omega]
    linarith

theorem size_eq_zero {n : ℕ} : Nat.size n = 0 ↔ n = 0 := by
  constructor
  · intro h; by_contra hn; have := Nat.size_pos.mpr (Nat.pos_of_ne_zero hn); omega
  · rintro rfl; exact Nat.size_zero

theorem bitsBE_eq_nil (w x : ℕ) (hw : w = 0) : Component.bitsBE w x = [] := by subst hw; rfl

/-- A word of length at least two. -/
theorem exists_cons_cons (l : List Bool) (h : 2 ≤ l.length) : ∃ x y z, l = x :: y :: z := by
  match l, h with
  | x :: y :: z, _ => exact ⟨x, y, z, rfl⟩

theorem run_out (N K : ℕ) (v : List ℕ) (hv : v.length = N) (hv' : ∀ x ∈ v, x < 2 ^ K) :
    run prog (Decode.inputStore 6 [N, K] [v]) =
      Decode.outputStore0 6 [N, K] (Decode.meaning [N, K] [v] []) := by
    rw [inputStore_eq]
    have hp : port [v] 0 = v := rfl
    rcases Nat.lt_or_ge K 2 with hK | hK
    · interval_cases K
      · -- `K = 0`: `ℤ_0 = ℤ` and the coefficient is `0`.
        rw [bitsBE_eq_nil (Nat.size 0) 0 Nat.size_zero, run_K0, outputStore_eq N 0 [v] true]
        have h0 : v.getD 0 0 = 0 := by
          rcases v with _ | ⟨x, v⟩
          · rfl
          · simpa using hv' x (by simp)
        rw [hp, h0]
        simp [decodeZMod]
        exact abs_nonneg _
      · rw [show Component.bitsBE (Nat.size 1) 1 = [true] from rfl, run_K1,
          outputStore_eq N 1 [v] false]
        simp [decodeZMod, modQ, Subsingleton.elim (_ : ZMod 1) 0]
    · obtain ⟨k, rfl⟩ : ∃ k, K = k + 2 := ⟨K - 2, by omega⟩
      have hsK : 2 ≤ (Component.bitsBE (Nat.size (k + 2)) (k + 2)).length := by
        rw [Component.length_bitsBE]; exact Nat.lt_size.mpr (by omega)
      obtain ⟨x, y, z, hxyz⟩ := exists_cons_cons _ hsK
      rw [hxyz]
      rcases Nat.eq_zero_or_pos N with hN | hN
      · subst hN
        have hv0 : v = [] := List.eq_nil_of_length_eq_zero (by simpa using hv)
        subst hv0
        rw [bitsBE_eq_nil (Nat.size 0) 0 Nat.size_zero, run_N0, outputStore_eq 0 (k + 2) [[]] false]
        have h4 : 4 ≤ 2 ^ (k + 2) := by
          calc 4 = 2 ^ 2 := rfl
            _ ≤ 2 ^ (k + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
        have h4' : (4 : ℤ) ≤ 2 ^ (k + 2) := by exact_mod_cast h4
        simp [decodeZMod, port]
        linarith
      · have hsN : 1 ≤ (Component.bitsBE (Nat.size N) N).length := by
          rw [Component.length_bitsBE]; exact Nat.size_pos.mpr hN
        obtain ⟨u, us, hu⟩ : ∃ u us, Component.bitsBE (Nat.size N) N = u :: us := by
          match Component.bitsBE (Nat.size N) N, hsN with
          | u :: us, _ => exact ⟨u, us, rfl⟩
        obtain ⟨x0, v', rfl⟩ : ∃ x0 v', v = x0 :: v' := by
          match v, hv with
          | x0 :: v', _ => exact ⟨x0, v', rfl⟩
          | [], h => simp at h; omega
        have hx0 := hv' x0 (by simp)
        have hl : 2 ≤ (Component.bitsBE (k + 2) x0).length := by simp
        obtain ⟨a, b, l, hab⟩ := exists_cons_cons _ hl
        rw [hu, List.flatMap_cons, hab, List.cons_append, List.cons_append, run_main]
        refine (outputStore_eq N (k + 2) [x0 :: v'] (xor a b) ?_).symm
        have hval : bitsVal (a :: b :: l) = x0 := by
          rw [← hab, bitsVal_bitsBE, Nat.mod_eq_of_lt hx0]
        have hll : l.length = k := by
          have := congrArg List.length hab; simp at this; omega
        rw [show (port [x0 :: v'] 0).getD 0 0 = x0 from rfl, ← hval]
        exact decode_word k a b l hll

/-! ### Running time -/

/-- The longest word at the start. -/
def M (N K : ℕ) : ℕ := max (max (Nat.size N) (Nat.size K)) (N * K)

theorem canon_eq (N K : ℕ) :
    canon Decode 6 [N, K] =
      ofList [Component.bitsBE (Nat.size N) N, Component.bitsBE (Nat.size K) K,
        (List.replicate N 0).flatMap (Component.bitsBE K)] := by
  rw [canon, show Decode.zeroInputs [N, K] = [List.replicate N 0] by
    simp [Component.zeroInputs, Decode, pt, Component.env, Size.eval], inputStore_eq]

theorem maxLen3 (A0 A1 A2 : List Bool) :
    maxLen (ofList [A0, A1, A2] : Tape.Store 6) = max (max A0.length A1.length) A2.length := by
  refine le_antisymm (maxLen_ofList_le ?_) ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    omega
  · have h0 := le_maxLen_ofList (k := 6) [A0, A1, A2] 0
    have h1 := le_maxLen_ofList (k := 6) [A0, A1, A2] 1
    have h2 := le_maxLen_ofList (k := 6) [A0, A1, A2] 2
    simp only [Fin.isValue, Fin.val_zero, Fin.val_one, Fin.val_two, List.getD_cons_zero,
      List.getD_cons_succ] at h0 h1 h2
    omega

theorem flatMap_zeros (n w : ℕ) :
    (List.replicate n 0).flatMap (Component.bitsBE w) = List.replicate (n * w) false := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.replicate_succ, List.flatMap_cons, ih, Nat.succ_mul, Nat.add_comm (n * w),
      List.replicate_add]
    congr 1
    have : (Nat.testBit 0) = fun _ => false := funext Nat.zero_testBit
    simp [Component.bitsBE, this, List.map_const']

theorem maxLen_canon (N K : ℕ) : maxLen (canon Decode 6 [N, K]) = M N K := by
  rw [canon_eq, maxLen3, flatMap_zeros, List.length_replicate, Component.length_bitsBE, Component.length_bitsBE,
    M]

theorem steps_bounds (N K : ℕ) :
    2 * M N K + 3 ≤ exactTime prog (canon Decode 6 [N, K]) ∧
      exactTime prog (canon Decode 6 [N, K]) ≤ 40 * M N K + 100 := by
  constructor
  · have h1 := le_exactTime_seq_left tst (.seq body fin) (canon Decode 6 [N, K])
    have h2 := le_exactTime_seq_left (.prim (.copy 3 1)) (.prim (.tail 3)) (canon Decode 6 [N, K])
    rw [exactTime_prim, maxLen_canon] at h2
    exact le_trans (by simp only [Prim.pad]; omega) (h2.trans h1)
  · refine (exactTime_le_timeBound prog coinFree _ _ (maxLen_canon N K).le).trans ?_
    simp [prog, tst, body, main, fin, line, timeBound, lenBound, Prim.pad, Prim.grow]
    omega

/-! ### The gated machine -/

/-- The bit `b` on the blank tape. -/
def bitP (b : Bool) : Prog 1 := .prim (.cons 0 b)

def e2 : Fin 1 ↪ Fin 6 := ⟨fun _ => 2, fun _ _ _ => Subsingleton.elim _ _⟩

theorem e2_0 : e2 0 = 2 := rfl

noncomputable def tm0 : MultiTapeTM 6 Bool (Option ((bitP false).State ⊕ (bitP true).State)) :=
  MultiTapeTM.branch 1 ((detP (bitP false)).extendTapes e2) ((detP (bitP true)).extendTapes e2)

noncomputable def tm : MultiTapeTM 6 Bool (Option ((relay Decode prog).State ⊕
    Option ((bitP false).State ⊕ (bitP true).State))) :=
  MultiTapeTM.branch 2 (detP (relay Decode prog)) tm0

noncomputable def steps (ps : List ℕ) : ℕ :=
  if par ps 0 * par ps 1 = 0 then 5 + 1 + 1
  else exactTime (relay Decode prog) (canon Decode 6 ps) + 1

theorem exactTime_bitP (b : Bool) (s : Tape.Store 6) (h : s 2 = []) :
    exactTime (bitP b) (fun j => s (e2 j)) = 5 := by
  have hm : maxLen (fun j => s (e2 j)) = 0 :=
    Nat.le_zero.mp ((maxLen_le_iff _ _).mpr fun j => by show (s 2).length ≤ 0; simp [h])
  simp [bitP, exactTime, hm, Prim.pad]

theorem implements : (toComponent (MultiTapePTM.ofDeterministic tm : PM 6 _)).Implements Decode steps := by
  refine implements_det tm Decode steps (fun _ => rfl) fun ps xs hx => ?_
  obtain ⟨N, K, v, rfl, rfl, hv, hv'⟩ := admissible hx
  have hl : (v.flatMap (Component.bitsBE K)).length = N * K := by
    simp [List.length_flatMap, Component.length_bitsBE, hv, List.sum_replicate]
  have h2 : Decode.inputStore 6 [N, K] [v] 2 = v.flatMap (Component.bitsBE K) := by
    rw [inputStore_eq]; rfl
  by_cases h0 : N * K = 0
  · have hb : Decode.inputStore 6 [N, K] [v] 2 = [] := by
      rw [h2]; exact List.eq_nil_of_length_eq_zero (by rw [hl, h0])
    have hst : steps [N, K] = 5 + 1 + 1 := by simp [steps, par, h0]
    have hval : (port [v] 0).getD 0 0 = 0 := by
      rcases Nat.mul_eq_zero.mp h0 with h | h
      · subst h; rw [List.eq_nil_of_length_eq_zero hv]; rfl
      · subst h
        rcases v with _ | ⟨x, v⟩
        · rfl
        · show x = 0; simpa using hv' x (by simp)
    have hout := outputStore_eq' N K [v] (decide (K = 0)) (by rw [hval]; exact decode_zero K)
    have hgoal : ∀ b : Bool, b = decide (K = 0) → ∀ i : Fin 6, [N, K].length ≤ i.val →
        place e2 (Decode.inputStore 6 [N, K] [v])
          (run (bitP b) (fun j => Decode.inputStore 6 [N, K] [v] (e2 j))) i =
        Decode.outputStore 6 [N, K] (Decode.meaning [N, K] [v] []) i := by
      intro b hbK i hi
      rw [hout, ← hbK]
      by_cases hi2 : i = 2
      · subst hi2
        rw [← e2_0, place_apply_embed]
        simp [bitP, run_prim, Prim.apply, e2_0, hb, ofList]
      · have hn : i ∉ Set.range e2 := by rintro ⟨j, rfl⟩; exact hi2 rfl
        rw [place_apply_of_not_mem _ _ _ hn, inputStore_eq]
        rcases i with ⟨i, hi6⟩
        simp only [List.length_cons, List.length_nil] at hi
        have : i ≠ 2 := fun h => hi2 (Fin.ext h)
        interval_cases i <;> simp_all [ofList]
    rcases Nat.eq_zero_or_pos K with hK | hK
    · have h1 : Decode.inputStore 6 [N, K] [v] 1 = [] := by
        rw [inputStore_eq]; subst hK; rfl
      refine ⟨_, ?_, hgoal true (by simp [hK])⟩
      rw [hst, ← exactTime_bitP true _ hb]
      exact detRun_branch_eq hb (detRun_branch_eq h1 (detRun_progE e2 (bitP true) trivial rfl _))
    · have h1 : Decode.inputStore 6 [N, K] [v] 1 ≠ [] := by
        rw [inputStore_eq]
        intro h
        have := congrArg List.length h
        simp only [ofList, Fin.val_one, List.getD_cons_succ, List.getD_cons_zero,
          Component.length_bitsBE, List.length_nil] at this
        exact absurd (Nat.size_pos.mpr hK) (by omega)
      refine ⟨_, ?_, hgoal false (by simp; omega)⟩
      rw [hst, ← exactTime_bitP false _ hb]
      exact detRun_branch_eq hb (detRun_branch_ne h1 (detRun_progE e2 (bitP false) trivial rfl _))
  · refine ⟨run (relay Decode prog) (Decode.inputStore 6 [N, K] [v]), ?_, fun i hi => ?_⟩
    · have hb : Decode.inputStore 6 [N, K] [v] 2 ≠ [] := by
        rw [h2]; intro h; have := congrArg List.length h; simp only [hl] at this; simp_all
      rw [show steps [N, K] = exactTime (relay Decode prog) (canon Decode 6 [N, K]) + 1 by
        simp [steps, par, h0]]
      exact detRun_branch_ne (tm₂ := tm0) hb
        (detRun_relay Decode prog wf coinFree (P := ∅) (by simp) obp hx)
    · exact run_relay_agree Decode (by decide) prog rfl _ _ (run_out N K v hv hv') i hi

theorem tight : ∃ C, 0 < C ∧ ∀ ps, ps.length = Decode.params.length →
    steps ps ≤ C * ((Size.mul "N" "K").eval 0 (Decode.env ps) + 1) ∧
      (Size.mul "N" "K").eval 0 (Decode.env ps) ≤ C * steps ps := by
  refine tight_split Decode _ steps (fun ps => par ps 0 * par ps 1 = 0) 7 (fun ps hps h0 => ?_)
    ⟨1000, by norm_num, fun ps hps h0 => ?_⟩
  · match ps, hps with
    | [N, K], _ =>
      have e1 : Decode.env [N, K] "N" = N := rfl
      have e2 : Decode.env [N, K] "K" = K := rfl
      simp only [par, List.getD_cons_zero, List.getD_cons_succ] at h0
      simp only [steps, par, List.getD_cons_zero, List.getD_cons_succ, h0, ↓reduceIte, Size.eval,
        e1, e2]
      exact ⟨le_rfl, trivial⟩
  · match ps, hps with
    | [N, K], _ =>
      have e1 : Decode.env [N, K] "N" = N := rfl
      have e2 : Decode.env [N, K] "K" = K := rfl
      simp only [par, List.getD_cons_zero, List.getD_cons_succ] at h0
      simp only [steps, par, List.getD_cons_zero, List.getD_cons_succ, h0, ↓reduceIte, Size.eval,
        e1, e2]
      have hr := relay_bounds Decode (p := prog) rfl (canon Decode 6 [N, K])
      rw [show Decode.outputs.length = 1 from rfl] at hr
      have h := steps_bounds N K
      have hN : 1 ≤ N := Nat.pos_of_ne_zero fun h => h0 (by simp [h])
      have hK : 1 ≤ K := Nat.pos_of_ne_zero fun h => h0 (by simp [h])
      have hsN : Nat.size N ≤ N * K := (size_le_self N).trans (Nat.le_mul_of_pos_right N hK)
      have hsK : Nat.size K ≤ N * K := (size_le_self K).trans (Nat.le_mul_of_pos_left K hN)
      have hM : M N K ≤ N * K := by simp only [M]; omega
      have hM' : N * K ≤ M N K := by simp only [M]; omega
      constructor <;> omega

end DecodeTM

/-- **`Decode` on column primitives**: `Θ(N K)` steps, `7` when `N K = 0`. -/
noncomputable def Decode.tm : Impl Decode where
  label := "tm"
  cost := .mul "N" "K"
  steps := DecodeTM.steps
  size := 6 * Fintype.card (Option ((relay Decode DecodeTM.prog).State ⊕
      Option ((DecodeTM.bitP false).State ⊕ (DecodeTM.bitP true).State))) * 3 ^ 6 *
    ComponentMachine.entryBits 6 (Fintype.card (Option ((relay Decode DecodeTM.prog).State ⊕
      Option ((DecodeTM.bitP false).State ⊕ (DecodeTM.bitP true).State))))
  shaped := Decode.shaped
  machine := ⟨_, DecodeTM.implements, by decide, le_of_eq (descLen_toComponent _)⟩
  tight := DecodeTM.tight

end SigabaNeo.Circuit.RingOps

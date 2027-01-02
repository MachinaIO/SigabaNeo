import SigabaNeoStd.Circuit.RingOps.Shapes
import SigabaNeoStd.Circuit.RingOps.Component
import SigabaNeoStd.Circuit.Ops.ArithBlocks
import SigabaNeoStd.Circuit.Ops.Const
import SigabaNeoStd.Circuit.Ops.Logic
import SigabaNeoStd.Machines.Prog.RegMacros
import SigabaNeoStd.Machines.ComponentMachine.BranchGate

/-!
# `EncBit` on column primitives

`EncBit⟨N, K⟩` writes the ring element `μ 2^{K−1}`: `N K` bits, all `0` but the first, which is
`μ` when `K ≥ 2` (for `K = 1` the modulus is `1` and every coefficient is `0`).

Eleven tapes: `0` `N`, `1` `K`, `2` the bit `μ`, then scratch. When `N = 0` or `K = 0` (a blank
parameter tape) there is nothing to write. Otherwise the first part writes `1^N` and `1^K`
(`unaryB`), then the word `0^{N K}` on tape `9` by a loop of `N` rounds of `K` appends, then sweeps
once per bit of that word (so that the time is `Θ((N K)²)` from below as well as from above: the
tape language writes a word of `N K` bits in `Θ((N K)²)` steps at best, since every primitive
sweeps every tape and lengthens a word by at most one bit). The tapes `0`, `1` and a blank scratch
tape are public in that part. The second part is oblivious: if `K ≥ 2` it replaces the first bit
by `μ` (a balanced branch), moves the word to tape `0` and clears the rest.
`Θ((N K)² + log N + log K)` steps.
-/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.Lattices SigabaNeo.Circuit.Ops.LogicTM SigabaNeo.Circuit.Ops.ArithTM
open SigabaNeo.ComponentMachines.BranchGate Cslib Turing

namespace EncBitTM

/-! ### The program -/

/-- A primitive that leaves the stores of this program alone (tape `10` is blank there). -/
def skip : Prog 11 := .prim (.clear 10)

def uN : Prog 11 := unaryB 0 3 4 6 5
def uK : Prog 11 := unaryB 1 3 4 7 5

/-- One round: append `K` zeros to tape `9`. -/
def outerBody : Prog 11 := .seq (.prim (.copy 8 7)) (.loop 8 (.prim (.snoc 9 false)))

/-- `0^{N K}` on tape `9`. -/
def build : Prog 11 := .loop 6 outerBody

/-- One sweep per bit of tape `9`. -/
def waste : Prog 11 := .seq (.prim (.copy 8 9)) (.loop 8 (.prim (.clear 10)))

def cleanA : Prog 11 := line (.clear 6) [.clear 7]

def work : Prog 11 := .seq uN (.seq uK (.seq build (.seq waste cleanA)))

def partA : Prog 11 := .ifBlank 0 skip (.ifBlank 1 skip work)

/-- The first bit becomes `μ`. -/
def setBit : Prog 11 := .seq (.prim (.tail 9)) (.ifBit 2 (.prim (.cons 9 true)) (.prim (.cons 9 false)))

def skip' : Prog 11 := .prim (.clear 8)

def finB : Prog 11 :=
  .seq (.prim (.copy 10 1)) (.seq (.prim (.tail 10)) (.seq (.ifBlank 9 skip' (.ifBlank 10 skip' setBit))
    (line (.copy 0 9) [.clear 1, .clear 2, .clear 9, .clear 10])))

def prog : Prog 11 := .seq partA finB

theorem wf : prog.WF := by
  simp [prog, partA, finB, work, uN, uK, build, outerBody, waste, cleanA, setBit, skip, skip', line,
    unaryB, unaryBody, Prog.WF, Prog.Preserves, Prim.writes]

theorem coinFree : prog.CoinFree := rfl

/-- The public tapes of the first part. -/
def P : Finset (Fin 11) := {0, 1, 3}

theorem obp_partA : ObP P partA := by
  refine .ifBlank _ (.prim' (by decide)) (.ifBlank _ (.prim' (by decide)) ?_)
  refine .seq (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide))
    (.seq (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide)) ?_)
  unfold build outerBody waste cleanA line
  obp_tac

theorem obp_finB : ObP ∅ finB := by
  refine .seq (.prim' (by decide)) (.seq (.prim' (by decide)) (.seq (.ifBlank _ (.prim' (by decide))
    (.ifBlank _ (.prim' (by decide)) (.seq (.prim' (by decide)) (.ifBitX 2 (.prim' (by decide))
      (.prim' (by decide)) (crossOK_of_obl (.prim _) (.prim _) rfl rfl rfl (by simp) (by simp)))))) ?_))
  exact obp_line _ _

/-! ### Correctness -/

abbrev S11 (a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : List Bool) : Tape.Store 11 :=
  ofList [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10]

theorem iterate_add (K : ℕ) : ∀ n d : ℕ, (fun x => x + K)^[n] d = d + n * K
  | 0, d => by simp
  | n + 1, d => by rw [Function.iterate_succ_apply', iterate_add K n d]; ring

theorem iterate_snoc (b : Bool) : ∀ (n : ℕ) (l : List Bool),
    (fun l => l ++ [b])^[n] l = l ++ List.replicate n b
  | 0, l => by simp
  | n + 1, l => by
    rw [Function.iterate_succ_apply', iterate_snoc b n l, List.replicate_succ', List.append_assoc]

theorem run_fill' (X : Tape.Store 11) :
    run (.loop 8 (.prim (.snoc 9 false))) X =
      Function.update (Function.update X 8 []) 9 (X 9 ++ List.replicate (X 8).length false) := by
  rw [run_loop_one 8 9 _ (fun l => l ++ [false]) (by decide) (fun s => rfl), iterate_snoc]

theorem iterate_const_nil : ∀ n : ℕ, (fun _ : List Bool => ([] : List Bool))^[n] [] = []
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply']

theorem run_clears (X : Tape.Store 11) (h : X 10 = []) :
    run (.loop 8 (.prim (.clear 10))) X = Function.update X 8 [] := by
  rw [run_loop_one 8 10 _ (fun _ => []) (by decide) (fun s => rfl), h, iterate_const_nil]
  funext t
  by_cases ht : t = 10
  · subst ht; simp [h]
  · simp [Function.update_apply, ht]

/-- The stores of the build loop. -/
def G (A0 A1 A2 : List Bool) (K : ℕ) (d : ℕ) : Tape.Store 11 :=
  S11 A0 A1 A2 [] [] [] [] (List.replicate K true) [] (List.replicate d false) []

theorem step_build (A0 A1 A2 : List Bool) (K d : ℕ) (w : List Bool) :
    run outerBody (Function.update (G A0 A1 A2 K d) 6 w) =
      Function.update (G A0 A1 A2 K (d + K)) 6 w := by
  rw [outerBody, run_seq, run_prim, run_fill']
  funext t
  fin_cases t <;> simp [G, Prim.apply, ofList]

theorem run_build (A0 A1 A2 : List Bool) (N K : ℕ) :
    run build (S11 A0 A1 A2 [] [] [] (List.replicate N true) (List.replicate K true) [] [] []) =
      G A0 A1 A2 K (N * K) := by
  have e : S11 A0 A1 A2 [] [] [] (List.replicate N true) (List.replicate K true) [] [] [] =
      Function.update (G A0 A1 A2 K 0) 6 (List.replicate N true) := by
    funext t; fin_cases t <;> simp [G, ofList]
  rw [e, build, run_loop_iter 6 outerBody (G A0 A1 A2 K) (fun d => d + K) (fun _ => True)
    (fun a w _ => step_build A0 A1 A2 K a w) (fun _ _ => trivial) _ 0 trivial, iterate_add]
  funext t; fin_cases t <;> simp [G, ofList]

theorem run_uN (A0 A1 A2 : List Bool) :
    run uN (S11 A0 A1 A2 [] [] [] [] [] [] [] []) =
      S11 A0 A1 A2 [] [] [] (List.replicate (bitsVal A0) true) [] [] [] [] := by
  rw [uN, run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl]
  funext t; fin_cases t <;> simp [ofList]

theorem run_uK (A0 A1 A2 A6 : List Bool) :
    run uK (S11 A0 A1 A2 [] [] [] A6 [] [] [] []) =
      S11 A0 A1 A2 [] [] [] A6 (List.replicate (bitsVal A1) true) [] [] [] := by
  rw [uK, run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl]
  funext t; fin_cases t <;> simp [ofList]

theorem run_waste (A0 A1 A2 A7 A9 : List Bool) :
    run waste (S11 A0 A1 A2 [] [] [] [] A7 [] A9 []) = S11 A0 A1 A2 [] [] [] [] A7 [] A9 [] := by
  rw [waste, run_seq, run_prim, run_clears _ (by simp [Prim.apply, ofList])]
  funext t; fin_cases t <;> simp [Prim.apply, ofList]

/-- The store after the first part. -/
theorem run_work (A0 A1 A2 : List Bool) :
    run work (S11 A0 A1 A2 [] [] [] [] [] [] [] []) =
      S11 A0 A1 A2 [] [] [] [] [] [] (List.replicate (bitsVal A0 * bitsVal A1) false) [] := by
  rw [work, run_seq, run_uN, run_seq, run_uK, run_seq, run_build, run_seq, G, run_waste]
  funext t; fin_cases t <;> simp [cleanA, line, run_prim, Prim.apply, ofList]

theorem run_partA_N0 (A1 A2 : List Bool) :
    run partA (S11 [] A1 A2 [] [] [] [] [] [] [] []) = S11 [] A1 A2 [] [] [] [] [] [] [] [] := by
  funext t; fin_cases t <;> simp [partA, skip, run_ifBlank, run_prim, Prim.apply, ofList]

theorem run_partA_K0 (A0 A2 : List Bool) :
    run partA (S11 A0 [] A2 [] [] [] [] [] [] [] []) = S11 A0 [] A2 [] [] [] [] [] [] [] [] := by
  by_cases h : A0 = []
  · subst h; exact run_partA_N0 _ _
  · funext t; fin_cases t <;> simp [partA, skip, run_ifBlank, run_prim, Prim.apply, ofList, h]

theorem run_partA (u x : Bool) (us xs A2 : List Bool) :
    run partA (S11 (u :: us) (x :: xs) A2 [] [] [] [] [] [] [] []) =
      S11 (u :: us) (x :: xs) A2 [] [] [] [] [] []
        (List.replicate (bitsVal (u :: us) * bitsVal (x :: xs)) false) [] := by
  rw [← run_work]
  simp [partA, run_ifBlank, ofList]

theorem run_finB_nil (A0 A1 A2 : List Bool) :
    run finB (S11 A0 A1 A2 [] [] [] [] [] [] [] []) = ofList [[]] := by
  funext t; fin_cases t <;> simp [finB, skip', line, run_ifBlank, run_prim, Prim.apply, ofList]

theorem run_finB_one (A0 : List Bool) (x : Bool) (A2 : List Bool) (b : Bool) (z : List Bool) :
    run finB (S11 A0 [x] A2 [] [] [] [] [] [] (b :: z) []) = ofList [b :: z] := by
  funext t; fin_cases t <;> simp [finB, skip', line, run_ifBlank, run_prim, Prim.apply, ofList]

theorem run_finB_two (A0 : List Bool) (x y : Bool) (xs : List Bool) (m b : Bool) (z : List Bool) :
    run finB (S11 A0 (x :: y :: xs) [m] [] [] [] [] [] [] (b :: z) []) = ofList [m :: z] := by
  funext t
  cases m <;> fin_cases t <;> simp [finB, skip', setBit, line, run_ifBlank, run_ifBit, run_prim,
    Prim.apply, ofList, hd]

/-! ### Inputs and outputs -/

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : EncBit.Admissible ps xs) :
    ∃ N K c, ps = [N, K] ∧ xs = [[c]] ∧ c < 2 := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [N, K], [cc], _, _ =>
    simp only [EncBit, pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq, Size.eval] at hsh
    obtain ⟨hc, hc'⟩ := hsh
    match cc, hc with
    | [c], _ => exact ⟨N, K, c, rfl, rfl, by simpa using hc'⟩

theorem inputStore_eq (N K c : ℕ) :
    EncBit.inputStore 11 [N, K] [[c]] =
      S11 (Component.bitsBE (Nat.size N) N) (Component.bitsBE (Nat.size K) K) (Component.bitsBE 1 c) [] [] [] [] [] [] []
        [] := by
  funext i
  fin_cases i <;> simp [Component.inputStore, Component.words, EncBit, pt, Size.eval, Component.env, List.lookup]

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

/-- The coefficients of a constant. -/
theorem rcoefs_const (n K : ℕ) (r : ZMod (modQ K)) :
    rcoefs (n + 1) K (algebraMap (ZMod (modQ K)) (RR (n + 1) K) r) =
      (r.val % 2 ^ K) :: List.replicate n 0 := by
  rw [rcoefs, List.ofFn_succ]
  simp only [Cslib.Negacyclic.coeffs_algebraMap, Fin.val_zero, ite_true, Fin.val_succ,
    Nat.add_one_ne_zero, ite_false, ZMod.val_zero, Nat.zero_mod, List.ofFn_const]

/-- The meaning as the coefficients of a constant. -/
theorem meaning_eq (N K c : ℕ) :
    EncBit.meaning [N, K] [[c]] [] =
      [rcoefs N K (algebraMap (ZMod (modQ K)) (RR N K)
        (if c = 0 then 0 else (2 : ZMod (modQ K)) ^ (K - 1)))] := by
  show [rcoefs N K (if c = 0 then 0 else algebraMap (ZMod (modQ K)) (RR N K) (2 ^ (K - 1)))] = _
  split_ifs <;> simp

theorem outputStore0_eq (N K : ℕ) (W : List ℕ) :
    EncBit.outputStore0 11 [N, K] [W] = ofList [W.flatMap (Component.bitsBE K)] := by
  funext i
  fin_cases i <;> simp [Component.outputStore0, Component.words, EncBit, pt, Size.eval, Component.env, List.lookup]

theorem outputStore_eq (N K : ℕ) (W : List ℕ) :
    EncBit.outputStore 11 [N, K] [W] = ofList [[], [], W.flatMap (Component.bitsBE K)] := by
  funext i
  fin_cases i <;> simp [Component.outputStore, Component.words, EncBit, pt, Size.eval, Component.env, List.lookup]

theorem bitsVal_replicate_false (n : ℕ) : bitsVal (List.replicate n false) = 0 := by
  simpa using SigabaNeo.Circuit.Ops.ConstTM.bitsVal_replicate_false_append n []

theorem bitsBE_top (k : ℕ) (m : Bool) :
    Component.bitsBE (k + 2) (if m then 2 ^ (k + 1) else 0) = m :: List.replicate (k + 1) false := by
  refine (eq_bitsBE (by simp) ?_).symm
  rw [bitsVal, bitsVal_replicate_false, List.length_replicate]
  cases m <;> simp

theorem val_top (k : ℕ) : ((2 : ZMod (modQ (k + 2))) ^ (k + 1)).val = 2 ^ (k + 1) := by
  have e : (2 : ZMod (modQ (k + 2))) ^ (k + 1) = ((2 ^ (k + 1) : ℕ) : ZMod (modQ (k + 2))) := by
    push_cast; rfl
  rw [e, ZMod.val_natCast, Nat.mod_eq_of_lt]
  have : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (by omega) 2
  simp only [modQ, pow_succ] at this ⊢
  omega

theorem exists_cons {n : ℕ} (hn : 0 < n) : ∃ u us, Component.bitsBE (Nat.size n) n = u :: us := by
  have h : 1 ≤ (Component.bitsBE (Nat.size n) n).length := by
    rw [Component.length_bitsBE]; exact Nat.size_pos.mpr hn
  match Component.bitsBE (Nat.size n) n, h with
  | u :: us, _ => exact ⟨u, us, rfl⟩

theorem flatMap_bitsBE_zero (l : List ℕ) : l.flatMap (Component.bitsBE 0) = [] := by
  induction l <;> simp_all [Component.bitsBE]

theorem val_modQ_one (r : ZMod (modQ 1)) : r.val = 0 := by
  have : NeZero (modQ 1) := ⟨by simp [modQ]⟩
  have := ZMod.val_lt r
  simp only [modQ] at this
  omega

theorem bitsVal_param (n : ℕ) : bitsVal (Component.bitsBE (Nat.size n) n) = n := bitsVal_bitsBE_size n

theorem run_prog (N K c : ℕ) (hc : c < 2) :
    run prog (EncBit.inputStore 11 [N, K] [[c]]) =
      EncBit.outputStore0 11 [N, K] (EncBit.meaning [N, K] [[c]] []) := by
  rw [inputStore_eq, meaning_eq, outputStore0_eq, prog, run_seq]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · subst hN
    rw [show Component.bitsBE (Nat.size 0) 0 = [] from rfl, run_partA_N0, run_finB_nil]
    simp [rcoefs]
  rcases Nat.eq_zero_or_pos K with hK | hK
  · subst hK
    rw [show Component.bitsBE (Nat.size 0) 0 = [] from rfl, run_partA_K0, run_finB_nil,
      flatMap_bitsBE_zero]
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, by omega⟩
  obtain ⟨u, us, hu⟩ := exists_cons hN
  obtain ⟨x, xs, hx⟩ := exists_cons hK
  have hvN := bitsVal_param (n + 1)
  have hvK := bitsVal_param K
  rw [hu] at hvN ⊢
  rw [hx] at hvK ⊢
  rw [bitsBE_one hc, run_partA, hvN, hvK, rcoefs_const, List.flatMap_cons, flatMap_zeros]
  obtain ⟨z, hz⟩ : ∃ z, List.replicate ((n + 1) * K) false = false :: z :=
    ⟨List.replicate ((n + 1) * K - 1) false, by
      rw [← List.replicate_succ]; congr 1; have := Nat.mul_le_mul_right K (show 1 ≤ n + 1 by omega)
      omega⟩
  rcases Nat.lt_or_ge K 2 with hK2 | hK2
  · obtain rfl : K = 1 := by omega
    have hxs : xs = [] := by
      rw [show Component.bitsBE (Nat.size 1) 1 = [true] from rfl] at hx
      injection hx with _ h; exact h.symm
    subst hxs
    rw [hz, run_finB_one, ← hz, val_modQ_one, Nat.zero_mod]
    simp [Component.bitsBE]
    rw [List.replicate_succ]
  · obtain ⟨k, rfl⟩ : ∃ k, K = k + 2 := ⟨K - 2, by omega⟩
    obtain ⟨y, ys, rfl⟩ : ∃ y ys, xs = y :: ys := by
      have h2 : 2 ≤ (x :: xs).length := by
        rw [← hx, Component.length_bitsBE]; exact Nat.lt_size.mpr (by omega)
      match xs, h2 with
      | y :: ys, _ => exact ⟨y, ys, rfl⟩
    rw [hz, run_finB_two]
    have hv : (if c = 0 then (0 : ZMod (modQ (k + 2))) else 2 ^ (k + 2 - 1)).val % 2 ^ (k + 2) =
        if (c != 0) then 2 ^ (k + 1) else 0 := by
      by_cases h0 : c = 0
      · simp [h0]
      · have : (c != 0) = true := by simpa using h0
        rw [if_neg h0, this, if_pos rfl, show k + 2 - 1 = k + 1 by omega, val_top,
          Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by norm_num) (by omega))]
    rw [hv, bitsBE_top]
    have hz' : z = List.replicate ((n + 1) * (k + 2) - 1) false := by
      have := congrArg List.tail hz; simpa using this.symm
    congr 1
    simp only [List.cons_append, List.cons.injEq, true_and, hz', ← List.replicate_add]
    refine ⟨?_, trivial⟩
    congr 1
    rw [Nat.add_mul, Nat.one_mul]
    omega

/-! ### Running time -/

open SigabaNeo.Circuit.Ops.ConstTM in
/-- A loop of one primitive lengthens the words by at most one bit per round. -/
theorem maxLe_loop_prim {k : ℕ} (i : Fin k) (p : Prim k) (s : Tape.Store k) :
    MaxLe (maxLen s + (s i).length) (.loop i (.prim p)) s := by
  have hit : ∀ j, maxLen ((roundStep i (.prim p))^[j] s) ≤ maxLen s + j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', roundStep, run_prim]
      have h1 := Prim.maxLen_apply p _ ((maxLen_tailAt i _).trans ih)
      have h2 := grow_le p
      omega
  intro j hj
  exact ⟨(hit j).trans (by omega), ((maxLen_tailAt i _).trans (hit j)).trans (by omega)⟩

open SigabaNeo.Circuit.Ops.ConstTM in
theorem maxLe_outerBody (X : Tape.Store 11) {B : ℕ} (hX : maxLen X ≤ B) :
    MaxLe (2 * B) outerBody X := by
  have hY : maxLen (Prim.apply (.copy 8 7) X) ≤ B := Prim.maxLen_apply _ X hX
  have h8 : (Prim.apply (.copy 8 7) X 8).length ≤ B := (length_le_maxLen _ 8).trans hY
  refine ⟨hX.trans (by omega), ?_⟩
  rw [run_prim]
  exact maxLe_mono (by omega) (maxLe_loop_prim 8 (.snoc 9 false) _)

/-- A bound on every word along the run. -/
def L (N K : ℕ) : ℕ := Nat.size N + Nat.size K + 1 + N + K + N * K

/-- The bound used for every sweep. -/
def Mb (N K : ℕ) : ℕ := 2 * L N K + 2

theorem maxLen_S11_le {a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10 : List Bool} {B : ℕ}
    (h : ∀ x ∈ [a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10], x.length ≤ B) :
    maxLen (S11 a0 a1 a2 a3 a4 a5 a6 a7 a8 a9 a10) ≤ B := maxLen_ofList_le h

section Time

variable (N K : ℕ) (m : Bool)

abbrev Nb : List Bool := Component.bitsBE (Nat.size N) N
abbrev Kb : List Bool := Component.bitsBE (Nat.size K) K

def S0 : Tape.Store 11 := S11 (Nb N) (Kb K) [m] [] [] [] [] [] [] [] []
def S1 : Tape.Store 11 := S11 (Nb N) (Kb K) [m] [] [] [] (List.replicate N true) [] [] [] []
def S2 : Tape.Store 11 :=
  S11 (Nb N) (Kb K) [m] [] [] [] (List.replicate N true) (List.replicate K true) [] [] []
def S3 : Tape.Store 11 := G (Nb N) (Kb K) [m] K (N * K)

theorem run_S0 : run uN (S0 N K m) = S1 N K m := by
  rw [S0, run_uN, bitsVal_param]; rfl

theorem run_S1 : run uK (S1 N K m) = S2 N K m := by
  rw [S1, run_uK, bitsVal_param]; rfl

theorem run_S2 : run build (S2 N K m) = S3 N K m := run_build _ _ _ N K

theorem run_S3 : run waste (S3 N K m) = S3 N K m := by
  rw [S3, G, run_waste]

theorem len_le : Nat.size N ≤ L N K ∧ Nat.size K ≤ L N K ∧ N ≤ L N K ∧ K ≤ L N K ∧
    N * K ≤ L N K ∧ 1 ≤ L N K := by
  simp only [L]; omega

theorem maxLen_S0 : maxLen (S0 N K m) ≤ L N K := by
  obtain ⟨h1, h2, -, -, -, h6⟩ := len_le N K
  exact maxLen_S11_le (by simp [Component.length_bitsBE]; omega)

theorem maxLen_S1 : maxLen (S1 N K m) ≤ L N K := by
  obtain ⟨h1, h2, h3, -, -, h6⟩ := len_le N K
  exact maxLen_S11_le (by simp [Component.length_bitsBE]; omega)

theorem maxLen_S2 : maxLen (S2 N K m) ≤ L N K := by
  obtain ⟨h1, h2, h3, h4, -, h6⟩ := len_le N K
  exact maxLen_S11_le (by simp [Component.length_bitsBE]; omega)

theorem maxLen_G (d : ℕ) (hd : d ≤ N * K) (w : List Bool) (hw : w.length ≤ N) :
    maxLen (Function.update (G (Nb N) (Kb K) [m] K d) 6 w) ≤ L N K := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := len_le N K
  refine maxLen_update_le _ _ _ (maxLen_S11_le (by simp [Component.length_bitsBE]; omega)) (by omega)

theorem maxLen_S3 : maxLen (S3 N K m) ≤ L N K := by
  have := maxLen_G N K m (N * K) le_rfl [] (by simp)
  rwa [show Function.update (G (Nb N) (Kb K) [m] K (N * K)) 6 [] = S3 N K m by
    funext t; fin_cases t <;> simp [S3, G, ofList]] at this

theorem S2_eq : S2 N K m = Function.update (G (Nb N) (Kb K) [m] K 0) 6 (List.replicate N true) := by
  funext t; fin_cases t <;> simp [S2, G, ofList]

open SigabaNeo.Circuit.Ops.ConstTM in
theorem iter_build (j : ℕ) :
    (roundStep 6 outerBody)^[j] (S2 N K m) =
      Function.update (G (Nb N) (Kb K) [m] K (j * K)) 6 ((List.replicate N true).drop j) := by
  rw [S2_eq]
  obtain ⟨-, h⟩ := iter_loop 6 outerBody (G (Nb N) (Kb K) [m] K) (fun d => d + K) (fun _ => True)
    (fun a w _ => step_build _ _ _ K a w) (fun _ _ => trivial) (List.replicate N true) 0 trivial j
  rw [h, iterate_add]; simp

open SigabaNeo.Circuit.Ops.ConstTM in
theorem maxLe_build : MaxLe (Mb N K) build (S2 N K m) := by
  refine maxLe_mono (show 2 * L N K ≤ Mb N K by simp only [Mb]; omega)
    (maxLe_loop (M := L N K) 6 outerBody _ (fun X hX => maxLe_outerBody X hX) (by omega)
      fun j hj => ?_)
  rw [iter_build]
  have hj' : j < N := by simpa [S2, ofList] using hj
  replace hj := hj'
  exact maxLen_G N K m _ (Nat.mul_le_mul_right K hj.le) _ (by simp)

theorem cnt_outerBody (M : ℕ) (X : Tape.Store 11) (h7 : X 7 = List.replicate K true) (hK : 0 < K) :
    ComponentMachines.cnt M outerBody X = (2 * M + 3) + (1 + K * (2 * M + 4 + (2 * (M + 1) + 3))) := by
  have e : (Prim.apply (.copy 8 7) X) 8 = List.replicate K true := by simp [Prim.apply, h7]
  show (2 * (M + 0) + 3) + ComponentMachines.cnt M (.loop 8 _) (run (.prim _) X) = _
  rw [cnt_loop_const M 8 _ _ (R := 2 * (M + 1) + 3) (fun _ _ => rfl), run_prim, e]
  have : List.replicate K true ≠ [] := by simp; omega
  simp [this]

theorem cnt_build (M : ℕ) (hK : 0 < K) :
    ComponentMachines.cnt M build (S2 N K m) = 1 + (if N = 0 then 1 else
      N * (2 * M + 4 + ((2 * M + 3) + (1 + K * (2 * M + 4 + (2 * (M + 1) + 3)))))) := by
  rw [build, cnt_loop_const M 6 _ _ (fun j _ => cnt_outerBody K M _ (by
    rw [iter_build]; simp [tailAt, G, ofList]) hK)]
  simp [S2, ofList]

theorem cnt_waste (M : ℕ) :
    ComponentMachines.cnt M waste (S3 N K m) = (2 * M + 3) +
      (1 + if N * K = 0 then 1 else N * K * (2 * M + 4 + (2 * M + 3))) := by
  show (2 * (M + 0) + 3) + ComponentMachines.cnt M (.loop 8 _) (run (.prim _) _) = _
  rw [cnt_loop_const M 8 _ _ (R := 2 * M + 3) (fun _ _ => rfl), run_prim]
  have e : (Prim.apply (.copy 8 9) (S3 N K m)) 8 = List.replicate (N * K) false := by
    simp [Prim.apply, S3, G, ofList]
  rw [e]
  simp

theorem waste_lower : N * K * (N * K) ≤ exactTime waste (S3 N K m) := by
  have hg := maxGe_of_preserves (c := 9) waste rfl (by simp [waste, Prog.Preserves, Prim.writes])
    (S3 N K m)
  rw [show (S3 N K m 9).length = N * K by simp [S3, G, ofList]] at hg
  have := cnt_le_exactTime _ _ hg
  rw [cnt_waste] at this
  split_ifs at this with h
  · rw [h]; simp
  · nlinarith

theorem time_work (hN : 0 < N) (hK : 0 < K) :
    exactTime work (S0 N K m) ≤ 4000 * (Mb N K + 1) * (Mb N K + 1) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := len_le N K
  have eW : exactTime work (S0 N K m) = exactTime uN (S0 N K m) + (exactTime uK (S1 N K m) +
      (exactTime build (S2 N K m) + (exactTime waste (S3 N K m) +
        exactTime cleanA (S3 N K m)))) := by
    rw [work, exactTime_seq, run_S0, exactTime_seq, run_S1, exactTime_seq, run_S2, exactTime_seq,
      run_S3]
  have hM : L N K ≤ Mb N K := by simp only [Mb]; omega
  -- `unaryB` of `N`
  have t1 : exactTime uN (S0 N K m) ≤ 20 * (Nat.size N + N + 1) * (Mb N K + 1) := by
    have h := exactTime_le_cnt _ _ (maxLe_unaryB (src := 0) (rem := 3) (cnt := 4) (dst := 6)
      (tmp := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (S0 N K m) rfl rfl rfl rfl (M := Mb N K)
      ((maxLen_S0 N K m).trans hM) (by simp [S0, ofList, bitsVal_param]; omega))
    have h' := cnt_unaryB_le (src := 0) (rem := 3) (cnt := 4) (dst := 6) (tmp := 5) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (S0 N K m) rfl rfl rfl rfl (Mb N K)
    simp only [S0, ofList, Fin.val_zero, List.getD_cons_zero, Component.length_bitsBE,
      bitsVal_param] at h'
    exact h.trans h'
  have t2 : exactTime uK (S1 N K m) ≤ 20 * (Nat.size K + K + 1) * (Mb N K + 1) := by
    have h := exactTime_le_cnt _ _ (maxLe_unaryB (src := 1) (rem := 3) (cnt := 4) (dst := 7)
      (tmp := 5) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (S1 N K m) rfl rfl rfl rfl (M := Mb N K)
      ((maxLen_S1 N K m).trans hM) (by simp [S1, ofList, bitsVal_param]; omega))
    have h' := cnt_unaryB_le (src := 1) (rem := 3) (cnt := 4) (dst := 7) (tmp := 5) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (S1 N K m) rfl rfl rfl rfl (Mb N K)
    simp only [S1, ofList, Fin.val_one, List.getD_cons_succ, List.getD_cons_zero,
      Component.length_bitsBE, bitsVal_param] at h'
    exact h.trans h'
  have t3 : exactTime build (S2 N K m) ≤ 1 + N * (2 * Mb N K + 4 + ((2 * Mb N K + 3) +
      (1 + K * (2 * Mb N K + 4 + (2 * (Mb N K + 1) + 3))))) := by
    have := exactTime_le_cnt _ _ (maxLe_build N K m)
    rw [cnt_build N K m _ hK, if_neg (by omega)] at this
    exact this
  have t4 : exactTime waste (S3 N K m) ≤ (2 * Mb N K + 3) +
      (1 + (N * K * (2 * Mb N K + 4 + (2 * Mb N K + 3)) + 1)) := by
    have := exactTime_le_cnt _ _ (maxLe_of_noGrow waste rfl _ ((maxLen_S3 N K m).trans hM))
    rw [cnt_waste] at this
    split_ifs at this <;> omega
  have t5 : exactTime cleanA (S3 N K m) ≤ 2 * (2 * Mb N K + 3) := by
    have := exactTime_le_cnt _ _ (maxLe_of_noGrow cleanA rfl _ ((maxLen_S3 N K m).trans hM))
    have hc : ComponentMachines.cnt (Mb N K) cleanA (S3 N K m) = 2 * (2 * Mb N K + 3) := by
      simp only [cleanA, line, ComponentMachines.cnt, Prim.pad]; ring
    omega
  rw [eW]
  have a1 : Nat.size N + N + 1 ≤ Mb N K + 1 := by simp only [Mb]; omega
  have a2 : Nat.size K + K + 1 ≤ Mb N K + 1 := by simp only [Mb]; omega
  have a3 : N ≤ Mb N K := by simp only [Mb]; omega
  have a4 : K ≤ Mb N K := by simp only [Mb]; omega
  have a5 : N * K ≤ Mb N K := by simp only [Mb]; omega
  have b1 := Nat.mul_le_mul_right (Mb N K + 1) (Nat.mul_le_mul_left 20 a1)
  have b2 := Nat.mul_le_mul_right (Mb N K + 1) (Nat.mul_le_mul_left 20 a2)
  have b3 : N * (K * (2 * Mb N K + 4 + (2 * (Mb N K + 1) + 3))) ≤
      Mb N K * (2 * Mb N K + 4 + (2 * (Mb N K + 1) + 3)) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ a5
  have b4 : N * K * (2 * Mb N K + 4 + (2 * Mb N K + 3)) ≤
      Mb N K * (2 * Mb N K + 4 + (2 * Mb N K + 3)) :=
    Nat.mul_le_mul_right _ a5
  have b5 : N * (2 * Mb N K + 4 + ((2 * Mb N K + 3) + 1)) ≤
      Mb N K * (2 * Mb N K + 4 + ((2 * Mb N K + 3) + 1)) :=
    Nat.mul_le_mul_right _ a3
  have e3 : N * (2 * Mb N K + 4 + ((2 * Mb N K + 3) + (1 + K * (2 * Mb N K + 4 +
      (2 * (Mb N K + 1) + 3))))) = N * (2 * Mb N K + 4 + ((2 * Mb N K + 3) + 1)) +
      N * (K * (2 * Mb N K + 4 + (2 * (Mb N K + 1) + 3))) := by ring
  rw [e3] at t3
  nlinarith

theorem S0_eq (hN : 0 < N) (hK : 0 < K) : ∃ u us x xs, Nb N = u :: us ∧ Kb K = x :: xs :=
  let ⟨u, us, hu⟩ := exists_cons hN
  let ⟨x, xs, hx⟩ := exists_cons hK
  ⟨u, us, x, xs, hu, hx⟩

theorem prog_bounds (hN : 0 < N) (hK : 0 < K) :
    N * K * (N * K) ≤ exactTime prog (S0 N K m) ∧
      exactTime prog (S0 N K m) ≤ 5000 * (Mb N K + 1) * (Mb N K + 1) := by
  obtain ⟨u, us, x, xs, hu, hx⟩ := S0_eq N K hN hK
  have ePA : exactTime partA (S0 N K m) = 1 + (1 + exactTime work (S0 N K m)) := by
    simp [partA, exactTime_ifBlank, S0, ofList, hu, hx]
  have rPA : run partA (S0 N K m) = run work (S0 N K m) := by
    simp [partA, run_ifBlank, S0, ofList, hu, hx]
  have eP : exactTime prog (S0 N K m) = exactTime partA (S0 N K m) +
      exactTime finB (run partA (S0 N K m)) := by rw [prog, exactTime_seq]
  have hR : maxLen (run work (S0 N K m)) ≤ Mb N K := by
    obtain ⟨h1, h2, h3, h4, h5, h6⟩ := len_le N K
    rw [S0, run_work, bitsVal_param, bitsVal_param]
    exact maxLen_S11_le (by simp [Component.length_bitsBE, Mb]; omega)
  have tB : exactTime finB (run work (S0 N K m)) ≤ 40 * Mb N K + 100 := by
    refine (exactTime_le_timeBound finB rfl _ _ hR).trans ?_
    simp [finB, skip', setBit, line, timeBound, lenBound, Prim.pad, Prim.grow]
    omega
  constructor
  · have eW : exactTime work (S0 N K m) = exactTime uN (S0 N K m) + (exactTime uK (S1 N K m) +
        (exactTime build (S2 N K m) + (exactTime waste (S3 N K m) +
          exactTime cleanA (S3 N K m)))) := by
      rw [work, exactTime_seq, run_S0, exactTime_seq, run_S1, exactTime_seq, run_S2, exactTime_seq,
        run_S3]
    have := waste_lower N K m
    omega
  · have := time_work N K m hN hK
    rw [eP, ePA, rPA]
    nlinarith

theorem canon_eq : canon EncBit 11 [N, K] = S0 N K false := by
  rw [canon, show EncBit.zeroInputs [N, K] = [[0]] by
    simp [Component.zeroInputs, EncBit, pt, Component.env, Size.eval], inputStore_eq]
  rfl

end Time

/-! ### The gated machine -/

/-- Clear the tape of `μ`. -/
def triv : Prog 1 := .prim (.clear 0)

def e2 : Fin 1 ↪ Fin 11 := ⟨fun _ => 2, fun _ _ _ => Subsingleton.elim _ _⟩

theorem e2_0 : e2 0 = 2 := rfl

noncomputable def tm1 : MultiTapeTM 11 Bool (Option ((relay EncBit prog).State ⊕ triv.State)) :=
  MultiTapeTM.branch 1 (detP (relay EncBit prog)) ((detP triv).extendTapes e2)

noncomputable def tm : MultiTapeTM 11 Bool
    (Option (Option ((relay EncBit prog).State ⊕ triv.State) ⊕ triv.State)) :=
  MultiTapeTM.branch 0 tm1 ((detP triv).extendTapes e2)

noncomputable def steps (ps : List ℕ) : ℕ :=
  if par ps 0 = 0 then 5 + 1 else if par ps 1 = 0 then 5 + 1 + 1
  else exactTime (relay EncBit prog) (canon EncBit 11 ps) + 1 + 1

theorem exactTime_triv (s : Tape.Store 11) (h : (s 2).length = 1) :
    exactTime triv (fun j => s (e2 j)) = 5 := by
  have hm : maxLen (fun j => s (e2 j)) = 1 := by
    refine le_antisymm ((maxLen_le_iff _ _).mpr fun j => by show (s 2).length ≤ 1; omega) ?_
    have := length_le_maxLen (fun j => s (e2 j)) 0
    rw [show s (e2 0) = s 2 from rfl, h] at this
    exact this
  simp [triv, exactTime, hm, Prim.pad]

theorem implements : (toComponent (MultiTapePTM.ofDeterministic tm : PM 11 _)).Implements EncBit steps := by
  refine implements_det tm EncBit steps (fun _ => rfl) fun ps xs hx => ?_
  obtain ⟨N, K, c, rfl, rfl, hc⟩ := admissible hx
  have hs := inputStore_eq N K c
  have h2 : (EncBit.inputStore 11 [N, K] [[c]] 2).length = 1 := by rw [hs]; simp [ofList]
  have hzero : N * K = 0 → ∀ i : Fin 11, [N, K].length ≤ i.val →
      place e2 (EncBit.inputStore 11 [N, K] [[c]])
        (run triv (fun j => EncBit.inputStore 11 [N, K] [[c]] (e2 j))) i =
      EncBit.outputStore 11 [N, K] (EncBit.meaning [N, K] [[c]] []) i := by
    intro h0 i hi
    rw [meaning_eq, outputStore_eq]
    have hW : (rcoefs N K (algebraMap (ZMod (modQ K)) (RR N K)
        (if c = 0 then 0 else (2 : ZMod (modQ K)) ^ (K - 1)))).flatMap (Component.bitsBE K) = [] := by
      rcases Nat.mul_eq_zero.mp h0 with h | h
      · subst h; simp [rcoefs]
      · subst h; exact flatMap_bitsBE_zero _
    rw [hW]
    by_cases hi2 : i = 2
    · subst hi2
      rw [← e2_0, place_apply_embed]
      simp [triv, run_prim, Prim.apply, ofList, e2_0]
    · have hn : i ∉ Set.range e2 := by rintro ⟨j, rfl⟩; exact hi2 rfl
      rw [place_apply_of_not_mem _ _ _ hn, hs]
      rcases i with ⟨i, hi11⟩
      simp only [List.length_cons, List.length_nil] at hi
      have : i ≠ 2 := fun h => hi2 (Fin.ext h)
      interval_cases i <;> simp_all [ofList]
  rcases Nat.eq_zero_or_pos N with hN | hN
  · have h0 : EncBit.inputStore 11 [N, K] [[c]] 0 = [] := by rw [hs]; subst hN; rfl
    refine ⟨_, ?_, hzero (by simp [hN])⟩
    rw [show steps [N, K] = 5 + 1 by simp [steps, par, hN], ← exactTime_triv _ h2]
    exact detRun_branch_eq h0 (detRun_progE e2 triv trivial rfl _)
  have h0 : EncBit.inputStore 11 [N, K] [[c]] 0 ≠ [] := by
    rw [hs]; obtain ⟨u, us, hu⟩ := exists_cons hN; simp [ofList, hu]
  rcases Nat.eq_zero_or_pos K with hK | hK
  · have h1 : EncBit.inputStore 11 [N, K] [[c]] 1 = [] := by rw [hs]; subst hK; rfl
    refine ⟨_, ?_, hzero (by simp [hK])⟩
    rw [show steps [N, K] = 5 + 1 + 1 by simp [steps, par, hK, show N ≠ 0 by omega],
      ← exactTime_triv _ h2]
    exact detRun_branch_ne h0 (detRun_branch_eq h1 (detRun_progE e2 triv trivial rfl _))
  have h1 : EncBit.inputStore 11 [N, K] [[c]] 1 ≠ [] := by
    rw [hs]; obtain ⟨u, us, hu⟩ := exists_cons hK; simp [ofList, hu]
  refine ⟨run (relay EncBit prog) (EncBit.inputStore 11 [N, K] [[c]]), ?_, fun i hi => ?_⟩
  · rw [show steps [N, K] = exactTime (relay EncBit prog) (canon EncBit 11 [N, K]) + 1 + 1 by
      simp [steps, par, show N ≠ 0 by omega, show K ≠ 0 by omega]]
    have hP : ∀ i ∈ P, ParamOrBlank EncBit i.val := by
      intro i hi
      simp only [P, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl | rfl <;> simp [ParamOrBlank, EncBit]
    obtain ⟨ht, hl⟩ := ObP.agree_seq obp_partA obp_finB (Finset.empty_subset _)
      (agree_canon EncBit hP hx)
    exact detRun_branch_ne h0 (detRun_branch_ne h1 (detRun_relay' EncBit prog wf coinFree ht hl))
  · exact run_relay_agree EncBit (by decide) prog rfl _ _ (run_prog N K c hc) i hi

theorem tight : ∃ C, 0 < C ∧ ∀ ps, ps.length = EncBit.params.length →
    steps ps ≤ C * ((Size.mul (.mul "N" "K") (.mul "N" "K")).eval 0 (EncBit.env ps) + 1) ∧
      (Size.mul (.mul "N" "K") (.mul "N" "K")).eval 0 (EncBit.env ps) ≤ C * steps ps := by
  refine tight_split EncBit _ steps (fun ps => par ps 0 * par ps 1 = 0) 7 (fun ps hps h0 => ?_)
    ⟨10000000, by norm_num, fun ps hps h0 => ?_⟩
  · match ps, hps with
    | [N, K], _ =>
      have e1 : EncBit.env [N, K] "N" = N := rfl
      have e2 : EncBit.env [N, K] "K" = K := rfl
      simp only [par, List.getD_cons_zero, List.getD_cons_succ] at h0
      simp only [Size.eval, e1, e2, h0, Nat.zero_mul, and_true]
      simp only [steps, par, List.getD_cons_zero, List.getD_cons_succ]
      rcases Nat.mul_eq_zero.mp h0 with h | h <;> simp [h] <;> split_ifs <;> omega
  · match ps, hps with
    | [N, K], _ =>
      have e1 : EncBit.env [N, K] "N" = N := rfl
      have e2 : EncBit.env [N, K] "K" = K := rfl
      simp only [par, List.getD_cons_zero, List.getD_cons_succ] at h0
      have hN : 0 < N := Nat.pos_of_ne_zero fun h => h0 (by simp [h])
      have hK : 0 < K := Nat.pos_of_ne_zero fun h => h0 (by simp [h])
      have hst : steps [N, K] = exactTime (relay EncBit prog) (canon EncBit 11 [N, K]) + 1 + 1 := by
        simp [steps, par, show N ≠ 0 by omega, show K ≠ 0 by omega]
      simp only [Size.eval, e1, e2, hst]
      have hr := relay_bounds EncBit (p := prog) rfl (canon EncBit 11 [N, K])
      rw [show EncBit.outputs.length = 1 from rfl, canon_eq] at hr
      obtain ⟨hl, hu⟩ := prog_bounds N K false hN hK
      have hsN : Nat.size N ≤ N * K := (size_le_self N).trans (Nat.le_mul_of_pos_right N hK)
      have hsK : Nat.size K ≤ N * K := (size_le_self K).trans (Nat.le_mul_of_pos_left K hN)
      have hNZ : N ≤ N * K := Nat.le_mul_of_pos_right N hK
      have hKZ : K ≤ N * K := Nat.le_mul_of_pos_left K hN
      have hMb : Mb N K + 1 ≤ 16 * (N * K) := by simp only [Mb, L]; omega
      have hsq := Nat.mul_le_mul hMb hMb
      rw [canon_eq]
      have hZ : 1 ≤ N * K := Nat.mul_pos hN hK
      rw [Nat.mul_assoc] at hu
      have e16 : 16 * (N * K) * (16 * (N * K)) = 256 * (N * K * (N * K)) := by ring
      rw [e16] at hsq
      set Z := N * K
      set X := (Mb N K + 1) * (Mb N K + 1)
      constructor <;> omega

end EncBitTM

/-- **`EncBit` on column primitives**: `Θ((N K)²)` steps, at most `7` when `N K = 0`. -/
noncomputable def EncBit.tm : Impl EncBit where
  label := "tm"
  cost := .mul (.mul "N" "K") (.mul "N" "K")
  steps := EncBitTM.steps
  size := 6 * Fintype.card (Option (Option ((relay EncBit EncBitTM.prog).State ⊕
      EncBitTM.triv.State) ⊕ EncBitTM.triv.State)) * 3 ^ 11 *
    ComponentMachine.entryBits 11 (Fintype.card (Option (Option ((relay EncBit EncBitTM.prog).State ⊕
      EncBitTM.triv.State) ⊕ EncBitTM.triv.State)))
  shaped := EncBit.shaped
  machine := ⟨_, EncBitTM.implements, by decide, le_of_eq (descLen_toComponent _)⟩
  tight := EncBitTM.tight

end SigabaNeo.Circuit.RingOps

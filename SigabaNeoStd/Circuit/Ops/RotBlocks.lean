import SigabaNeoStd.Circuit.Ops.BlockShapes
import SigabaNeoStd.Circuit.Ops.Blocks
import SigabaNeoStd.Circuit.Ops.Const
import SigabaNeoStd.Circuit.Ops.Logic
import SigabaNeoStd.Machines.Prog.RegMacros
import SigabaNeoStd.Machines.ComponentMachine.BranchGate

/-!
# `RotBlocks` on column primitives

`RotBlocks⟨W, m, w, s, neg⟩` rotates the `W` blocks of `m` words of `w` bits: block `i` goes to
block `(i + e) mod W` with `e = s` (`neg = 0`) or `e = W − s` (`neg = 1`). On the bit word `X` of
`L = W m w` bits this is `X.drop c ++ X.take c` with `c = (W − e mod W) m w`.

Twenty-six tapes: `0`–`4` the parameters, `5` the word `X`, then scratch. When `X` is blank
(`W m w = 0`) there is nothing to do. Otherwise the program

* writes `1^W`, `1^m`, `1^w` (`unaryB`);
* computes `s mod W` in unary by Horner's rule over the bits of `s`, with a flag for `s ≥ W`: each
  bit doubles the residue, adds the bit and subtracts `W` once if the result reaches `W` (two
  countdowns of `W` rounds and of the residue);
* turns it into `e mod W` (for `neg = 1`: `0` if `s ≥ W`, else `(W − s) mod W`);
* writes `1^{m w}` and the counter `1^c`;
* rotates: `c` drops from a copy of `X`, then `c` moves of the first bit of another copy to the end.

All branches are on tapes determined by the parameters. Every primitive sweeps every tape, so with
`L ≥ 1` the time is `Θ((L + W ⌈log₂ s⌉) (L + log s + log neg))`: `Θ(L)` primitives move the bits,
`Θ(W)` per bit of `s` compute the residue, and each sweeps the parameter words of `s` and `neg`.
-/

namespace SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.Circuit.Ops.LogicTM
open SigabaNeo.ComponentMachines.BranchGate Cslib Turing

namespace RotBlocksTM

abbrev rep (n : ℕ) : List Bool := List.replicate n true

/-! ### The program -/

/-- A primitive on a blank tape. -/
def skip : Prog 26 := .prim (.clear 17)

/-- `12 := 12 ++ 1^{|12|}`. -/
def dbl : Prog 26 := .seq (.prim (.copy 15 12)) (.loop 15 (.prim (.snoc 12 true)))

/-- Add the current bit of `s`, then drop it. -/
def addb : Prog 26 := .seq (.ifBit 13 (.prim (.snoc 12 true)) skip) (.prim (.tail 13))

/-- `16 := 12 − W`, `17 := W − 12` (truncated). -/
def subs : Prog 26 :=
  .seq (.prim (.copy 16 12)) (.seq (.prim (.copy 15 6)) (.seq (.loop 15 (.prim (.tail 16)))
    (.seq (.prim (.copy 17 6)) (.seq (.prim (.copy 15 12)) (.loop 15 (.prim (.tail 17)))))))

/-- Subtract `W` if the residue reached it, and raise the flag. -/
def red : Prog 26 :=
  .seq (.ifBlank 17 (.seq (.prim (.copy 12 16)) (.seq (.prim (.clear 18)) (.prim (.cons 18 true))))
    (.prim (.clear 17))) (.seq (.prim (.clear 16)) (.prim (.clear 17)))

/-- One Horner step. -/
def hb : Prog 26 := .seq dbl (.seq addb (.seq subs red))

/-- `12 := 1^{s mod W}`, `18 := [s ≥ W]`. -/
def horner : Prog 26 := .seq (.prim (.copy 13 3)) (.seq (.prim (.copy 14 3)) (.loop 14 hb))

/-- `16 := W − 12`, keeping `0` at `0`; then `12 := 16`. -/
def sub : Prog 26 :=
  .seq (.prim (.copy 16 6)) (.seq (.prim (.copy 15 12)) (.seq (.loop 15 (.prim (.tail 16)))
    (.seq (.ifBlank 12 skip (.prim (.copy 12 16))) (.prim (.clear 16)))))

/-- `12 := 1^{e mod W}`. -/
def negP : Prog 26 :=
  .seq (.prim (.cons 19 true)) (.seq (.prim (.eq 4 19 20))
    (.seq (.ifBit 20 (.ifBlank 18 sub (.prim (.clear 12))) skip)
      (.seq (.prim (.clear 18)) (.seq (.prim (.clear 19)) (.prim (.clear 20))))))

/-- `d := d ++ 1^{|a| |b|}` (counter `15`). -/
def mulU (a b d : Fin 26) : Prog 26 := .loop a (.seq (.prim (.copy 15 b)) (.loop 15 (.prim (.snoc d true))))

/-- `21 := 1^{m w}`, `22 := 1^{(W − e) m w}`, `25 := 1^{e m w}`. -/
def build : Prog 26 :=
  .seq (.prim (.copy 25 7)) (.seq (mulU 25 8 21) (.seq (.prim (.copy 16 6))
    (.seq (.prim (.copy 15 12)) (.seq (.loop 15 (.prim (.tail 16))) (.seq (mulU 16 21 22)
      (.seq (.prim (.copy 16 12)) (mulU 16 21 25)))))))

/-- `23 := X.drop c ++ X.take c`, then `L − c` idle rounds (so that the time does not depend on
`c`). -/
def rot : Prog 26 :=
  .seq (.prim (.copy 23 5)) (.seq (.prim (.copy 24 5)) (.seq (.prim (.copy 15 22))
    (.seq (.loop 15 (.prim (.tail 23))) (.seq (.prim (.copy 15 22))
      (.seq (.loop 15 (.seq (.prim (.snocHead 23 24)) (.prim (.tail 24)))) (.loop 25 skip))))))

def unary3 : Prog 26 :=
  .seq (unaryB 0 9 10 6 11) (.seq (unaryB 1 9 10 7 11) (unaryB 2 9 10 8 11))

def partA : Prog 26 := .seq unary3 (.seq horner (.seq negP (.seq build rot)))

def finB : Prog 26 :=
  line (.copy 0 23) [.clear 1, .clear 2, .clear 3, .clear 4, .clear 5, .clear 6, .clear 7,
    .clear 8, .clear 12, .clear 21, .clear 22, .clear 23, .clear 24]

def prog : Prog 26 := .seq partA finB

theorem wf : prog.WF := by
  simp [prog, partA, finB, unary3, horner, hb, dbl, addb, subs, red, negP, sub, build, mulU, rot,
    skip, line, unaryB, unaryBody, Prog.WF, Prog.Preserves, Prim.writes]

theorem coinFree : prog.CoinFree := rfl

/-- The tapes determined by the parameters. -/
def P : Finset (Fin 26) := Finset.univ \ {5, 23, 24}

theorem obp_partA : ObP P partA := by
  unfold partA unary3 unaryB unaryBody horner hb dbl addb subs red negP sub build mulU rot skip
  obp_tac

theorem obp_finB : ObP ∅ finB := obp_line _ _

/-! ### Stores -/

/-- The parameter words, the input word and the unary words of `W`, `m`, `w`. -/
structure Bs where
  (a0 a1 a2 a3 a4 a5 : List Bool)
  (W m w : ℕ)

def b9 (B : Bs) : List (List Bool) := [B.a0, B.a1, B.a2, B.a3, B.a4, B.a5, rep B.W, rep B.m, rep B.w]

/-- The stores of the Horner phase. -/
def H (B : Bs) (v a12 a13 a15 a16 a17 a18 : List Bool) : Tape.Store 26 :=
  ofList (b9 B ++ [[], [], [], a12, a13, v, a15, a16, a17, a18])

theorem iterate_snoc (b : Bool) : ∀ (n : ℕ) (l : List Bool),
    (fun l => l ++ [b])^[n] l = l ++ List.replicate n b
  | 0, l => by simp
  | n + 1, l => by
    rw [Function.iterate_succ_apply', iterate_snoc b n l, List.replicate_succ', List.append_assoc]

theorem iterate_tail : ∀ (n : ℕ) (l : List Bool), (List.tail)^[n] l = l.drop n
  | 0, l => by simp
  | n + 1, l => by rw [Function.iterate_succ_apply', iterate_tail n l, List.tail_drop]

theorem run_dbl (B : Bs) (v a13 a16 a17 a18 : List Bool) (r : ℕ) :
    run dbl (H B v (rep r) a13 [] a16 a17 a18) = H B v (rep (2 * r)) a13 [] a16 a17 a18 := by
  rw [dbl, run_seq, run_prim,
    run_loop_one 15 12 _ (fun l => l ++ [true]) (by decide) (fun s => rfl), iterate_snoc]
  funext t
  have e : rep r ++ List.replicate r true = rep (2 * r) := by
    simp only [rep, two_mul, List.replicate_add]
  fin_cases t <;> simp [H, b9, Prim.apply, e]

theorem run_addb (B : Bs) (v a13 a16 a18 : List Bool) (r : ℕ) :
    run addb (H B v (rep r) a13 [] a16 [] a18) =
      H B v (rep (r + (hd a13).toNat)) a13.tail [] a16 [] a18 := by
  cases hb : hd a13 <;>
  · funext t
    fin_cases t <;> simp [addb, skip, H, b9, run_ifBit, run_prim, Prim.apply, hb,
      List.replicate_succ']

theorem run_subs (B : Bs) (v a13 a18 : List Bool) (r : ℕ) :
    run subs (H B v (rep r) a13 [] [] [] a18) =
      H B v (rep r) a13 [] (rep (r - B.W)) (rep (B.W - r)) a18 := by
  simp only [subs, run_seq, run_prim]
  rw [run_loop_one 15 16 (.prim (.tail 16)) List.tail (by decide) (fun s => rfl), iterate_tail]
  rw [run_loop_one 15 17 (.prim (.tail 17)) List.tail (by decide) (fun s => rfl), iterate_tail]
  funext t
  fin_cases t <;> simp [H, b9, Prim.apply, List.drop_replicate]

theorem run_red (B : Bs) (v a13 a18 : List Bool) (r : ℕ) :
    run red (H B v (rep r) a13 [] (rep (r - B.W)) (rep (B.W - r)) a18) =
      if B.W ≤ r then H B v (rep (r - B.W)) a13 [] [] [] [true]
      else H B v (rep r) a13 [] [] [] a18 := by
  by_cases h : B.W ≤ r
  · have e : B.W - r = 0 := by omega
    rw [if_pos h]
    funext t
    fin_cases t <;> simp [red, H, b9, run_ifBlank, run_prim, Prim.apply, e]
  · have e : rep (B.W - r) ≠ [] := by simp; omega
    rw [if_neg h]
    funext t
    fin_cases t <;> simp [red, H, b9, run_ifBlank, run_prim, Prim.apply, e]

/-! ### Horner's rule -/

/-- The flag of `p ≥ W`. -/
def flag (W p : ℕ) : List Bool := if W ≤ p then [true] else []

/-- The Horner stores: the prefix value `p` and the remaining bits. -/
def G (B : Bs) (a : ℕ × List Bool) : Tape.Store 26 :=
  H B [] (rep (a.1 % B.W)) a.2 [] [] [] (flag B.W a.1)

def stepH (a : ℕ × List Bool) : ℕ × List Bool := (2 * a.1 + (hd a.2).toNat, a.2.tail)

theorem H_update (B : Bs) (v a12 a13 a15 a16 a17 a18 : List Bool) :
    Function.update (H B [] a12 a13 a15 a16 a17 a18) 14 v = H B v a12 a13 a15 a16 a17 a18 := by
  funext t; fin_cases t <;> simp [H, b9]

theorem mod_step (W p b : ℕ) (hW : 0 < W) (hb : b < 2) :
    (if W ≤ 2 * (p % W) + b then 2 * (p % W) + b - W else 2 * (p % W) + b) = (2 * p + b) % W := by
  have h1 := Nat.mod_lt p hW
  have h2 : (2 * p + b) % W = (2 * (p % W) + b) % W := by
    conv_lhs => rw [← Nat.mod_add_div p W]
    rw [show 2 * (p % W + W * (p / W)) + b = 2 * (p % W) + b + W * (2 * (p / W)) by ring,
      Nat.add_mul_mod_self_left]
  rw [h2]
  generalize p % W = r at h1 ⊢
  split_ifs with h
  · rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
  · rw [Nat.mod_eq_of_lt (by omega)]

theorem hstepH (B : Bs) (hW : 0 < B.W) (a : ℕ × List Bool) (v : List Bool) :
    run hb (Function.update (G B a) 14 v) = Function.update (G B (stepH a)) 14 v := by
  obtain ⟨p, l⟩ := a
  simp only [G, H_update, stepH]
  rw [hb, run_seq, run_dbl, run_seq, run_addb, run_seq, run_subs, run_red]
  have hbit : (hd l).toNat < 2 := by cases hd l <;> simp
  have hm := mod_step B.W p (hd l).toNat hW hbit
  have hlt := Nat.mod_lt p hW
  have hle := Nat.mod_le p B.W
  split_ifs with h
  · rw [← hm, if_pos h]
    congr 1
    simp only [flag]
    rw [if_pos (by omega)]
  · rw [← hm, if_neg h]
    congr 1
    simp only [flag]
    by_cases hp : B.W ≤ p
    · rw [if_pos hp, if_pos (by omega)]
    · rw [if_neg hp, if_neg]
      rw [Nat.mod_eq_of_lt (by omega)] at h
      omega

theorem iterH : ∀ (l : List Bool) (p : ℕ),
    stepH^[l.length] (p, l) = (p * 2 ^ l.length + bitsVal l, [])
  | [], p => by simp [bitsVal]
  | b :: l, p => by
    rw [List.length_cons, Function.iterate_succ_apply]
    simp only [stepH, hd_cons, List.tail_cons]
    rw [iterH l, bitsVal, pow_succ]
    simp only [Prod.mk.injEq, and_true]
    ring

theorem run_horner (B : Bs) (hW : 0 < B.W) :
    run horner (H B [] [] [] [] [] [] []) =
      H B [] (rep (bitsVal B.a3 % B.W)) [] [] [] [] (flag B.W (bitsVal B.a3)) := by
  have e : Prim.apply (.copy 14 3) (Prim.apply (.copy 13 3) (H B [] [] [] [] [] [] [])) =
      Function.update (G B (0, B.a3)) 14 B.a3 := by
    funext t
    fin_cases t <;> simp [G, H, b9, Prim.apply, flag, Nat.zero_mod, show ¬ B.W ≤ 0 by omega]
  rw [horner, run_seq, run_seq, run_prim, run_prim, e,
    run_loop_iter 14 hb (G B) stepH (fun _ => True) (fun a v _ => hstepH B hW a v)
      (fun _ _ => trivial) _ _ trivial, iterH]
  simp only [zero_mul, zero_add, G]
  exact H_update B [] _ _ _ _ _ _

/-! ### The exponent -/

/-- The residue after the exponent step. -/
def eRes (W r : ℕ) (f a4 : List Bool) : ℕ :=
  if a4 = [true] then (if f = [] then (if r = 0 then 0 else W - r) else 0) else r

theorem run_negP (B : Bs) (r : ℕ) (f : List Bool) (hf : f = [] ∨ f = [true]) :
    run negP (H B [] (rep r) [] [] [] [] f) = H B [] (rep (eRes B.W r f B.a4)) [] [] [] [] [] := by
  have hsub : run sub (Prim.apply (.eq 4 19 20) (Prim.apply (.cons 19 true)
      (H B [] (rep r) [] [] [] [] f))) = Function.update (Function.update
        (Prim.apply (.eq 4 19 20) (Prim.apply (.cons 19 true) (H B [] (rep r) [] [] [] [] f))) 12
        (rep (if r = 0 then 0 else B.W - r))) 15 [] := by
    simp only [sub, run_seq, run_prim]
    rw [run_loop_one 15 16 (.prim (.tail 16)) List.tail (by decide) (fun s => rfl), iterate_tail]
    by_cases hr : r = 0
    · subst hr
      funext t
      fin_cases t <;> simp [H, b9, Prim.apply, run_ifBlank, run_prim, skip, List.drop_replicate]
    · have : rep r ≠ [] := by simp [hr]
      funext t
      fin_cases t <;> simp [H, b9, Prim.apply, run_ifBlank, run_prim, skip, List.drop_replicate,
        this, hr]
  simp only [negP, run_seq, run_prim]
  rw [run_ifBit]
  by_cases h4 : B.a4 = [true]
  · have hb : hd (Prim.apply (.eq 4 19 20) (Prim.apply (.cons 19 true)
        (H B [] (rep r) [] [] [] [] f)) 20) = true := by
      simp [H, b9, Prim.apply, h4]
    rw [if_pos hb, run_ifBlank]
    rcases hf with rfl | rfl
    · rw [if_pos (by simp [H, b9, Prim.apply]), hsub]
      funext t
      fin_cases t <;> simp [H, b9, Prim.apply, eRes, h4]
    · rw [if_neg (by simp [H, b9, Prim.apply])]
      funext t
      fin_cases t <;> simp [H, b9, Prim.apply, eRes, h4, run_prim]
  · have hb : hd (Prim.apply (.eq 4 19 20) (Prim.apply (.cons 19 true)
        (H B [] (rep r) [] [] [] [] f)) 20) = false := by
      simp [H, b9, Prim.apply, h4]
    rw [if_neg (by simp [hb])]
    rcases hf with rfl | rfl <;>
    · funext t
      fin_cases t <;> simp [H, b9, Prim.apply, eRes, h4, run_prim, skip]

theorem bitsBE_eq_true (n : ℕ) : Component.bitsBE (Nat.size n) n = [true] ↔ n = 1 := by
  constructor
  · intro h
    have := bitsVal_bitsBE_size n
    rw [h] at this
    simpa [bitsVal] using this.symm
  · rintro rfl; rfl

theorem eRes_eq (W s neg : ℕ) (hW : 0 < W) :
    eRes W (s % W) (flag W s) (Component.bitsBE (Nat.size neg) neg) = expOf W s neg % W := by
  simp only [eRes, expOf, bitsBE_eq_true]
  by_cases hn : neg = 1
  · simp only [hn, if_true]
    by_cases hs : W ≤ s
    · simp [flag, hs, show W - s = 0 by omega]
    · have hf : flag W s = [] := by simp [flag, hs]
      rw [if_pos hf, Nat.mod_eq_of_lt (by omega)]
      by_cases h0 : s = 0
      · simp [h0]
      · rw [if_neg h0, Nat.mod_eq_of_lt (by omega)]
  · simp [hn]

/-! ### Counters and the rotation -/

/-- The stores of the counter phase. -/
def Q (B : Bs) (a12 a15 a16 a21 a22 a25 : List Bool) : Tape.Store 26 :=
  ofList (b9 B ++ [[], [], [], a12, [], [], a15, a16, [], [], [], [], a21, a22, [], [], a25])

theorem H_Q (B : Bs) (a12 : List Bool) : H B [] a12 [] [] [] [] [] = Q B a12 [] [] [] [] [] := by
  funext t; fin_cases t <;> simp [H, Q, b9]

theorem iterate_add (K : ℕ) : ∀ n d : ℕ, (fun x => x + K)^[n] d = d + n * K
  | 0, d => by simp
  | n + 1, d => by rw [Function.iterate_succ_apply', iterate_add K n d]; ring

theorem run_mulMW (B : Bs) (a12 : List Bool) :
    run (mulU 25 8 21) (Q B a12 [] [] [] [] (rep B.m)) = Q B a12 [] [] (rep (B.m * B.w)) [] [] := by
  have e : Q B a12 [] [] [] [] (rep B.m) =
      Function.update ((fun n => Q B a12 [] [] (rep n) [] []) 0) 25 (rep B.m) := by
    funext t; fin_cases t <;> simp [Q, b9]
  rw [e, mulU, run_loop_iter 25 _ (fun n => Q B a12 [] [] (rep n) [] []) (fun n => n + B.w)
    (fun _ => True) (fun a v _ => ?_) (fun _ _ => trivial) _ 0 trivial, iterate_add]
  · funext t; fin_cases t <;> simp [Q, b9]
  · rw [run_seq, run_prim,
      run_loop_one 15 21 (.prim (.snoc 21 true)) (fun l => l ++ [true]) (by decide) (fun s => rfl),
      iterate_snoc]
    funext t; fin_cases t <;> simp [Q, b9, Prim.apply]

theorem run_mulC (B : Bs) (a12 : List Bool) (d : ℕ) :
    run (mulU 16 21 22) (Q B a12 [] (rep d) (rep (B.m * B.w)) [] []) =
      Q B a12 [] [] (rep (B.m * B.w)) (rep (d * (B.m * B.w))) [] := by
  have e : Q B a12 [] (rep d) (rep (B.m * B.w)) [] [] =
      Function.update ((fun n => Q B a12 [] [] (rep (B.m * B.w)) (rep n) []) 0) 16 (rep d) := by
    funext t; fin_cases t <;> simp [Q, b9]
  rw [e, mulU, run_loop_iter 16 _ (fun n => Q B a12 [] [] (rep (B.m * B.w)) (rep n) [])
    (fun n => n + B.m * B.w) (fun _ => True) (fun a v _ => ?_) (fun _ _ => trivial) _ 0 trivial,
    iterate_add]
  · funext t; fin_cases t <;> simp [Q, b9]
  · rw [run_seq, run_prim,
      run_loop_one 15 22 (.prim (.snoc 22 true)) (fun l => l ++ [true]) (by decide) (fun s => rfl),
      iterate_snoc]
    funext t; fin_cases t <;> simp [Q, b9, Prim.apply]

theorem run_mulE (B : Bs) (a12 a22 : List Bool) (d : ℕ) :
    run (mulU 16 21 25) (Q B a12 [] (rep d) (rep (B.m * B.w)) a22 []) =
      Q B a12 [] [] (rep (B.m * B.w)) a22 (rep (d * (B.m * B.w))) := by
  have e : Q B a12 [] (rep d) (rep (B.m * B.w)) a22 [] =
      Function.update ((fun n => Q B a12 [] [] (rep (B.m * B.w)) a22 (rep n)) 0) 16 (rep d) := by
    funext t; fin_cases t <;> simp [Q, b9]
  rw [e, mulU, run_loop_iter 16 _ (fun n => Q B a12 [] [] (rep (B.m * B.w)) a22 (rep n))
    (fun n => n + B.m * B.w) (fun _ => True) (fun a v _ => ?_) (fun _ _ => trivial) _ 0 trivial,
    iterate_add]
  · funext t; fin_cases t <;> simp [Q, b9]
  · rw [run_seq, run_prim,
      run_loop_one 15 25 (.prim (.snoc 25 true)) (fun l => l ++ [true]) (by decide) (fun s => rfl),
      iterate_snoc]
    funext t; fin_cases t <;> simp [Q, b9, Prim.apply]

theorem run_build (B : Bs) (e : ℕ) :
    run build (H B [] (rep e) [] [] [] [] []) =
      Q B (rep e) [] [] (rep (B.m * B.w)) (rep ((B.W - e) * (B.m * B.w)))
        (rep (e * (B.m * B.w))) := by
  rw [H_Q, build, run_seq, run_prim]
  rw [show Prim.apply (.copy 25 7) (Q B (rep e) [] [] [] [] []) = Q B (rep e) [] [] [] [] (rep B.m)
    by funext t; fin_cases t <;> simp [Q, b9, Prim.apply]]
  rw [run_seq, run_mulMW, run_seq, run_prim, run_seq, run_prim, run_seq,
    run_loop_one 15 16 (.prim (.tail 16)) List.tail (by decide) (fun s => rfl), iterate_tail]
  rw [show Function.update (Function.update (Prim.apply (.copy 15 12) (Prim.apply (.copy 16 6)
      (Q B (rep e) [] [] (rep (B.m * B.w)) [] []))) 15 []) 16
      (List.drop ((Prim.apply (.copy 15 12) (Prim.apply (.copy 16 6)
        (Q B (rep e) [] [] (rep (B.m * B.w)) [] []))) 15).length
        ((Prim.apply (.copy 15 12) (Prim.apply (.copy 16 6)
          (Q B (rep e) [] [] (rep (B.m * B.w)) [] []))) 16)) =
      Q B (rep e) [] (rep (B.W - e)) (rep (B.m * B.w)) [] [] by
    funext t; fin_cases t <;> simp [Q, b9, Prim.apply, List.drop_replicate]]
  rw [run_seq, run_mulC, run_seq, run_prim,
    show Prim.apply (.copy 16 12) (Q B (rep e) [] [] (rep (B.m * B.w)) (rep ((B.W - e) * (B.m * B.w))) [])
      = Q B (rep e) [] (rep e) (rep (B.m * B.w)) (rep ((B.W - e) * (B.m * B.w))) [] by
      funext t; fin_cases t <;> simp [Q, b9, Prim.apply], run_mulE]

/-- The stores of the rotation phase. -/
def Rt (B : Bs) (a12 a21 a22 a25 a15 a23 a24 : List Bool) : Tape.Store 26 :=
  ofList (b9 B ++ [[], [], [], a12, [], [], a15, [], [], [], [], [], a21, a22, a23, a24, a25])

theorem iter_move : ∀ (n : ℕ) (A X : List Bool),
    (fun a : List Bool × List Bool => (a.1 ++ a.2.take 1, a.2.tail))^[n] (A, X) =
      (A ++ X.take n, X.drop n)
  | 0, A, X => by simp
  | n + 1, A, X => by
    rw [Function.iterate_succ_apply', iter_move n A X]
    simp only [Prod.mk.injEq, List.append_assoc]
    exact ⟨by rw [List.take_add], by rw [List.tail_drop]⟩

theorem Q_Rt (B : Bs) (a12 a21 a22 a25 : List Bool) :
    Q B a12 [] [] a21 a22 a25 = Rt B a12 a21 a22 a25 [] [] [] := by
  funext t; fin_cases t <;> simp [Q, Rt, b9]

theorem iterate_nil : ∀ n : ℕ, (fun _ : List Bool => ([] : List Bool))^[n] [] = []
  | 0 => rfl
  | n + 1 => by rw [Function.iterate_succ_apply']

theorem run_rot (B : Bs) (a12 a21 a25 : List Bool) (c : ℕ) :
    run rot (Rt B a12 a21 (rep c) a25 [] [] []) =
      Rt B a12 a21 (rep c) [] [] (B.a5.drop c ++ B.a5.take c) (B.a5.drop c) := by
  have h1 : run (.loop 15 (.prim (.tail 23))) (run (.prim (.copy 15 22)) (run (.prim (.copy 24 5))
      (run (.prim (.copy 23 5)) (Rt B a12 a21 (rep c) a25 [] [] [])))) =
      Rt B a12 a21 (rep c) a25 [] (B.a5.drop c) B.a5 := by
    rw [run_loop_one 15 23 (.prim (.tail 23)) List.tail (by decide) (fun s => rfl), iterate_tail]
    funext t; fin_cases t <;> simp [Rt, b9, run_prim, Prim.apply]
  have e : run (.prim (.copy 15 22)) (Rt B a12 a21 (rep c) a25 [] (B.a5.drop c) B.a5) =
      Function.update ((fun a : List Bool × List Bool => Rt B a12 a21 (rep c) a25 [] a.1 a.2)
        (B.a5.drop c, B.a5)) 15 (rep c) := by
    funext t; fin_cases t <;> simp [Rt, b9, run_prim, Prim.apply]
  simp only [rot, run_seq]
  rw [h1, e, run_loop_iter 15 _ (fun a : List Bool × List Bool => Rt B a12 a21 (rep c) a25 [] a.1 a.2)
    (fun a => (a.1 ++ a.2.take 1, a.2.tail)) (fun _ => True) (fun a v _ => ?_) (fun _ _ => trivial)
    _ _ trivial, List.length_replicate, iter_move,
    run_loop_one 25 17 skip (fun _ => []) (by decide) (fun s => rfl)]
  · funext t; fin_cases t <;> simp [Rt, b9, iterate_nil]
  · funext t; fin_cases t <;> simp [Rt, b9, run_seq, run_prim, Prim.apply]

theorem run_finB (B : Bs) (a12 a21 a22 y z : List Bool) :
    run finB (Rt B a12 a21 a22 [] [] y z) = ofList [y] := by
  funext t; fin_cases t <;> simp [finB, line, Rt, b9, run_seq, run_prim, Prim.apply]

/-- The parameter words, the input word and the values of the first three. -/
def Bmk (a0 a1 a2 a3 a4 a5 : List Bool) : Bs := ⟨a0, a1, a2, a3, a4, a5, bitsVal a0, bitsVal a1, bitsVal a2⟩

abbrev S0 (a0 a1 a2 a3 a4 a5 : List Bool) : Tape.Store 26 := ofList [a0, a1, a2, a3, a4, a5]

theorem run_unary3 (a0 a1 a2 a3 a4 a5 : List Bool) :
    run unary3 (S0 a0 a1 a2 a3 a4 a5) = H (Bmk a0 a1 a2 a3 a4 a5) [] [] [] [] [] [] [] := by
  simp only [unary3, run_seq]
  rw [run_unaryB (src := 0) (rem := 9) (cnt := 10) (dst := 6) (tmp := 11) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    _ rfl rfl rfl rfl]
  rw [run_unaryB (src := 1) (rem := 9) (cnt := 10) (dst := 7) (tmp := 11) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    _ rfl rfl rfl rfl]
  rw [run_unaryB (src := 2) (rem := 9) (cnt := 10) (dst := 8) (tmp := 11) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    _ rfl rfl rfl rfl]
  funext t; fin_cases t <;> simp [H, b9, Bmk]

theorem flag_cases (W p : ℕ) : flag W p = [] ∨ flag W p = [true] := by
  unfold flag; split_ifs <;> simp

/-- The exponent residue computed by the program. -/
def eP (a0 a3 a4 : List Bool) : ℕ :=
  eRes (bitsVal a0) (bitsVal a3 % bitsVal a0) (flag (bitsVal a0) (bitsVal a3)) a4

/-- The counter. -/
def cP (a0 a1 a2 a3 a4 : List Bool) : ℕ :=
  (bitsVal a0 - eP a0 a3 a4) * (bitsVal a1 * bitsVal a2)

theorem run_prog (a0 a1 a2 a3 a4 a5 : List Bool) (hW : 0 < bitsVal a0) :
    run prog (S0 a0 a1 a2 a3 a4 a5) =
      ofList [a5.drop (cP a0 a1 a2 a3 a4) ++ a5.take (cP a0 a1 a2 a3 a4)] := by
  rw [prog, run_seq, partA, run_seq, run_unary3, run_seq, run_horner _ hW, run_seq,
    run_negP _ _ _ (flag_cases _ _), run_seq, run_build, Q_Rt, run_rot, run_finB]
  rfl

/-! ### Inputs, outputs and the meaning -/

theorem flatMap_drop (w : ℕ) : ∀ (x : List ℕ) (k : ℕ),
    (x.drop k).flatMap (Component.bitsBE w) = (x.flatMap (Component.bitsBE w)).drop (k * w)
  | [], k => by simp
  | a :: x, 0 => by simp
  | a :: x, k + 1 => by
    rw [List.drop_succ_cons, flatMap_drop w x k, List.flatMap_cons, List.drop_append]
    have h1 : List.drop ((k + 1) * w) (Component.bitsBE w a) = [] :=
      List.drop_eq_nil_of_le (by rw [Component.length_bitsBE]; nlinarith)
    rw [h1, List.nil_append, Component.length_bitsBE,
      show (k + 1) * w - w = k * w by rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]]

theorem flatMap_take (w : ℕ) : ∀ (x : List ℕ) (k : ℕ),
    (x.take k).flatMap (Component.bitsBE w) = (x.flatMap (Component.bitsBE w)).take (k * w)
  | [], k => by simp
  | a :: x, 0 => by simp
  | a :: x, k + 1 => by
    rw [List.take_succ_cons, List.flatMap_cons, flatMap_take w x k, List.flatMap_cons,
      List.take_append]
    have h1 : List.take ((k + 1) * w) (Component.bitsBE w a) = Component.bitsBE w a :=
      List.take_of_length_le (by rw [Component.length_bitsBE]; nlinarith)
    rw [h1, Component.length_bitsBE,
      show (k + 1) * w - w = k * w by rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]]

theorem blocks (x : List ℕ) (m a : ℕ) : ∀ n,
    (List.range n).flatMap (fun i => (x.drop ((a + i) * m)).take m) = (x.drop (a * m)).take (n * m)
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.flatMap_append, blocks x m a n, List.flatMap_singleton,
      Nat.succ_mul, List.take_add, List.drop_drop]
    congr 3
    ring

theorem rot_words (x : List ℕ) (W m e : ℕ) (hx : x.length = W * m) (he : e < W) :
    (List.range W).flatMap (fun i => (x.drop ((i + W - e) % W * m)).take m) =
      x.drop ((W - e) * m) ++ x.take ((W - e) * m) := by
  obtain ⟨d, rfl⟩ : ∃ d, W = e + d := ⟨W - e, by omega⟩
  rw [List.range_add, List.flatMap_append, List.flatMap_map, Nat.add_sub_cancel_left]
  congr 1
  · rw [List.flatMap_congr (g := fun i => (x.drop ((d + i) * m)).take m) fun i hi => by
      rw [List.mem_range] at hi
      rw [show (i + (e + d) - e) % (e + d) = d + i by rw [Nat.mod_eq_of_lt (by omega)]; omega],
      blocks, List.take_of_length_le (by simp [hx, Nat.add_mul])]
  · rw [List.flatMap_congr (g := fun i => (x.drop ((0 + i) * m)).take m) fun i hi => by
      rw [List.mem_range] at hi
      rw [show (e + i + (e + d) - e) % (e + d) = 0 + i by
        rw [show e + i + (e + d) - e = i + (e + d) by omega, Nat.add_mod_right,
          Nat.mod_eq_of_lt (by omega)]; omega], blocks]
    simp

theorem map_mod_of_lt {w : ℕ} {a : List ℕ} (h : ∀ x ∈ a, x < 2 ^ w) : a.map (· % 2 ^ w) = a := by
  conv_rhs => rw [← List.map_id a]
  exact List.map_congr_left fun x hx => Nat.mod_eq_of_lt (h x hx)

theorem fit_of_length {n : ℕ} {xs : List ℕ} (h : xs.length = n) : fit n xs = xs := by
  simp [fit, ← h]

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : RotBlocks.Admissible ps xs) :
    ∃ W m w s neg x, ps = [W, m, w, s, neg] ∧ xs = [x] ∧ x.length = W * m ∧ ∀ v ∈ x, v < 2 ^ w := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [W, m, w, s, neg], [x], _, _ =>
    simp only [RotBlocks, pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq, Size.eval] at hsh
    obtain ⟨ha, ha'⟩ := hsh
    exact ⟨W, m, w, s, neg, x, rfl, rfl, by simpa [Component.env, List.lookup] using ha,
      by simpa [Component.env, List.lookup] using ha'⟩

theorem inputStore_eq (W m w s neg : ℕ) (x : List ℕ) :
    RotBlocks.inputStore 26 [W, m, w, s, neg] [x] =
      S0 (Component.bitsBE (Nat.size W) W) (Component.bitsBE (Nat.size m) m) (Component.bitsBE (Nat.size w) w)
        (Component.bitsBE (Nat.size s) s) (Component.bitsBE (Nat.size neg) neg) (x.flatMap (Component.bitsBE w)) := by
  funext i
  fin_cases i <;> simp [Component.inputStore, Component.words, RotBlocks, pt, Size.eval, Component.env, List.lookup]

theorem outputStore0_eq (W m w s neg : ℕ) (y : List ℕ) :
    RotBlocks.outputStore0 26 [W, m, w, s, neg] [y] = ofList [y.flatMap (Component.bitsBE w)] := by
  funext i
  fin_cases i <;> simp [Component.outputStore0, Component.words, RotBlocks, pt, Size.eval, Component.env, List.lookup]

theorem outputStore_eq (W m w s neg : ℕ) (y : List ℕ) :
    RotBlocks.outputStore 26 [W, m, w, s, neg] [y] =
      ofList [[], [], [], [], [], y.flatMap (Component.bitsBE w)] := by
  funext i
  fin_cases i <;> simp [Component.outputStore, Component.words, RotBlocks, pt, Size.eval, Component.env, List.lookup]

theorem bitsVal_param (n : ℕ) : bitsVal (Component.bitsBE (Nat.size n) n) = n := bitsVal_bitsBE_size n

theorem meaning_bits (W m w s neg : ℕ) (x : List ℕ) (hx : x.length = W * m)
    (hx' : ∀ v ∈ x, v < 2 ^ w) (hW : 0 < W) :
    ((RotBlocks.meaning [W, m, w, s, neg] [x] []).headD []).flatMap (Component.bitsBE w) =
      (x.flatMap (Component.bitsBE w)).drop ((W - expOf W s neg % W) * (m * w)) ++
        (x.flatMap (Component.bitsBE w)).take ((W - expOf W s neg % W) * (m * w)) := by
  have hm : ∀ k, ((x.drop k).take m).map (· % 2 ^ w) = (x.drop k).take m := fun k =>
    map_mod_of_lt fun v hv => hx' v (List.mem_of_mem_drop (List.mem_of_mem_take hv))
  simp only [RotBlocks, par, port, List.getD_cons_zero, List.getD_cons_succ, List.headD_cons,
    fit_of_length hx, hm]
  rw [rot_words x W m _ hx (Nat.mod_lt _ hW), List.flatMap_append, flatMap_drop, flatMap_take,
    Nat.mul_assoc]

theorem run_prog_out (W m w s neg : ℕ) (x : List ℕ) (hx : x.length = W * m)
    (hx' : ∀ v ∈ x, v < 2 ^ w) (hW : 0 < W) :
    run prog (RotBlocks.inputStore 26 [W, m, w, s, neg] [x]) =
      RotBlocks.outputStore0 26 [W, m, w, s, neg] (RotBlocks.meaning [W, m, w, s, neg] [x] []) := by
  have hm : RotBlocks.meaning [W, m, w, s, neg] [x] [] =
      [(RotBlocks.meaning [W, m, w, s, neg] [x] []).headD []] := rfl
  rw [inputStore_eq, run_prog _ _ _ _ _ _ (by rw [bitsVal_param]; exact hW), hm, outputStore0_eq,
    meaning_bits W m w s neg x hx hx' hW]
  simp only [cP, eP, bitsVal_param, eRes_eq _ _ _ hW]

/-! ### Generic time bounds -/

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

theorem tP {k : ℕ} (p : Prim k) (s : Tape.Store k) {M : ℕ} (h : maxLen s ≤ M) :
    exactTime (.prim p) s ≤ 2 * M + 5 := by
  rw [exactTime_prim]; have := pad_le p; omega

theorem tL {k : ℕ} (i : Fin k) (p : Prim k) (s : Tape.Store k) {M : ℕ}
    (h : maxLen s + (s i).length ≤ M) :
    exactTime (.loop i (.prim p)) s ≤ 2 + (s i).length * (4 * M + 9) := by
  have hle := exactTime_le_cnt _ _ (SigabaNeo.Circuit.Ops.ConstTM.maxLe_mono h
    (maxLe_loop_prim i p s))
  rw [cnt_loop_const M i _ s (R := 2 * (M + p.pad) + 3) (fun _ _ => rfl)] at hle
  have := pad_le p
  split_ifs at hle with h0
  · omega
  · have h1 : 2 * M + 4 + (2 * (M + p.pad) + 3) ≤ 4 * M + 9 := by omega
    have := Nat.mul_le_mul_left (s i).length h1
    omega

theorem tLoop {k : ℕ} (i : Fin k) (body : Prog k) (s : Tape.Store k) (M R : ℕ)
    (h : ∀ j < (s i).length, maxLen ((roundStep i body)^[j] s) ≤ M ∧
      exactTime body (tailAt i ((roundStep i body)^[j] s)) ≤ R) :
    exactTime (.loop i body) s ≤ 2 + (s i).length * (2 * M + 4 + R) := by
  rw [exactTime_loop]
  split_ifs
  · omega
  · have : ∑ j ∈ Finset.range (s i).length, ((2 * maxLen ((roundStep i body)^[j] s) + 3 +
        exactTime body (tailAt i ((roundStep i body)^[j] s))) + 1) ≤
        ∑ _j ∈ Finset.range (s i).length, (2 * M + 4 + R) :=
      Finset.sum_le_sum fun j hj => by
        have := h j (Finset.mem_range.mp hj); omega
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
    omega

/-- The total length of the base words. -/
def Kb (B : Bs) : ℕ := B.a0.length + B.a1.length + B.a2.length + B.a3.length + B.a4.length +
  B.a5.length + B.W + B.m + B.w

theorem maxLen_base (B : Bs) (l : List (List Bool)) :
    maxLen (ofList (b9 B ++ l) : Tape.Store 26) ≤ Kb B + (l.map List.length).sum := by
  refine maxLen_ofList_le fun x hx => ?_
  rcases List.mem_append.mp hx with hx | hx
  · simp only [b9, List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> simp [Kb] <;> omega
  · have := List.le_sum_of_mem (List.mem_map_of_mem (f := List.length) hx)
    omega

theorem maxLen_H (B : Bs) (v a12 a13 a15 a16 a17 a18 : List Bool) :
    maxLen (H B v a12 a13 a15 a16 a17 a18) ≤
      Kb B + (a12.length + a13.length + v.length + a15.length + a16.length + a17.length +
        a18.length) := by
  have := maxLen_base B [[], [], [], a12, a13, v, a15, a16, a17, a18]
  simp only [H]
  simp at this
  omega

@[simp] theorem H_15 (B : Bs) (v a12 a13 a15 a16 a17 a18 : List Bool) :
    H B v a12 a13 a15 a16 a17 a18 15 = a15 := by simp [H, b9]

/-! ### Time of one Horner step -/

theorem time_hb (B : Bs) (v rest f : List Bool) (r : ℕ) (hr : r < B.W) (M : ℕ)
    (hM : Kb B + rest.length + v.length + f.length + 10 * B.W + 4 ≤ M) :
    exactTime hb (H B v (rep r) rest [] [] [] f) ≤ 30 * (B.W + 1) * (M + 3) := by
  -- `dbl`
  have d1 : exactTime dbl (H B v (rep r) rest [] [] [] f) ≤ (2 * M + 5) + (2 + r * (4 * M + 9)) := by
    rw [dbl, exactTime_seq]
    have e : run (.prim (.copy 15 12)) (H B v (rep r) rest [] [] [] f) =
        H B v (rep r) rest (rep r) [] [] f := by
      funext t; fin_cases t <;> simp [H, b9, run_prim, Prim.apply]
    have h0 := maxLen_H B v (rep r) rest [] [] [] f
    have h1 := maxLen_H B v (rep r) rest (rep r) [] [] f
    simp only [List.length_replicate, List.length_nil] at h0 h1
    rw [e]
    have a := tP (.copy 15 12) (H B v (rep r) rest [] [] [] f) (M := M) (by omega)
    have b := tL 15 (.snoc 12 true) (H B v (rep r) rest (rep r) [] [] f) (M := M)
      (by rw [H_15, List.length_replicate]; omega)
    rw [H_15, List.length_replicate] at b
    omega
  -- `addb`
  have a1 : ∀ r' : ℕ, r' ≤ 2 * B.W → exactTime addb (H B v (rep r') rest [] [] [] f) ≤
      1 + 2 * (2 * M + 5) := by
    intro r' hr'
    have h0 := maxLen_H B v (rep r') rest [] [] [] f
    simp only [List.length_replicate, List.length_nil] at h0
    rw [addb, exactTime_seq, exactTime_ifBit]
    have a := tP (.snoc 12 true) (H B v (rep r') rest [] [] [] f) (M := M) (by omega)
    have b := tP (.clear 17) (H B v (rep r') rest [] [] [] f) (M := M) (by omega)
    have c := tP (.tail 13) (run (.ifBit 13 (.prim (.snoc 12 true)) skip)
      (H B v (rep r') rest [] [] [] f)) (M := M) (by
        rw [run_ifBit]
        split_ifs
        · rw [run_prim]; exact (Prim.maxLen_apply _ _ h0).trans (by simp [Prim.grow]; omega)
        · rw [skip, run_prim]; exact (Prim.maxLen_apply _ _ h0).trans (by simp [Prim.grow]; omega))
    simp only [skip] at b c ⊢
    split_ifs <;> omega
  -- `subs`
  have s1 : ∀ r' : ℕ, r' ≤ 2 * B.W → ∀ rest' : List Bool, rest'.length ≤ rest.length →
      exactTime subs (H B v (rep r') rest' [] [] [] f) ≤
        4 * (2 * M + 5) + (2 + B.W * (4 * M + 9)) + (2 + r' * (4 * M + 9)) := by
    intro r' hr' rest' hrest
    have e1 : run (.prim (.copy 15 6)) (H B v (rep r') rest' [] (rep r') [] f) =
        H B v (rep r') rest' (rep B.W) (rep r') [] f := by
      funext t; fin_cases t <;> simp [H, b9, run_prim, Prim.apply]
    have e2 : run (.loop 15 (.prim (.tail 16))) (H B v (rep r') rest' (rep B.W) (rep r') [] f) =
        H B v (rep r') rest' [] (rep (r' - B.W)) [] f := by
      rw [run_loop_one 15 16 (.prim (.tail 16)) List.tail (by decide) (fun s => rfl), iterate_tail]
      funext t; fin_cases t <;> simp [H, b9, List.drop_replicate]
    have e3 : run (.prim (.copy 15 12)) (H B v (rep r') rest' [] (rep (r' - B.W)) (rep B.W) f) =
        H B v (rep r') rest' (rep r') (rep (r' - B.W)) (rep B.W) f := by
      funext t; fin_cases t <;> simp [H, b9, run_prim, Prim.apply]
    have m0 := maxLen_H B v (rep r') rest' [] [] [] f
    have m1 := maxLen_H B v (rep r') rest' [] (rep r') [] f
    have m2 := maxLen_H B v (rep r') rest' (rep B.W) (rep r') [] f
    have m3 := maxLen_H B v (rep r') rest' [] (rep (r' - B.W)) [] f
    have m4 := maxLen_H B v (rep r') rest' [] (rep (r' - B.W)) (rep B.W) f
    have m5 := maxLen_H B v (rep r') rest' (rep r') (rep (r' - B.W)) (rep B.W) f
    simp only [List.length_replicate, List.length_nil] at m0 m1 m2 m3 m4 m5
    have e1' : run (.prim (.copy 16 12)) (H B v (rep r') rest' [] [] [] f) =
        H B v (rep r') rest' [] (rep r') [] f := by
      funext t; fin_cases t <;> simp [H, b9, run_prim, Prim.apply]
    have e3' : run (.prim (.copy 17 6)) (H B v (rep r') rest' [] (rep (r' - B.W)) [] f) =
        H B v (rep r') rest' [] (rep (r' - B.W)) (rep B.W) f := by
      funext t; fin_cases t <;> simp [H, b9, run_prim, Prim.apply]
    simp only [subs, exactTime_seq]
    rw [e1', e1, e2, e3', e3]
    have t1 := tP (.copy 16 12) (H B v (rep r') rest' [] [] [] f) (M := M) (by omega)
    have t2 := tP (.copy 15 6) (H B v (rep r') rest' [] (rep r') [] f) (M := M) (by omega)
    have t3 := tL 15 (.tail 16) (H B v (rep r') rest' (rep B.W) (rep r') [] f) (M := M)
      (by rw [H_15, List.length_replicate]; omega)
    have t4 := tP (.copy 17 6) (H B v (rep r') rest' [] (rep (r' - B.W)) [] f) (M := M) (by omega)
    have t5 := tP (.copy 15 12) (H B v (rep r') rest' [] (rep (r' - B.W)) (rep B.W) f) (M := M)
      (by omega)
    have t6 := tL 15 (.tail 17) (H B v (rep r') rest' (rep r') (rep (r' - B.W)) (rep B.W) f)
      (M := M) (by rw [H_15, List.length_replicate]; omega)
    rw [H_15, List.length_replicate] at t3 t6
    omega
  -- `red`
  have r1 : ∀ r' : ℕ, r' ≤ 2 * B.W → ∀ rest' : List Bool, rest'.length ≤ rest.length →
      exactTime red (H B v (rep r') rest' [] (rep (r' - B.W)) (rep (B.W - r')) f) ≤
        1 + 5 * (2 * M + 5) := by
    intro r' hr' rest' hrest
    refine (exactTime_le_timeBound red rfl M _ ?_).trans ?_
    · have := maxLen_H B v (rep r') rest' [] (rep (r' - B.W)) (rep (B.W - r')) f
      simp only [List.length_replicate, List.length_nil] at this
      omega
    · simp [red, timeBound, lenBound, Prim.pad, Prim.grow]
      omega
  have hb2 : (hd rest).toNat ≤ 1 := by cases hd rest <;> simp
  rw [hb, exactTime_seq, run_dbl, exactTime_seq, run_addb, exactTime_seq, run_subs]
  have := a1 (2 * r) (by omega)
  have := s1 (2 * r + (hd rest).toNat) (by omega) rest.tail (by simp)
  have := r1 (2 * r + (hd rest).toNat) (by omega) rest.tail (by simp)
  have hW1 : r * (4 * M + 9) ≤ B.W * (4 * M + 9) := Nat.mul_le_mul_right _ hr.le
  have hW2 : (2 * r + (hd rest).toNat) * (4 * M + 9) ≤ (2 * B.W) * (4 * M + 9) :=
    Nat.mul_le_mul_right _ (by omega)
  have e : 30 * (B.W + 1) * (M + 3) = 30 * (B.W * M) + 90 * B.W + 30 * M + 90 := by ring
  have e2 : (2 * B.W) * (4 * M + 9) = 8 * (B.W * M) + 18 * B.W := by ring
  have e3 : B.W * (4 * M + 9) = 4 * (B.W * M) + 9 * B.W := by ring
  omega

/-! ### Time of the Horner phase -/

theorem snd_iterH : ∀ (j : ℕ) (a : ℕ × List Bool), (stepH^[j] a).2 = a.2.drop j
  | 0, a => by simp
  | j + 1, a => by
    rw [Function.iterate_succ_apply']
    simp only [stepH]
    rw [snd_iterH j a, List.tail_drop]

theorem horner_start (B : Bs) (hW : 0 < B.W) :
    run (.prim (.copy 14 3)) (run (.prim (.copy 13 3)) (H B [] [] [] [] [] [] [])) =
      Function.update (G B (0, B.a3)) 14 B.a3 := by
  funext t
  fin_cases t <;> simp [G, H, b9, run_prim, Prim.apply, flag, Nat.zero_mod,
    show ¬ B.W ≤ 0 by omega]

theorem horner_round (B : Bs) (hW : 0 < B.W) (j : ℕ) :
    (roundStep 14 hb)^[j] (Function.update (G B (0, B.a3)) 14 B.a3) =
      Function.update (G B (stepH^[j] (0, B.a3))) 14 (B.a3.drop j) :=
  (SigabaNeo.Circuit.Ops.ConstTM.iter_loop 14 hb (G B) stepH (fun _ => True)
    (fun a v _ => hstepH B hW a v) (fun _ _ => trivial) B.a3 (0, B.a3) trivial j).2

def Mh (B : Bs) : ℕ := Kb B + 2 * B.a3.length + 10 * B.W + 5

theorem flag_len (W p : ℕ) : (flag W p).length ≤ 1 := by unfold flag; split_ifs <;> simp

theorem time_horner (B : Bs) (hW : 0 < B.W) :
    exactTime horner (H B [] [] [] [] [] [] []) ≤
      2 * (2 * Mh B + 5) + 2 + B.a3.length * (2 * Mh B + 4 + 30 * (B.W + 1) * (Mh B + 3)) := by
  rw [horner, exactTime_seq, exactTime_seq, horner_start B hW]
  have m0 := maxLen_H B [] [] [] [] [] [] []
  have t1 := tP (.copy 13 3) (H B [] [] [] [] [] [] []) (M := Mh B) (by simp at m0; simp [Mh]; omega)
  have t2 := tP (.copy 14 3) (run (.prim (.copy 13 3)) (H B [] [] [] [] [] [] [])) (M := Mh B) (by
    rw [run_prim]
    have e : Prim.apply (.copy 13 3) (H B [] [] [] [] [] [] []) = H B [] [] B.a3 [] [] [] [] := by
      funext t; fin_cases t <;> simp [H, b9, Prim.apply]
    rw [e]
    have := maxLen_H B [] [] B.a3 [] [] [] []
    simp at this; simp [Mh]; omega)
  have t3 := tLoop 14 hb (Function.update (G B (0, B.a3)) 14 B.a3) (Mh B)
    (30 * (B.W + 1) * (Mh B + 3)) fun j hj => by
      rw [horner_round B hW j, SigabaNeo.Circuit.Ops.ConstTM.tailAt_update]
      simp only [G, H_update]
      have hr := Nat.mod_lt (stepH^[j] (0, B.a3)).1 hW
      have hs := snd_iterH j (0, B.a3)
      have hf := flag_len B.W (stepH^[j] (0, B.a3)).1
      have hm := maxLen_H B (B.a3.drop j) (rep ((stepH^[j] (0, B.a3)).1 % B.W))
        (stepH^[j] (0, B.a3)).2 [] [] [] (flag B.W (stepH^[j] (0, B.a3)).1)
      rw [hs] at hm ⊢
      simp only [List.length_replicate, List.length_nil, List.length_drop] at hm
      refine ⟨by simp only [Mh]; omega, ?_⟩
      refine time_hb B _ _ _ _ hr (Mh B) ?_
      simp only [List.length_drop, List.length_tail, Mh]
      omega
  simp only [Function.update_self] at t3
  omega

theorem cnt_seq_left {k : ℕ} (M : ℕ) (p q : Prog k) (s : Tape.Store k) :
    ComponentMachines.cnt M p s ≤ ComponentMachines.cnt M (.seq p q) s := Nat.le_add_right _ _

theorem cnt_seq_right {k : ℕ} (M : ℕ) (p q : Prog k) (s : Tape.Store k) :
    ComponentMachines.cnt M q (run p s) ≤ ComponentMachines.cnt M (.seq p q) s := Nat.le_add_left _ _

theorem cnt_hb_ge (B : Bs) (m0 : ℕ) (v rest f : List Bool) (r : ℕ) :
    B.W * (2 * m0 + 4) ≤ ComponentMachines.cnt m0 hb (H B v (rep r) rest [] [] [] f) := by
  have e : run (.prim (.copy 15 6)) (run (.prim (.copy 16 12)) (H B v (rep (2 * r + (hd rest).toNat)) rest.tail [] [] [] f)) =
      H B v (rep (2 * r + (hd rest).toNat)) rest.tail (rep B.W) (rep (2 * r + (hd rest).toNat)) [] f := by
    funext t; fin_cases t <;> simp [H, b9, run_prim, Prim.apply]
  have hl : B.W * (2 * m0 + 4) ≤ ComponentMachines.cnt m0 (.loop 15 (.prim (.tail 16)))
      (H B v (rep (2 * r + (hd rest).toNat)) rest.tail (rep B.W) (rep (2 * r + (hd rest).toNat)) [] f) := by
    rw [cnt_loop_const m0 15 _ _ (R := 2 * (m0 + 0) + 3) (fun _ _ => rfl), H_15]
    split_ifs with h
    · simp at h; simp [h]
    · simp only [List.length_replicate]; nlinarith
  rw [← e] at hl
  have h1 := cnt_seq_left m0 (.loop 15 (.prim (.tail 16)))
    (.seq (.prim (.copy 17 6)) (.seq (.prim (.copy 15 12)) (.loop 15 (.prim (.tail 17)))))
    (run (.prim (.copy 15 6)) (run (.prim (.copy 16 12)) (H B v (rep (2 * r + (hd rest).toNat)) rest.tail [] [] [] f)))
  have h2 := cnt_seq_right m0 (.prim (.copy 15 6)) (.seq (.loop 15 (.prim (.tail 16)))
    (.seq (.prim (.copy 17 6)) (.seq (.prim (.copy 15 12)) (.loop 15 (.prim (.tail 17))))))
    (run (.prim (.copy 16 12)) (H B v (rep (2 * r + (hd rest).toNat)) rest.tail [] [] [] f))
  have h3 : _ ≤ ComponentMachines.cnt m0 subs (H B v (rep (2 * r + (hd rest).toNat)) rest.tail [] [] [] f) :=
    cnt_seq_right m0 (.prim (.copy 16 12)) (.seq (.prim (.copy 15 6))
    (.seq (.loop 15 (.prim (.tail 16))) (.seq (.prim (.copy 17 6)) (.seq (.prim (.copy 15 12))
      (.loop 15 (.prim (.tail 17))))))) (H B v (rep (2 * r + (hd rest).toNat)) rest.tail [] [] [] f)
  have h4 := cnt_seq_left m0 subs red (H B v (rep (2 * r + (hd rest).toNat)) rest.tail [] [] [] f)
  have h5 := cnt_seq_right m0 addb (.seq subs red) (H B v (rep (2 * r)) rest [] [] [] f)
  have h6 := cnt_seq_right m0 dbl (.seq addb (.seq subs red)) (H B v (rep r) rest [] [] [] f)
  rw [run_addb] at h5
  rw [run_dbl] at h6
  rw [hb]
  omega

theorem horner_lower (B : Bs) (hW : 0 < B.W) (c : Fin 26) (hc : c = 3 ∨ c = 4 ∨ c = 5) :
    B.a3.length * (B.W * (2 * (H B [] [] [] [] [] [] [] c).length + 4)) ≤
      exactTime horner (H B [] [] [] [] [] [] []) := by
  have hg := maxGe_of_preserves (c := c) horner rfl (by
    rcases hc with rfl | rfl | rfl <;>
      simp [horner, hb, dbl, addb, subs, red, skip, Prog.Preserves, Prim.writes])
    (H B [] [] [] [] [] [] [])
  refine le_trans ?_ (cnt_le_exactTime _ _ hg)
  set m0 := (H B [] [] [] [] [] [] [] c).length
  have h1 := cnt_seq_right m0 (.prim (.copy 14 3)) (.loop 14 hb)
    (run (.prim (.copy 13 3)) (H B [] [] [] [] [] [] []))
  have h2 := cnt_seq_right m0 (.prim (.copy 13 3)) (.seq (.prim (.copy 14 3)) (.loop 14 hb))
    (H B [] [] [] [] [] [] [])
  rw [horner_start B hW] at h1
  have h3 : B.a3.length * (B.W * (2 * m0 + 4)) ≤
      ComponentMachines.cnt m0 (.loop 14 hb) (Function.update (G B (0, B.a3)) 14 B.a3) := by
    simp only [ComponentMachines.cnt, Function.update_self]
    split_ifs with h
    · simp [h]
    · have : ∑ _j ∈ Finset.range B.a3.length, B.W * (2 * m0 + 4) ≤
          ∑ j ∈ Finset.range B.a3.length, ((2 * m0 + 3 + ComponentMachines.cnt m0 hb (tailAt 14
            ((roundStep 14 hb)^[j] (Function.update (G B (0, B.a3)) 14 B.a3)))) + 1) :=
        Finset.sum_le_sum fun j _ => by
          rw [horner_round B hW j, SigabaNeo.Circuit.Ops.ConstTM.tailAt_update]
          simp only [G, H_update]
          have := cnt_hb_ge B m0 (B.a3.drop j).tail (stepH^[j] (0, B.a3)).2
            (flag B.W (stepH^[j] (0, B.a3)).1) ((stepH^[j] (0, B.a3)).1 % B.W)
          omega
      rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
      omega
  rw [horner]
  omega

/-! ### Time of the exponent phase -/

theorem time_negP (B : Bs) (r : ℕ) (hr : r ≤ B.W) (f : List Bool) (hf : f.length ≤ 1) (M : ℕ)
    (hM : Kb B + 2 * B.W + 4 ≤ M) :
    exactTime negP (H B [] (rep r) [] [] [] [] f) ≤ 20 * (B.W + 1) * (M + 3) := by
  have h0 := maxLen_H B [] (rep r) [] [] [] [] f
  simp only [List.length_replicate, List.length_nil] at h0
  have h1 := Prim.maxLen_apply (.cons 19 true) (H B [] (rep r) [] [] [] [] f) (L := M - 2)
    (by omega)
  have h2 := Prim.maxLen_apply (.eq 4 19 20) _ h1
  simp only [Prim.grow] at h1 h2
  have hml : MaxLe M negP (H B [] (rep r) [] [] [] [] f) :=
    ⟨SigabaNeo.Circuit.Ops.ConstTM.maxLe_prim _ _ (by omega),
      SigabaNeo.Circuit.Ops.ConstTM.maxLe_prim _ _ (by rw [run_prim]; omega),
      maxLe_of_noGrow (.seq (.ifBit 20 (.ifBlank 18 sub (.prim (.clear 12))) skip)
        (.seq (.prim (.clear 18)) (.seq (.prim (.clear 19)) (.prim (.clear 20))))) rfl _
        (by rw [run_prim, run_prim]; omega)⟩
  refine (exactTime_le_cnt _ _ hml).trans ?_
  have hc : ComponentMachines.cnt M (.loop 15 (.prim (.tail 16))) (run (.prim (.copy 15 12))
      (run (.prim (.copy 16 6)) (run (.prim (.eq 4 19 20)) (run (.prim (.cons 19 true))
        (H B [] (rep r) [] [] [] [] f))))) ≤ 2 + r * (4 * M + 7) := by
    rw [cnt_loop_const M 15 _ _ (R := 2 * (M + 0) + 3) (fun _ _ => rfl)]
    have e : run (.prim (.copy 15 12)) (run (.prim (.copy 16 6)) (run (.prim (.eq 4 19 20))
        (run (.prim (.cons 19 true)) (H B [] (rep r) [] [] [] [] f)))) 15 = rep r := by
      simp [run_prim, Prim.apply, H, b9]
    rw [e]
    split_ifs
    · omega
    · simp only [List.length_replicate]; nlinarith
  have hW : r * (4 * M + 7) ≤ B.W * (4 * M + 7) := Nat.mul_le_mul_right _ hr
  have e2 : 20 * (B.W + 1) * (M + 3) = 20 * (B.W * M) + 60 * B.W + 20 * M + 60 := by ring
  have e3 : B.W * (4 * M + 7) = 4 * (B.W * M) + 7 * B.W := by ring
  simp only [negP, sub, skip, ComponentMachines.cnt.eq_1, ComponentMachines.cnt.eq_3, ComponentMachines.cnt.eq_4,
    ComponentMachines.cnt.eq_5, Prim.pad]
  split_ifs <;> omega

/-! ### Time of the unary phase -/

theorem run_u1 (a0 a1 a2 a3 a4 a5 : List Bool) :
    run (unaryB 0 9 10 6 11) (S0 a0 a1 a2 a3 a4 a5) =
      ofList [a0, a1, a2, a3, a4, a5, rep (bitsVal a0)] := by
  rw [run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl]
  funext t; fin_cases t <;> simp

theorem run_u2 (a0 a1 a2 a3 a4 a5 : List Bool) :
    run (unaryB 1 9 10 7 11) (ofList [a0, a1, a2, a3, a4, a5, rep (bitsVal a0)] : Tape.Store 26) =
      ofList [a0, a1, a2, a3, a4, a5, rep (bitsVal a0), rep (bitsVal a1)] := by
  rw [run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl]
  funext t; fin_cases t <;> simp

theorem time_unary3 (a0 a1 a2 a3 a4 a5 : List Bool) :
    exactTime unary3 (S0 a0 a1 a2 a3 a4 a5) ≤
      20 * (a0.length + a1.length + a2.length + bitsVal a0 + bitsVal a1 + bitsVal a2 + 3) *
        (Kb (Bmk a0 a1 a2 a3 a4 a5) + 1) := by
  set K := Kb (Bmk a0 a1 a2 a3 a4 a5)
  have hK : a0.length + a1.length + a2.length + a3.length + a4.length + a5.length + bitsVal a0 +
      bitsVal a1 + bitsVal a2 = K := rfl
  rw [unary3, exactTime_seq, exactTime_seq, run_u1, run_u2]
  have b1 : maxLen (S0 a0 a1 a2 a3 a4 a5) ≤ K := maxLen_ofList_le (by simp; omega)
  have b2 : maxLen (ofList [a0, a1, a2, a3, a4, a5, rep (bitsVal a0)] : Tape.Store 26) ≤ K :=
    maxLen_ofList_le (by simp; omega)
  have b3 : maxLen (ofList [a0, a1, a2, a3, a4, a5, rep (bitsVal a0), rep (bitsVal a1)] :
      Tape.Store 26) ≤ K := maxLen_ofList_le (by simp; omega)
  have t1 := (exactTime_le_cnt _ _ (maxLe_unaryB (src := 0) (rem := 9) (cnt := 10) (dst := 6)
    (tmp := 11) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl b1 (by simp; omega))).trans
    (cnt_unaryB_le (src := 0) (rem := 9) (cnt := 10) (dst := 6) (tmp := 11) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) _ rfl rfl rfl rfl K)
  have t2 := (exactTime_le_cnt _ _ (maxLe_unaryB (src := 1) (rem := 9) (cnt := 10) (dst := 7)
    (tmp := 11) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl b2 (by simp; omega))).trans
    (cnt_unaryB_le (src := 1) (rem := 9) (cnt := 10) (dst := 7) (tmp := 11) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) _ rfl rfl rfl rfl K)
  have t3 := (exactTime_le_cnt _ _ (maxLe_unaryB (src := 2) (rem := 9) (cnt := 10) (dst := 8)
    (tmp := 11) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl b3 (by simp; omega))).trans
    (cnt_unaryB_le (src := 2) (rem := 9) (cnt := 10) (dst := 8) (tmp := 11) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) _ rfl rfl rfl rfl K)
  simp only [ofList_apply] at t1 t2 t3
  simp at t1 t2 t3
  nlinarith

/-! ### Time of the counter phase -/

theorem time_mulU (a b d : Fin 26) (ha : a ≠ 15) (hb : b ≠ 15) (hd : d ≠ 15) (had : a ≠ d)
    (hab : a ≠ b) (hbd : b ≠ d) (s : Tape.Store 26) (h15 : s 15 = []) (M : ℕ)
    (hM : maxLen s + (s a).length * (s b).length + (s b).length ≤ M) :
    exactTime (mulU a b d) s ≤
      2 + (s a).length * (2 * M + 4 + ((2 * M + 5) + (2 + (s b).length * (4 * M + 9)))) := by
  set G : ℕ → Tape.Store 26 := fun n => Function.update s d (s d ++ List.replicate n true)
  have hstep : ∀ n v, run (.seq (.prim (.copy 15 b)) (.loop 15 (.prim (.snoc d true))))
      (Function.update (G n) a v) = Function.update (G (n + (s b).length)) a v := by
    intro n v
    rw [run_seq, run_prim,
      run_loop_one 15 d (.prim (.snoc d true)) (fun l => l ++ [true]) hd.symm (fun s => rfl),
      iterate_snoc]
    funext t
    by_cases h1 : t = a
    · subst h1; simp [Prim.apply, G, Function.update_apply, ha, had]
    · by_cases h2 : t = d
      · subst h2
        simp [Prim.apply, G, Function.update_apply, hd, had.symm, hab.symm, hbd, ha, hb]
      · by_cases h3 : t = 15
        · subst h3; simp [Prim.apply, G, Function.update_apply, ha.symm, hd.symm, h15]
        · simp [Prim.apply, G, Function.update_apply, h1, h2, h3]
  have hs : s = Function.update (G 0) a (s a) := by
    funext t; by_cases h1 : t = a
    · subst h1; simp
    · simp [G, Function.update_apply, h1]
  have hround : ∀ j, (roundStep a (.seq (.prim (.copy 15 b)) (.loop 15 (.prim (.snoc d true)))))^[j] s
      = Function.update (G (0 + j * (s b).length)) a ((s a).drop j) := by
    intro j
    conv_lhs => rw [hs]
    rw [(SigabaNeo.Circuit.Ops.ConstTM.iter_loop a _ G (· + (s b).length) (fun _ => True)
      (fun n v _ => hstep n v) (fun _ _ => trivial) (s a) 0 trivial j).2, iterate_add]
  have hG : ∀ n v, n ≤ (s a).length * (s b).length → v.length ≤ (s a).length →
      maxLen (Function.update (G n) a v) ≤ maxLen s + (s a).length * (s b).length := by
    intro n v hn hv
    refine maxLen_update_le _ _ _ (maxLen_update_le _ _ _ (by omega) ?_) ?_
    · have := length_le_maxLen s d; simp; omega
    · have := length_le_maxLen s a; omega
  refine tLoop a _ s M _ fun j hj => ?_
  have hjb : (0 + j * (s b).length) ≤ (s a).length * (s b).length := by
    rw [zero_add]; exact Nat.mul_le_mul_right _ hj.le
  rw [hround j, SigabaNeo.Circuit.Ops.ConstTM.tailAt_update]
  refine ⟨(hG _ _ hjb (by simp)).trans (by omega), ?_⟩
  set X := Function.update (G (0 + j * (s b).length)) a ((s a).drop j).tail
  have hX : maxLen X ≤ maxLen s + (s a).length * (s b).length := hG _ _ hjb (by simp)
  rw [exactTime_seq]
  have t1 := tP (.copy 15 b) X (M := M) (by omega)
  have hY : run (.prim (.copy 15 b)) X 15 = s b := by
    simp [X, run_prim, Prim.apply, G, Function.update_apply, hab.symm, hbd]
  have t2 := tL 15 (.snoc d true) (run (.prim (.copy 15 b)) X) (M := M) (by
    rw [hY, run_prim]
    have := Prim.maxLen_apply (.copy 15 b) X hX
    simp only [Prim.grow] at this
    omega)
  rw [hY] at t2
  omega

theorem maxLen_Q (B : Bs) (a12 a15 a16 a21 a22 a25 : List Bool) :
    maxLen (Q B a12 a15 a16 a21 a22 a25) ≤
      Kb B + (a12.length + a15.length + a16.length + a21.length + a22.length + a25.length) := by
  have := maxLen_base B [[], [], [], a12, [], [], a15, a16, [], [], [], [], a21, a22, [], [], a25]
  simp only [Q]
  simp at this
  omega

@[simp] theorem Q_8 (B : Bs) (a12 a15 a16 a21 a22 a25 : List Bool) :
    Q B a12 a15 a16 a21 a22 a25 8 = rep B.w := by simp [Q, b9]
@[simp] theorem Q_15 (B : Bs) (a12 a15 a16 a21 a22 a25 : List Bool) :
    Q B a12 a15 a16 a21 a22 a25 15 = a15 := by simp [Q, b9]
@[simp] theorem Q_16 (B : Bs) (a12 a15 a16 a21 a22 a25 : List Bool) :
    Q B a12 a15 a16 a21 a22 a25 16 = a16 := by simp [Q, b9]
@[simp] theorem Q_21 (B : Bs) (a12 a15 a16 a21 a22 a25 : List Bool) :
    Q B a12 a15 a16 a21 a22 a25 21 = a21 := by simp [Q, b9]
@[simp] theorem Q_25 (B : Bs) (a12 a15 a16 a21 a22 a25 : List Bool) :
    Q B a12 a15 a16 a21 a22 a25 25 = a25 := by simp [Q, b9]

def Mq (B : Bs) : ℕ := Kb B + 6 * B.W + 3 * (B.m * B.w) + 3 * (B.W * (B.m * B.w)) + B.m + B.w + 4

theorem time_build (B : Bs) (e : ℕ) (he : e ≤ B.W) :
    exactTime build (H B [] (rep e) [] [] [] [] []) ≤
      40 * (B.m + B.W + B.m * B.w + B.W * (B.m * B.w) + 1) * (Mq B + 3) := by
  have e1 : run (.prim (.copy 25 7)) (Q B (rep e) [] [] [] [] []) = Q B (rep e) [] [] [] [] (rep B.m) := by
    funext t; fin_cases t <;> simp [Q, b9, run_prim, Prim.apply]
  have e3 : run (.prim (.copy 16 6)) (Q B (rep e) [] [] (rep (B.m * B.w)) [] []) =
      Q B (rep e) [] (rep B.W) (rep (B.m * B.w)) [] [] := by
    funext t; fin_cases t <;> simp [Q, b9, run_prim, Prim.apply]
  have e4 : run (.prim (.copy 15 12)) (Q B (rep e) [] (rep B.W) (rep (B.m * B.w)) [] []) =
      Q B (rep e) (rep e) (rep B.W) (rep (B.m * B.w)) [] [] := by
    funext t; fin_cases t <;> simp [Q, b9, run_prim, Prim.apply]
  have e5 : run (.loop 15 (.prim (.tail 16))) (Q B (rep e) (rep e) (rep B.W) (rep (B.m * B.w)) [] []) =
      Q B (rep e) [] (rep (B.W - e)) (rep (B.m * B.w)) [] [] := by
    rw [run_loop_one 15 16 (.prim (.tail 16)) List.tail (by decide) (fun s => rfl), iterate_tail]
    funext t; fin_cases t <;> simp [Q, b9, List.drop_replicate]
  have e7 : run (.prim (.copy 16 12)) (Q B (rep e) [] [] (rep (B.m * B.w)) (rep ((B.W - e) * (B.m * B.w))) []) =
      Q B (rep e) [] (rep e) (rep (B.m * B.w)) (rep ((B.W - e) * (B.m * B.w))) [] := by
    funext t; fin_cases t <;> simp [Q, b9, run_prim, Prim.apply]
  rw [H_Q, build, exactTime_seq, e1, exactTime_seq, run_mulMW, exactTime_seq, e3, exactTime_seq,
    e4, exactTime_seq, e5, exactTime_seq, run_mulC, exactTime_seq, e7]
  have hc : (B.W - e) * (B.m * B.w) ≤ B.W * (B.m * B.w) := Nat.mul_le_mul_right _ (by omega)
  have hc' : e * (B.m * B.w) ≤ B.W * (B.m * B.w) := Nat.mul_le_mul_right _ he
  have q0 := maxLen_Q B (rep e) [] [] [] [] []
  have q1 := maxLen_Q B (rep e) [] [] [] [] (rep B.m)
  have q2 := maxLen_Q B (rep e) [] [] (rep (B.m * B.w)) [] []
  have q3 := maxLen_Q B (rep e) [] (rep B.W) (rep (B.m * B.w)) [] []
  have q4 := maxLen_Q B (rep e) (rep e) (rep B.W) (rep (B.m * B.w)) [] []
  have q5 := maxLen_Q B (rep e) [] (rep (B.W - e)) (rep (B.m * B.w)) [] []
  have q6 := maxLen_Q B (rep e) [] [] (rep (B.m * B.w)) (rep ((B.W - e) * (B.m * B.w))) []
  have q7 := maxLen_Q B (rep e) [] (rep e) (rep (B.m * B.w)) (rep ((B.W - e) * (B.m * B.w))) []
  simp only [List.length_replicate, List.length_nil] at q0 q1 q2 q3 q4 q5 q6 q7
  have hM : Kb B + 6 * B.W + 3 * (B.m * B.w) + 3 * (B.W * (B.m * B.w)) + B.m + B.w + 4 ≤ Mq B := le_refl _
  generalize Mq B = M at hM ⊢
  have t1 := tP (.copy 25 7) (Q B (rep e) [] [] [] [] []) (M := M) (by omega)
  have t2 := time_mulU 25 8 21 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (Q B (rep e) [] [] [] [] (rep B.m)) (Q_15 ..) M (by
      simp only [Q_25, Q_8, List.length_replicate]; omega)
  have t3 := tP (.copy 16 6) (Q B (rep e) [] [] (rep (B.m * B.w)) [] []) (M := M) (by omega)
  have t4 := tP (.copy 15 12) (Q B (rep e) [] (rep B.W) (rep (B.m * B.w)) [] []) (M := M) (by omega)
  have t5 := tL 15 (.tail 16) (Q B (rep e) (rep e) (rep B.W) (rep (B.m * B.w)) [] []) (M := M) (by
    simp only [Q_15, List.length_replicate]; omega)
  have t6 := time_mulU 16 21 22 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (Q B (rep e) [] (rep (B.W - e)) (rep (B.m * B.w)) [] []) (Q_15 ..) M (by
      simp only [Q_16, Q_21, List.length_replicate]; omega)
  have t7 := tP (.copy 16 12) (Q B (rep e) [] [] (rep (B.m * B.w)) (rep ((B.W - e) * (B.m * B.w))) []) (M := M) (by omega)
  have t8 := time_mulU 16 21 25 (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (Q B (rep e) [] (rep e) (rep (B.m * B.w)) (rep ((B.W - e) * (B.m * B.w))) []) (Q_15 ..) M (by
      simp only [Q_16, Q_21, List.length_replicate]; omega)
  simp only [Q_25, Q_8, Q_15, Q_16, Q_21, List.length_replicate] at t2 t5 t6 t8
  have a1 : B.m * (B.w * (4 * M + 9)) = (B.m * B.w) * (4 * M + 9) := by rw [← Nat.mul_assoc]
  have a2 : (B.W - e) * ((B.m * B.w) * (4 * M + 9)) ≤ B.W * (B.m * B.w) * (4 * M + 9) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hc
  have a3 : e * ((B.m * B.w) * (4 * M + 9)) ≤ B.W * (B.m * B.w) * (4 * M + 9) := by
    rw [← Nat.mul_assoc]; exact Nat.mul_le_mul_right _ hc'
  have a4 : (B.W - e) * (2 * M + 4 + (2 * M + 5 + 2)) ≤ B.W * (4 * M + 11) :=
    Nat.mul_le_mul (by omega) (by omega)
  have a5 : e * (2 * M + 4 + (2 * M + 5 + 2)) ≤ B.W * (4 * M + 11) := Nat.mul_le_mul he (by omega)
  have a6 : e * (4 * M + 9) ≤ B.W * (4 * M + 11) := Nat.mul_le_mul he (by omega)
  have a7 : B.m * (2 * M + 4 + (2 * M + 5 + 2)) = B.m * (4 * M + 11) := by ring_nf
  have fin : 40 * (B.m + B.W + B.m * B.w + B.W * (B.m * B.w) + 1) * (M + 3) =
      40 * (B.m * M) + 120 * B.m + 40 * (B.W * M) + 120 * B.W + 40 * ((B.m * B.w) * M) + 120 * (B.m * B.w) +
        40 * (B.W * (B.m * B.w) * M) + 120 * (B.W * (B.m * B.w)) + 40 * M + 120 := by ring
  have g1 : B.W * (4 * M + 11) = 4 * (B.W * M) + 11 * B.W := by ring
  have g2 : B.m * (4 * M + 11) = 4 * (B.m * M) + 11 * B.m := by ring
  have g3 : (B.m * B.w) * (4 * M + 9) = 4 * ((B.m * B.w) * M) + 9 * (B.m * B.w) := by ring
  have g4 : B.W * (B.m * B.w) * (4 * M + 9) = 4 * (B.W * (B.m * B.w) * M) + 9 * (B.W * (B.m * B.w)) := by ring
  have hx : B.m * (2 * M + 4 + (2 * M + 5 + (2 + B.w * (4 * M + 9)))) =
      4 * (B.m * M) + 11 * B.m + 4 * (B.m * B.w * M) + 9 * (B.m * B.w) := by ring
  have hb1 : (B.W - e) * (2 * M + 4 + (2 * M + 5 + (2 + B.m * B.w * (4 * M + 9)))) ≤
      4 * (B.W * M) + 11 * B.W + 4 * (B.W * (B.m * B.w) * M) + 9 * (B.W * (B.m * B.w)) :=
    calc _ ≤ B.W * (2 * M + 4 + (2 * M + 5 + (2 + B.m * B.w * (4 * M + 9)))) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = _ := by ring
  have hd1 : e * (2 * M + 4 + (2 * M + 5 + (2 + B.m * B.w * (4 * M + 9)))) ≤
      4 * (B.W * M) + 11 * B.W + 4 * (B.W * (B.m * B.w) * M) + 9 * (B.W * (B.m * B.w)) :=
    calc _ ≤ B.W * (2 * M + 4 + (2 * M + 5 + (2 + B.m * B.w * (4 * M + 9)))) :=
          Nat.mul_le_mul_right _ he
      _ = _ := by ring
  have hz : e * (4 * M + 9) ≤ 4 * (B.W * M) + 9 * B.W :=
    calc _ ≤ B.W * (4 * M + 9) := Nat.mul_le_mul_right _ he
      _ = _ := by ring
  omega

/-! ### Time of the rotation phase -/

theorem maxLen_Rt (B : Bs) (a12 a21 a22 a25 a15 a23 a24 : List Bool) :
    maxLen (Rt B a12 a21 a22 a25 a15 a23 a24) ≤
      Kb B + (a12.length + a15.length + a21.length + a22.length + a23.length + a24.length +
        a25.length) := by
  have := maxLen_base B [[], [], [], a12, [], [], a15, [], [], [], [], [], a21, a22, a23, a24, a25]
  simp only [Rt]
  simp at this
  omega

@[simp] theorem Rt_15 (B : Bs) (a12 a21 a22 a25 a15 a23 a24 : List Bool) :
    Rt B a12 a21 a22 a25 a15 a23 a24 15 = a15 := by simp [Rt, b9]
@[simp] theorem Rt_25 (B : Bs) (a12 a21 a22 a25 a15 a23 a24 : List Bool) :
    Rt B a12 a21 a22 a25 a15 a23 a24 25 = a25 := by simp [Rt, b9]

theorem cnt_seq {k : ℕ} (M : ℕ) (p q : Prog k) (s : Tape.Store k) :
    ComponentMachines.cnt M (.seq p q) s = ComponentMachines.cnt M p s + ComponentMachines.cnt M q (run p s) := rfl

theorem cnt_loop_ge {k : ℕ} (M : ℕ) (i : Fin k) (body : Prog k) (s : Tape.Store k) :
    (s i).length * (2 * M + 4) ≤ ComponentMachines.cnt M (.loop i body) s := by
  simp only [ComponentMachines.cnt]
  split_ifs with h
  · simp [h]
  · have : ∑ _j ∈ Finset.range (s i).length, (2 * M + 4) ≤
        ∑ j ∈ Finset.range (s i).length, ((2 * M + 3 + ComponentMachines.cnt M body
          (tailAt i ((roundStep i body)^[j] s))) + 1) :=
      Finset.sum_le_sum fun j _ => by omega
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
    omega

section RotStores

variable (B : Bs) (a12 a21 a25 : List Bool) (c : ℕ)

theorem rot_e1 : run (.prim (.copy 15 22)) (run (.prim (.copy 24 5)) (run (.prim (.copy 23 5))
    (Rt B a12 a21 (rep c) a25 [] [] []))) = Rt B a12 a21 (rep c) a25 (rep c) B.a5 B.a5 := by
  funext t; fin_cases t <;> simp [Rt, b9, run_prim, Prim.apply]

theorem rot_e2 : run (.loop 15 (.prim (.tail 23))) (Rt B a12 a21 (rep c) a25 (rep c) B.a5 B.a5) =
    Rt B a12 a21 (rep c) a25 [] (B.a5.drop c) B.a5 := by
  rw [run_loop_one 15 23 (.prim (.tail 23)) List.tail (by decide) (fun s => rfl), iterate_tail]
  funext t; fin_cases t <;> simp [Rt, b9]

theorem rot_e3 : run (.prim (.copy 15 22)) (Rt B a12 a21 (rep c) a25 [] (B.a5.drop c) B.a5) =
    Function.update ((fun a : List Bool × List Bool => Rt B a12 a21 (rep c) a25 [] a.1 a.2)
      (B.a5.drop c, B.a5)) 15 (rep c) := by
  funext t; fin_cases t <;> simp [Rt, b9, run_prim, Prim.apply]

theorem rot_step (a : List Bool × List Bool) (v : List Bool) :
    run (.seq (.prim (.snocHead 23 24)) (.prim (.tail 24)))
      (Function.update (Rt B a12 a21 (rep c) a25 [] a.1 a.2) 15 v) =
      Function.update (Rt B a12 a21 (rep c) a25 [] (a.1 ++ a.2.take 1) a.2.tail) 15 v := by
  funext t; fin_cases t <;> simp [Rt, b9, run_seq, run_prim, Prim.apply]

theorem rot_e4 : run (.loop 15 (.seq (.prim (.snocHead 23 24)) (.prim (.tail 24))))
    (Function.update (Rt B a12 a21 (rep c) a25 [] (B.a5.drop c) B.a5) 15 (rep c)) =
    Rt B a12 a21 (rep c) a25 [] (B.a5.drop c ++ B.a5.take c) (B.a5.drop c) := by
  rw [run_loop_iter 15 _ (fun a : List Bool × List Bool => Rt B a12 a21 (rep c) a25 [] a.1 a.2)
    (fun a => (a.1 ++ a.2.take 1, a.2.tail)) (fun _ => True) (fun a v _ => rot_step B a12 a21 a25 c a v)
    (fun _ _ => trivial) _ (B.a5.drop c, B.a5) trivial, List.length_replicate, iter_move]
  funext t; fin_cases t <;> simp [Rt, b9]

end RotStores

theorem time_move (X : Tape.Store 26) (M : ℕ) (h : maxLen X + 1 ≤ M) :
    exactTime (.seq (.prim (.snocHead 23 24)) (.prim (.tail 24))) X ≤ 2 * (2 * M + 5) := by
  rw [exactTime_seq]
  have r1 := tP (.snocHead 23 24) X (M := M) (by omega)
  have r2 := tP (.tail 24) (run (.prim (.snocHead 23 24)) X) (M := M) (by
    rw [run_prim]
    have := Prim.maxLen_apply (.snocHead 23 24) X (le_refl _)
    simp only [Prim.grow] at this
    omega)
  omega

theorem time_rot (B : Bs) (e c : ℕ) (hc : c ≤ B.a5.length) (M : ℕ)
    (hM : Kb B + e + 3 * B.a5.length + 2 * c + B.m * B.w + 2 * (e * (B.m * B.w)) + 2 ≤ M) :
    exactTime rot (Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] [] []) ≤
      10 * (2 * M + 5) + 6 + (2 * c + e * (B.m * B.w)) * (4 * M + 9 + 2 * (2 * M + 5)) := by
  have m0 := maxLen_Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] [] []
  have m1 := maxLen_Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) (rep c) B.a5 B.a5
  have m2 := maxLen_Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] (B.a5.drop c) B.a5
  have m3 := maxLen_Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) (rep c) (B.a5.drop c) B.a5
  have m4 := maxLen_Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] (B.a5.drop c ++ B.a5.take c) (B.a5.drop c)
  simp only [List.length_replicate, List.length_nil, List.length_drop,
    List.length_append, List.length_take] at m0 m1 m2 m3 m4
  have hmin : min c B.a5.length = c := by omega
  rw [hmin] at m4
  have s1 : run (.prim (.copy 23 5)) (Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] [] []) = Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] B.a5 [] := by
    funext t; fin_cases t <;> simp [Rt, b9, run_prim, Prim.apply]
  have s2 : run (.prim (.copy 24 5)) (Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] B.a5 []) = Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] B.a5 B.a5 := by
    funext t; fin_cases t <;> simp [Rt, b9, run_prim, Prim.apply]
  have s3 : run (.prim (.copy 15 22)) (Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] B.a5 B.a5) = Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) (rep c) B.a5 B.a5 := by
    funext t; fin_cases t <;> simp [Rt, b9, run_prim, Prim.apply]
  have m5 := maxLen_Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] B.a5 []
  have m6 := maxLen_Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] B.a5 B.a5
  simp only [List.length_replicate, List.length_nil] at m5 m6
  simp only [rot, exactTime_seq]
  rw [s1, s2, s3, rot_e2]
  have r3 := rot_e3 B (rep e) (rep (B.m * B.w)) (rep (e * (B.m * B.w))) c
  simp only at r3
  rw [r3, rot_e4]
  have p1 := tP (.copy 23 5) (Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] [] []) (M := M) (by omega)
  have p2 := tP (.copy 24 5) (Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] B.a5 []) (M := M) (by omega)
  have p3 := tP (.copy 15 22) (Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] B.a5 B.a5) (M := M) (by omega)
  have p4 := tL 15 (.tail 23) (Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) (rep c) B.a5 B.a5) (M := M) (by
    rw [Rt_15, List.length_replicate]; omega)
  rw [Rt_15, List.length_replicate] at p4
  have p5 := tP (.copy 15 22) (Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] (B.a5.drop c) B.a5) (M := M) (by omega)
  have p6 := tLoop 15 (.seq (.prim (.snocHead 23 24)) (.prim (.tail 24)))
    (Function.update (Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] (B.a5.drop c) B.a5) 15 (rep c)) M
    (2 * (2 * M + 5)) fun j hj => by
      simp only [Function.update_self, List.length_replicate] at hj
      have hit := (SigabaNeo.Circuit.Ops.ConstTM.iter_loop 15 _
        (fun a : List Bool × List Bool => Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] a.1 a.2)
        (fun a => (a.1 ++ a.2.take 1, a.2.tail)) (fun _ => True)
        (fun a v _ => rot_step B (rep e) (rep (B.m * B.w)) (rep (e * (B.m * B.w))) c a v) (fun _ _ => trivial) (rep c)
        (B.a5.drop c, B.a5) trivial j).2
      simp only at hit
      rw [hit, iter_move, SigabaNeo.Circuit.Ops.ConstTM.tailAt_update]
      dsimp only
      have mj := maxLen_Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] (B.a5.drop c ++ B.a5.take j) (B.a5.drop j)
      simp only [List.length_replicate, List.length_nil, List.length_drop,
        List.length_append, List.length_take] at mj
      have hmj : min j B.a5.length = j := by omega
      rw [hmj] at mj
      have hu : ∀ v : List Bool, v.length ≤ c → maxLen (Function.update (Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) []
          (B.a5.drop c ++ B.a5.take j) (B.a5.drop j)) 15 v) + 1 ≤ M := by
        intro v hv
        have := maxLen_update_le (Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) []
          (B.a5.drop c ++ B.a5.take j) (B.a5.drop j)) 15 v (L := M - 1) (by omega) (by omega)
        omega
      refine ⟨by have := hu ((rep c).drop j) (by simp); omega, ?_⟩
      have hq := hu ((rep c).drop j).tail (by
        simp only [List.length_tail, List.length_drop, List.length_replicate]; omega)
      exact time_move _ M (by omega)
  simp only [Function.update_self, List.length_replicate] at p6
  have p7 := tL 25 (.clear 17) (Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] (B.a5.drop c ++ B.a5.take c)
    (B.a5.drop c)) (M := M) (by rw [Rt_25]; simp only [List.length_replicate]; omega)
  rw [Rt_25] at p7
  simp only [List.length_replicate] at p7
  simp only [skip]
  have f1 : (2 * c + e * (B.m * B.w)) * (4 * M + 9 + 2 * (2 * M + 5)) =
      16 * (c * M) + 38 * c + 8 * (e * (B.m * B.w) * M) + 19 * (e * (B.m * B.w)) := by ring
  have f2 : c * (4 * M + 9) = 4 * (c * M) + 9 * c := by ring
  have f3 : c * (2 * M + 4 + 2 * (2 * M + 5)) = 6 * (c * M) + 14 * c := by ring
  have f4 : e * (B.m * B.w) * (4 * M + 9) = 4 * (e * (B.m * B.w) * M) + 9 * (e * (B.m * B.w)) := by
    ring
  omega

theorem rot_lower (B : Bs) (e c : ℕ) (c0 : Fin 26) (hc0 : c0 = 3 ∨ c0 = 4 ∨ c0 = 5) :
    (2 * c + e * (B.m * B.w)) * (2 * ((Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] [] []) c0).length + 4) ≤ exactTime rot (Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] [] []) := by
  have hg := maxGe_of_preserves (c := c0) rot rfl (by
    rcases hc0 with rfl | rfl | rfl <;> simp [rot, skip, Prog.Preserves, Prim.writes]) (Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] [] [])
  refine le_trans ?_ (cnt_le_exactTime _ _ hg)
  set m0 := ((Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] [] []) c0).length
  have s1 : run (.prim (.copy 23 5)) (Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] [] []) = Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] B.a5 [] := by
    funext t; fin_cases t <;> simp [Rt, b9, run_prim, Prim.apply]
  have s2 : run (.prim (.copy 24 5)) (Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] B.a5 []) = Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] B.a5 B.a5 := by
    funext t; fin_cases t <;> simp [Rt, b9, run_prim, Prim.apply]
  have s3 : run (.prim (.copy 15 22)) (Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] B.a5 B.a5) = Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) (rep c) B.a5 B.a5 := by
    funext t; fin_cases t <;> simp [Rt, b9, run_prim, Prim.apply]
  have r3 := rot_e3 B (rep e) (rep (B.m * B.w)) (rep (e * (B.m * B.w))) c
  simp only at r3
  simp only [rot, cnt_seq]
  rw [s1, s2, s3, rot_e2, r3, rot_e4]
  have l1 := cnt_loop_ge m0 15 (.prim (.tail 23)) (Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) (rep c) B.a5 B.a5)
  have l2 := cnt_loop_ge m0 15 (.seq (.prim (.snocHead 23 24)) (.prim (.tail 24)))
    (Function.update (Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] (B.a5.drop c) B.a5) 15 (rep c))
  have l3 := cnt_loop_ge m0 25 skip (Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] (B.a5.drop c ++ B.a5.take c) (B.a5.drop c))
  simp only [Rt_15, Rt_25, Function.update_self, List.length_replicate] at l1 l2 l3
  have : (2 * c + e * (B.m * B.w)) * (2 * m0 + 4) =
      c * (2 * m0 + 4) + c * (2 * m0 + 4) + e * (B.m * B.w) * (2 * m0 + 4) := by ring
  omega

theorem eRes_le (W r : ℕ) (f a4 : List Bool) (hr : r < W) : eRes W r f a4 ≤ W := by
  unfold eRes; split_ifs <;> omega

/-! ### Time of the program -/

section Total

variable (a0 a1 a2 a3 a4 a5 : List Bool)

/-- The stores along the run, and the time as the sum of the phases. -/
theorem time_split (hW : 0 < bitsVal a0) :
    exactTime prog (S0 a0 a1 a2 a3 a4 a5) =
      exactTime unary3 (S0 a0 a1 a2 a3 a4 a5) +
      (exactTime horner (H (Bmk a0 a1 a2 a3 a4 a5) [] [] [] [] [] [] []) +
      (exactTime negP (H (Bmk a0 a1 a2 a3 a4 a5) [] (rep (bitsVal a3 % bitsVal a0)) [] [] [] []
        (flag (bitsVal a0) (bitsVal a3))) +
      (exactTime build (H (Bmk a0 a1 a2 a3 a4 a5) [] (rep (eP a0 a3 a4)) [] [] [] [] []) +
      (exactTime rot (Rt (Bmk a0 a1 a2 a3 a4 a5) (rep (eP a0 a3 a4)) (rep (bitsVal a1 * bitsVal a2))
        (rep (cP a0 a1 a2 a3 a4)) (rep (eP a0 a3 a4 * (bitsVal a1 * bitsVal a2))) [] [] []) +
      exactTime finB (Rt (Bmk a0 a1 a2 a3 a4 a5) (rep (eP a0 a3 a4)) (rep (bitsVal a1 * bitsVal a2))
        (rep (cP a0 a1 a2 a3 a4)) [] [] (a5.drop (cP a0 a1 a2 a3 a4) ++ a5.take (cP a0 a1 a2 a3 a4))
        (a5.drop (cP a0 a1 a2 a3 a4))))))) := by
  simp only [prog, partA, exactTime_seq, run_seq]
  rw [run_unary3, run_horner _ hW, run_negP _ _ _ (flag_cases _ _), run_build, Q_Rt, run_rot]
  simp only [Bmk, eP, cP, Nat.add_assoc]

end Total

/-! ### Bounds on the phases -/

theorem time_finB (B : Bs) (e c M : ℕ)
    (hM : Kb B + e + B.m * B.w + c + 2 * B.a5.length ≤ M) :
    exactTime finB (Rt B (rep e) (rep (B.m * B.w)) (rep c) [] [] (B.a5.drop c ++ B.a5.take c)
      (B.a5.drop c)) ≤ 14 * (2 * (M + 14) + 3) := by
  have h := maxLen_Rt B (rep e) (rep (B.m * B.w)) (rep c) [] [] (B.a5.drop c ++ B.a5.take c)
    (B.a5.drop c)
  simp only [List.length_replicate, List.length_append, List.length_drop, List.length_take,
    List.length_nil] at h
  unfold finB
  refine (exactTime_line_le _ _ _ (L := M) (by omega)).trans ?_
  simp only [List.length_cons, List.length_nil]
  omega

theorem upper_B (B : Bs) (e c r : ℕ) (f : List Bool) (T0 : ℕ) (hW : 1 ≤ B.W) (hm : 1 ≤ B.m)
    (hw : 1 ≤ B.w) (h0 : B.a0.length ≤ B.W) (h1 : B.a1.length ≤ B.m) (h2 : B.a2.length ≤ B.w)
    (h5 : B.a5.length = B.W * (B.m * B.w)) (he : e ≤ B.W) (hc : c = (B.W - e) * (B.m * B.w))
    (hr : r ≤ B.W) (hf : f.length ≤ 1)
    (hT0 : T0 ≤ 20 * (B.a0.length + B.a1.length + B.a2.length + B.W + B.m + B.w + 3) *
      (Kb B + 1)) :
    T0 + (exactTime horner (H B [] [] [] [] [] [] []) +
      (exactTime negP (H B [] (rep r) [] [] [] [] f) +
      (exactTime build (H B [] (rep e) [] [] [] [] []) +
      (exactTime rot (Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] [] []) +
      exactTime finB (Rt B (rep e) (rep (B.m * B.w)) (rep c) [] [] (B.a5.drop c ++ B.a5.take c)
        (B.a5.drop c)))))) ≤
    20000 * ((B.W * (B.m * B.w) + B.W * B.a3.length) *
      (B.W * (B.m * B.w) + B.a3.length + B.a4.length + 1)) := by
  obtain ⟨L, hL⟩ : ∃ L, L = B.W * (B.m * B.w) := ⟨_, rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z, Z = L + B.a3.length + B.a4.length + 1 := ⟨_, rfl⟩
  rw [← hL, ← hZ]
  have hmw : B.m ≤ B.m * B.w := Nat.le_mul_of_pos_right _ hw
  have hwm : B.w ≤ B.m * B.w := Nat.le_mul_of_pos_left _ hm
  have hWL : B.W ≤ L := hL ▸ Nat.le_mul_of_pos_right _ (by omega)
  have hmwL : B.m * B.w ≤ L := hL ▸ Nat.le_mul_of_pos_left _ hW
  have heL : e * (B.m * B.w) ≤ L := hL ▸ Nat.mul_le_mul_right _ he
  have hce : c + e * (B.m * B.w) = L := by
    rw [hL, hc, ← Nat.add_mul, Nat.sub_add_cancel he]
  have hK : Kb B ≤ 7 * L + B.a3.length + B.a4.length := by simp only [Kb]; omega
  have hZL : Z ≤ L * Z := Nat.le_mul_of_pos_left _ (by omega)
  have hZW : Z ≤ B.W * Z := Nat.le_mul_of_pos_left _ hW
  -- unary
  have pU : 20 * (B.a0.length + B.a1.length + B.a2.length + B.W + B.m + B.w + 3) * (Kb B + 1) ≤
      1260 * (L * Z) :=
    calc _ ≤ 20 * (9 * L) * (7 * Z) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 20 (by omega)) (by omega)
      _ = 1260 * (L * Z) := by ring
  -- Horner
  have tH := time_horner B (by omega)
  have hMh : Mh B + 3 ≤ 20 * Z := by simp only [Mh]; omega
  have pH1 : 30 * (B.W + 1) * (Mh B + 3) ≤ 1200 * (B.W * Z) :=
    calc _ ≤ 30 * (2 * B.W) * (20 * Z) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 30 (by omega)) hMh
      _ = 1200 * (B.W * Z) := by ring
  have pH2 : B.a3.length * (2 * Mh B + 4 + 30 * (B.W + 1) * (Mh B + 3)) ≤
      1240 * (B.W * B.a3.length * Z) :=
    calc _ ≤ B.a3.length * (1240 * (B.W * Z)) := Nat.mul_le_mul_left _ (by omega)
      _ = 1240 * (B.W * B.a3.length * Z) := by ring
  -- exponent
  obtain ⟨MN, hMN⟩ : ∃ M, M = Kb B + 2 * B.W + 4 := ⟨_, rfl⟩
  have tN := time_negP B r hr f hf MN hMN.ge
  have pN : 20 * (B.W + 1) * (MN + 3) ≤ 360 * (L * Z) :=
    calc _ ≤ 20 * (2 * L) * (9 * Z) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 20 (by omega)) (by omega)
      _ = 360 * (L * Z) := by ring
  -- counters
  have tB := time_build B e he
  have pB : 40 * (B.m + B.W + B.m * B.w + B.W * (B.m * B.w) + 1) * (Mq B + 3) ≤
      4200 * (L * Z) :=
    calc _ ≤ 40 * (5 * L) * (21 * Z) :=
          Nat.mul_le_mul (Nat.mul_le_mul_left 40 (by omega)) (by simp only [Mq]; omega)
      _ = 4200 * (L * Z) := by ring
  -- rotation
  have hcL : c ≤ B.a5.length := by omega
  obtain ⟨MR, hMR⟩ : ∃ M, M = Kb B + e + 3 * B.a5.length + 2 * c + B.m * B.w +
      2 * (e * (B.m * B.w)) + 2 := ⟨_, rfl⟩
  have tR := time_rot B e c hcL MR hMR.ge
  have pR : (2 * c + e * (B.m * B.w)) * (4 * MR + 9 + 2 * (2 * MR + 5)) ≤ 441 * (L * Z) :=
    calc _ ≤ (3 * L) * (147 * Z) := Nat.mul_le_mul (by omega) (by omega)
      _ = 441 * (L * Z) := by ring
  -- clean-up
  obtain ⟨MF, hMF⟩ : ∃ M, M = Kb B + e + B.m * B.w + c + 2 * B.a5.length := ⟨_, rfl⟩
  have tF := time_finB B e c MF hMF.ge
  have hsum : (L + B.W * B.a3.length) * Z = L * Z + B.W * B.a3.length * Z := by ring
  omega

theorem lower_B (B : Bs) (e c : ℕ) (hW : 1 ≤ B.W) (h5 : B.a5.length = B.W * (B.m * B.w))
    (he : e ≤ B.W) (hc : c = (B.W - e) * (B.m * B.w)) :
    (B.W * (B.m * B.w) + B.W * B.a3.length) * (B.W * (B.m * B.w) + B.a3.length + B.a4.length) ≤
      2 * (exactTime horner (H B [] [] [] [] [] [] []) +
        exactTime rot (Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] [] [])) := by
  obtain ⟨L, hL⟩ : ∃ L, L = B.W * (B.m * B.w) := ⟨_, rfl⟩
  rw [← hL]
  rw [← hL] at h5
  have hce : c + e * (B.m * B.w) = L := by
    rw [hL, hc, ← Nat.add_mul, Nat.sub_add_cancel he]
  have g3 := horner_lower B hW 3 (Or.inl rfl)
  have g4 := horner_lower B hW 4 (Or.inr (Or.inl rfl))
  have g5 := horner_lower B hW 5 (Or.inr (Or.inr rfl))
  have r3 := rot_lower B e c 3 (Or.inl rfl)
  have r4 := rot_lower B e c 4 (Or.inr (Or.inl rfl))
  have r5 := rot_lower B e c 5 (Or.inr (Or.inr rfl))
  have l3 : (H B [] [] [] [] [] [] [] 3).length = B.a3.length := rfl
  have l4 : (H B [] [] [] [] [] [] [] 4).length = B.a4.length := rfl
  have l5 : (H B [] [] [] [] [] [] [] 5).length = B.a5.length := rfl
  have k3 : (Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] [] [] 3).length =
    B.a3.length := rfl
  have k4 : (Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] [] [] 4).length =
    B.a4.length := rfl
  have k5 : (Rt B (rep e) (rep (B.m * B.w)) (rep c) (rep (e * (B.m * B.w))) [] [] [] 5).length =
    B.a5.length := rfl
  rw [l3] at g3; rw [l4] at g4; rw [l5, h5] at g5
  rw [k3] at r3; rw [k4] at r4; rw [k5, h5] at r5
  have m3 := Nat.mul_le_mul_right (2 * B.a3.length + 4)
    (show L ≤ 2 * c + e * (B.m * B.w) by omega)
  have m4 := Nat.mul_le_mul_right (2 * B.a4.length + 4)
    (show L ≤ 2 * c + e * (B.m * B.w) by omega)
  have m5 := Nat.mul_le_mul_right (2 * L + 4) (show L ≤ 2 * c + e * (B.m * B.w) by omega)
  have e3 : B.a3.length * (B.W * (2 * B.a3.length + 4)) =
    2 * (B.W * B.a3.length * B.a3.length) + 4 * (B.W * B.a3.length) := by ring
  have e4 : B.a3.length * (B.W * (2 * B.a4.length + 4)) =
    2 * (B.W * B.a3.length * B.a4.length) + 4 * (B.W * B.a3.length) := by ring
  have e5 : B.a3.length * (B.W * (2 * L + 4)) =
    2 * (B.W * B.a3.length * L) + 4 * (B.W * B.a3.length) := by ring
  have f3 : L * (2 * B.a3.length + 4) = 2 * (L * B.a3.length) + 4 * L := by ring
  have f4 : L * (2 * B.a4.length + 4) = 2 * (L * B.a4.length) + 4 * L := by ring
  have f5 : L * (2 * L + 4) = 2 * (L * L) + 4 * L := by ring
  have eX : (L + B.W * B.a3.length) * (L + B.a3.length + B.a4.length) =
      L * L + L * B.a3.length + L * B.a4.length + B.W * B.a3.length * L +
        B.W * B.a3.length * B.a3.length + B.W * B.a3.length * B.a4.length := by ring
  omega

/-! ### The time of the program on its parameters -/

section Prog

variable (a0 a1 a2 a3 a4 a5 : List Bool)

theorem prog_bounds (hW : 1 ≤ bitsVal a0) (hm : 1 ≤ bitsVal a1) (hw : 1 ≤ bitsVal a2)
    (h0 : a0.length ≤ bitsVal a0) (h1 : a1.length ≤ bitsVal a1) (h2 : a2.length ≤ bitsVal a2)
    (h5 : a5.length = bitsVal a0 * (bitsVal a1 * bitsVal a2)) :
    (bitsVal a0 * (bitsVal a1 * bitsVal a2) + bitsVal a0 * a3.length) *
        (bitsVal a0 * (bitsVal a1 * bitsVal a2) + a3.length + a4.length) ≤
      2 * exactTime prog (S0 a0 a1 a2 a3 a4 a5) ∧
    exactTime prog (S0 a0 a1 a2 a3 a4 a5) ≤
      20000 * ((bitsVal a0 * (bitsVal a1 * bitsVal a2) + bitsVal a0 * a3.length) *
        (bitsVal a0 * (bitsVal a1 * bitsVal a2) + a3.length + a4.length + 1)) := by
  have heP : eP a0 a3 a4 ≤ bitsVal a0 := eRes_le _ _ _ _ (Nat.mod_lt _ hW)
  rw [time_split _ _ _ _ _ _ hW]
  constructor
  · have hl : (bitsVal a0 * (bitsVal a1 * bitsVal a2) + bitsVal a0 * a3.length) *
        (bitsVal a0 * (bitsVal a1 * bitsVal a2) + a3.length + a4.length) ≤
        2 * (exactTime horner (H (Bmk a0 a1 a2 a3 a4 a5) [] [] [] [] [] [] []) +
          exactTime rot (Rt (Bmk a0 a1 a2 a3 a4 a5) (rep (eP a0 a3 a4))
            (rep (bitsVal a1 * bitsVal a2)) (rep (cP a0 a1 a2 a3 a4))
            (rep (eP a0 a3 a4 * (bitsVal a1 * bitsVal a2))) [] [] [])) :=
      lower_B (Bmk a0 a1 a2 a3 a4 a5) (eP a0 a3 a4) (cP a0 a1 a2 a3 a4) hW h5 heP rfl
    omega
  · exact upper_B (Bmk a0 a1 a2 a3 a4 a5) (eP a0 a3 a4) (cP a0 a1 a2 a3 a4)
      (bitsVal a3 % bitsVal a0) (flag (bitsVal a0) (bitsVal a3)) _ hW hm hw h0 h1 h2 h5 heP rfl
      (Nat.mod_lt _ hW).le (flag_len _ _) (time_unary3 a0 a1 a2 a3 a4 a5)

end Prog

/-! ### The gated machine -/

/-- Clear the word tape (blank when the call has no elements). -/
def triv : Prog 1 := line (.clear 0) []

def eT : Fin 1 ↪ Fin 26 := ⟨fun _ => 5, fun a b _ => Subsingleton.elim a b⟩

theorem eT0 : eT 0 = 5 := rfl

noncomputable def tm : MultiTapeTM 26 Bool (Option ((relay RotBlocks prog).State ⊕ triv.State)) :=
  MultiTapeTM.branch 5 (detP (relay RotBlocks prog)) ((detP triv).extendTapes eT)

noncomputable def steps (ps : List ℕ) : ℕ :=
  if par ps 0 * par ps 1 * par ps 2 = 0 then
    exactTime triv (fun j => canon RotBlocks 26 ps (eT j)) + 1
  else exactTime (relay RotBlocks prog) (canon RotBlocks 26 ps) + 1

theorem hP : ∀ i ∈ P, ParamOrBlank RotBlocks i.val := by
  intro i hi
  simp only [P, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton,
    true_and] at hi
  have : i.val ≠ 5 := fun h => hi (Or.inl (Fin.ext h))
  simp only [ParamOrBlank, RotBlocks, List.length_cons, List.length_nil]
  omega

theorem length_bits (W m w : ℕ) (x : List ℕ) (hx : x.length = W * m) :
    (x.flatMap (Component.bitsBE w)).length = W * m * w := by
  simp [List.length_flatMap, Component.length_bitsBE, hx, List.sum_replicate]

theorem meaning_nil (W m w s neg : ℕ) (x : List ℕ) (hx : x.length = W * m)
    (hx' : ∀ v ∈ x, v < 2 ^ w) (h0 : W * m * w = 0) :
    ((RotBlocks.meaning [W, m, w, s, neg] [x] []).headD []).flatMap (Component.bitsBE w) = [] := by
  rcases Nat.eq_zero_or_pos W with hW | hW
  · subst hW; simp [RotBlocks, par]
  · rw [meaning_bits W m w s neg x hx hx' hW,
      List.eq_nil_of_length_eq_zero (by rw [length_bits W m w x hx, h0] :
        (x.flatMap (Component.bitsBE w)).length = 0)]
    simp

theorem implements :
    (toComponent (MultiTapePTM.ofDeterministic tm : PM 26 _)).Implements RotBlocks steps := by
  refine implements_det tm RotBlocks steps (fun _ => rfl) fun ps xs hx => ?_
  obtain ⟨W, m, w, s, neg, x, rfl, rfl, hx1, hx2⟩ := admissible hx
  have hl := length_bits W m w x hx1
  have h5 : RotBlocks.inputStore 26 [W, m, w, s, neg] [x] 5 = x.flatMap (Component.bitsBE w) := by
    rw [inputStore_eq]; rfl
  have hm : RotBlocks.meaning [W, m, w, s, neg] [x] [] =
      [(RotBlocks.meaning [W, m, w, s, neg] [x] []).headD []] := rfl
  by_cases h0 : W * m * w = 0
  · have hb : RotBlocks.inputStore 26 [W, m, w, s, neg] [x] 5 = [] := by
      rw [h5]; exact List.eq_nil_of_length_eq_zero (by rw [hl, h0])
    refine ⟨place eT (RotBlocks.inputStore 26 [W, m, w, s, neg] [x])
      (run triv (fun j => RotBlocks.inputStore 26 [W, m, w, s, neg] [x] (eT j))), ?_, ?_⟩
    · rw [show steps [W, m, w, s, neg] =
          exactTime triv (fun j => canon RotBlocks 26 [W, m, w, s, neg] (eT j)) + 1 by
        simp [steps, par, h0]]
      exact detRun_branch_eq (tm₁ := detP (relay RotBlocks prog)) hb
        (detRun_obl eT triv (wf_line _ _) (coinFree_line _ _) (obl_line _ _)
          (sameLens_inputStore_canon RotBlocks hx))
    · intro i hi
      rw [hm, outputStore_eq, meaning_nil W m w s neg x hx1 hx2 h0]
      by_cases hi5 : i = 5
      · subst hi5
        rw [← eT0, place_apply_embed]
        simp [triv, line, run_prim, Prim.apply, ofList]
        rfl
      · have hn : i ∉ Set.range eT := by
          rintro ⟨j, rfl⟩; exact hi5 rfl
        rw [place_apply_of_not_mem _ _ _ hn, inputStore_eq]
        have h6 : 6 ≤ i.val := by
          have : i.val ≠ 5 := fun h => hi5 (Fin.ext h)
          simp only [List.length_cons, List.length_nil] at hi
          omega
        simp only [S0, ofList_apply]
        rw [List.getD_eq_default _ _ (by simp only [List.length_cons, List.length_nil]; omega),
          List.getD_eq_default _ _ (by simp only [List.length_cons, List.length_nil]; omega)]
  · have hW : 0 < W := Nat.pos_of_ne_zero fun h => h0 (by simp [h])
    have hb : RotBlocks.inputStore 26 [W, m, w, s, neg] [x] 5 ≠ [] := by
      rw [h5]; intro h; have := congrArg List.length h
      simp only [hl, List.length_nil] at this; exact h0 this
    refine ⟨run (relay RotBlocks prog) (RotBlocks.inputStore 26 [W, m, w, s, neg] [x]), ?_,
      fun i hi => ?_⟩
    · rw [show steps [W, m, w, s, neg] =
          exactTime (relay RotBlocks prog) (canon RotBlocks 26 [W, m, w, s, neg]) + 1 by
        simp [steps, par, h0]]
      have hA := ObP.agree_seq obp_partA obp_finB (Finset.empty_subset _)
        (agree_canon RotBlocks hP hx)
      exact detRun_branch_ne (tm₂ := (detP triv).extendTapes eT) hb
        (detRun_relay' RotBlocks prog wf coinFree hA.1 hA.2)
    · exact run_relay_agree RotBlocks (by decide) prog rfl _ _
        (run_prog_out W m w s neg x hx1 hx2 hW) i hi

/-! ### Running time -/

theorem canon_eq (W m w s neg : ℕ) :
    canon RotBlocks 26 [W, m, w, s, neg] =
      S0 (Component.bitsBE (Nat.size W) W) (Component.bitsBE (Nat.size m) m) (Component.bitsBE (Nat.size w) w)
        (Component.bitsBE (Nat.size s) s) (Component.bitsBE (Nat.size neg) neg)
        ((List.replicate (W * m) 0).flatMap (Component.bitsBE w)) := by
  rw [canon, show RotBlocks.zeroInputs [W, m, w, s, neg] = [List.replicate (W * m) 0] by
    simp [Component.zeroInputs, RotBlocks, pt, Component.env, Size.eval, List.lookup], inputStore_eq]

theorem steps_bounds (W m w s neg : ℕ) (hW : 1 ≤ W) (hm : 1 ≤ m) (hw : 1 ≤ w) :
    (W * (m * w) + W * Nat.size s) * (W * (m * w) + Nat.size s + Nat.size neg) ≤
      2 * exactTime prog (canon RotBlocks 26 [W, m, w, s, neg]) ∧
    exactTime prog (canon RotBlocks 26 [W, m, w, s, neg]) ≤
      20000 * ((W * (m * w) + W * Nat.size s) * (W * (m * w) + Nat.size s + Nat.size neg + 1)) := by
  rw [canon_eq]
  have h := prog_bounds (Component.bitsBE (Nat.size W) W) (Component.bitsBE (Nat.size m) m)
    (Component.bitsBE (Nat.size w) w) (Component.bitsBE (Nat.size s) s) (Component.bitsBE (Nat.size neg) neg)
    ((List.replicate (W * m) 0).flatMap (Component.bitsBE w))
    (by rw [bitsVal_param]; exact hW) (by rw [bitsVal_param]; exact hm)
    (by rw [bitsVal_param]; exact hw)
    (by rw [bitsVal_param, Component.length_bitsBE]; exact size_le_self W)
    (by rw [bitsVal_param, Component.length_bitsBE]; exact size_le_self m)
    (by rw [bitsVal_param, Component.length_bitsBE]; exact size_le_self w)
    (by rw [length_bits W m w _ (List.length_replicate ..), bitsVal_param, bitsVal_param,
      bitsVal_param, Nat.mul_assoc])
  simp only [bitsVal_param, Component.length_bitsBE] at h
  exact h

/-- `⌈log₂ (A (s + 1))⌉ ≤ A + |s|`. -/
theorem clog_mul_le (A s : ℕ) : Nat.clog 2 (A * (s + 1)) ≤ A + Nat.size s := by
  apply Nat.clog_le_of_le_pow
  rw [pow_add]
  exact Nat.mul_le_mul Nat.lt_two_pow_self.le (Nat.lt_size_self s)

/-- `|s| ≤ ⌈log₂ (A (s + 1))⌉ + 1` for `A ≥ 1`. -/
theorem size_le_clog_mul (A s : ℕ) (hA : 1 ≤ A) : Nat.size s ≤ Nat.clog 2 (A * (s + 1)) + 1 :=
  (size_le_clog s).trans (Nat.add_le_add_right (Nat.clog_mono_right 2
    (by nlinarith)) 1)

/-- The cost: `(W m w + W ⌈log₂ (m w (s + 1))⌉) (W m w + ⌈log₂ (W m w (s + 1))⌉ +
⌈log₂ (W m w (neg + 1))⌉)`. Every term vanishes when `W m w = 0`. For `W m w ≥ 1` it is within a
constant factor of `(W m w + W |s|) (W m w + |s| + |neg|)`. -/
def cost : Size :=
  .mul (.add (.mul (.mul "W" "m") "w") (.mul "W" (.clog2 (.mul (.mul "m" "w") (.add "s" (.const 1))))))
    (.add (.mul (.mul "W" "m") "w")
      (.add (.clog2 (.mul (.mul (.mul "W" "m") "w") (.add "s" (.const 1))))
        (.clog2 (.mul (.mul (.mul "W" "m") "w") (.add "neg" (.const 1))))))

theorem triv_le (s : Tape.Store 1) (hs : maxLen s ≤ 0) : exactTime triv s ≤ 5 :=
  (exactTime_line_le _ _ s hs).trans (by norm_num)

theorem maxLen_view (W m w s neg : ℕ) (h0 : W * m * w = 0) :
    maxLen (fun j => canon RotBlocks 26 [W, m, w, s, neg] (eT j)) ≤ 0 := by
  refine (maxLen_le_iff _ _).mpr fun j => ?_
  rw [canon_eq, Subsingleton.elim j 0, eT0]
  show ((List.replicate (W * m) 0).flatMap (Component.bitsBE w)).length ≤ 0
  rw [length_bits W m w _ (List.length_replicate ..), h0]

theorem tight : ∃ C, 0 < C ∧ ∀ ps, ps.length = RotBlocks.params.length →
    steps ps ≤ C * (cost.eval 0 (RotBlocks.env ps) + 1) ∧
      cost.eval 0 (RotBlocks.env ps) ≤ C * steps ps := by
  refine tight_split RotBlocks _ steps (fun ps => par ps 0 * par ps 1 * par ps 2 = 0) 6
    (fun ps hps h0 => ?_) ⟨1000000, by norm_num, fun ps hps h0 => ?_⟩
  · match ps, hps with
    | [W, m, w, s, neg], _ =>
      have e1 : RotBlocks.env [W, m, w, s, neg] "W" = W := rfl
      have e2 : RotBlocks.env [W, m, w, s, neg] "m" = m := rfl
      have e3 : RotBlocks.env [W, m, w, s, neg] "w" = w := rfl
      have e4 : RotBlocks.env [W, m, w, s, neg] "s" = s := rfl
      have e5 : RotBlocks.env [W, m, w, s, neg] "neg" = neg := rfl
      simp only [par, List.getD_cons_zero, List.getD_cons_succ] at h0
      simp only [steps, par, List.getD_cons_zero, List.getD_cons_succ, h0, ↓reduceIte, cost,
        Size.eval, e1, e2, e3, e4, e5]
      have := triv_le _ (maxLen_view W m w s neg h0)
      refine ⟨by omega, ?_⟩
      rcases Nat.mul_eq_zero.mp h0 with h | h
      · rcases Nat.mul_eq_zero.mp h with h | h <;> simp [h]
      · simp [h]
  · match ps, hps with
    | [W, m, w, s, neg], _ =>
      have e1 : RotBlocks.env [W, m, w, s, neg] "W" = W := rfl
      have e2 : RotBlocks.env [W, m, w, s, neg] "m" = m := rfl
      have e3 : RotBlocks.env [W, m, w, s, neg] "w" = w := rfl
      have e4 : RotBlocks.env [W, m, w, s, neg] "s" = s := rfl
      have e5 : RotBlocks.env [W, m, w, s, neg] "neg" = neg := rfl
      simp only [par, List.getD_cons_zero, List.getD_cons_succ] at h0
      simp only [steps, par, List.getD_cons_zero, List.getD_cons_succ, h0, ↓reduceIte, cost,
        Size.eval, e1, e2, e3, e4, e5]
      have hW : 1 ≤ W := Nat.pos_of_ne_zero fun h => h0 (by simp [h])
      have hm : 1 ≤ m := Nat.pos_of_ne_zero fun h => h0 (by simp [h])
      have hw : 1 ≤ w := Nat.pos_of_ne_zero fun h => h0 (by simp [h])
      have hr := relay_bounds RotBlocks (p := prog) rfl (canon RotBlocks 26 [W, m, w, s, neg])
      rw [show RotBlocks.outputs.length = 1 from rfl] at hr
      obtain ⟨hlo, hup⟩ := steps_bounds W m w s neg hW hm hw
      rw [show W * m * w = W * (m * w) by ring]
      obtain ⟨L, hL⟩ : ∃ L, L = W * (m * w) := ⟨_, rfl⟩
      rw [← hL] at hlo hup ⊢
      have hmw1 : 1 ≤ m * w := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have hWL : W ≤ L := hL ▸ Nat.le_mul_of_pos_right _ hmw1
      have hmwL : m * w ≤ L := hL ▸ Nat.le_mul_of_pos_left _ hW
      have f1 := clog_mul_le (m * w) s
      have f2 := size_le_clog_mul (m * w) s hmw1
      have g1 := clog_mul_le L s
      have g2 := size_le_clog_mul L s (by omega)
      have k1 := clog_mul_le L neg
      have k2 := size_le_clog_mul L neg (by omega)
      generalize Nat.clog 2 (m * w * (s + 1)) = f at *
      generalize Nat.clog 2 (L * (s + 1)) = g at *
      generalize Nat.clog 2 (L * (neg + 1)) = k at *
      generalize Nat.size s = ss at *
      generalize Nat.size neg = sn at *
      generalize exactTime prog (canon RotBlocks 26 [W, m, w, s, neg]) = T at *
      generalize exactTime (relay RotBlocks prog) (canon RotBlocks 26 [W, m, w, s, neg]) = R at *
      -- the two factors, each way
      have u1 : L + W * ss ≤ 2 * (L + W * f) := by
        have := Nat.mul_le_mul_left W f2; rw [Nat.mul_add, Nat.mul_one] at this; omega
      have u2 : L + ss + sn + 1 ≤ 4 * (L + (g + k)) := by omega
      have v1 : L + W * f ≤ 3 * (L + W * ss) := by
        have := Nat.mul_le_mul_left W f1; rw [Nat.mul_add] at this
        have : W * (m * w) = L := hL.symm
        omega
      have v2 : L + (g + k) ≤ 5 * (L + ss + sn) := by omega
      have pu := Nat.mul_le_mul u1 u2
      have pv := Nat.mul_le_mul v1 v2
      have eu : 2 * (L + W * f) * (4 * (L + (g + k))) = 8 * ((L + W * f) * (L + (g + k))) := by
        ring
      have ev : 3 * (L + W * ss) * (5 * (L + ss + sn)) = 15 * ((L + W * ss) * (L + ss + sn)) := by
        ring
      generalize (L + W * f) * (L + (g + k)) = X at *
      generalize (L + W * ss) * (L + ss + sn) = Y at *
      generalize (L + W * ss) * (L + ss + sn + 1) = Y' at *
      constructor <;> omega

end RotBlocksTM

/-- **`RotBlocks` on column primitives**: `Θ((W m w + W |s|) (W m w + |s| + |neg|))` steps for
`W m w ≥ 1` (every primitive sweeps the parameter words of `s` and `neg`; the residue `s mod W`
takes `Θ(W)` primitives per bit of `s`), a constant number when `W m w = 0`. -/
noncomputable def RotBlocks.tm : Impl RotBlocks where
  label := "tm"
  cost := RotBlocksTM.cost
  steps := RotBlocksTM.steps
  size := 6 * Fintype.card (Option ((relay RotBlocks RotBlocksTM.prog).State ⊕
      RotBlocksTM.triv.State)) * 3 ^ 26 *
    ComponentMachine.entryBits 26 (Fintype.card (Option ((relay RotBlocks RotBlocksTM.prog).State ⊕
      RotBlocksTM.triv.State)))
  shaped := RotBlocks.shaped
  machine := ⟨_, RotBlocksTM.implements, by decide, le_of_eq (descLen_toComponent _)⟩
  tight := RotBlocksTM.tight

end SigabaNeo.Circuit.Ops

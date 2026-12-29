import PE.ExpLUT.Impl.Samp.Post

/-!
# Coefficients by Horner's rule modulo `2^K − 1`

`innerH` reads the next `X` coins `c` of tape `11` into the register `12` by Horner's rule
modulo `q = 2^K − 1`: shift in a coin (`push`), then reduce (`condSub`). The register then holds
`bitsVal c mod q` in `K + 1` bits (`innerSpec_H`, for `K ≥ 1`). The box coefficient
(`ExpLUTSamp.Box`) then subtracts the word `h` of tape `17` modulo `q`.
-/

namespace SigabaNeo.ComponentMachines.ExpLUTSamp

open Cslib SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

/-! ### Words -/

theorem bitsBE_zero (w : ℕ) : Circuit.Component.bitsBE w 0 = rp false w := by
  rw [Circuit.Component.bitsBE, show (Nat.testBit 0) = fun _ => false from funext Nat.zero_testBit]
  simp

theorem bitsBE_succ_of_lt {K v : ℕ} (hv : v < 2 ^ K) :
    Circuit.Component.bitsBE (K + 1) v = false :: Circuit.Component.bitsBE K v := by
  rw [bitsBE_succ, Nat.testBit_eq_false_of_lt hv]

theorem bitsVal_rp_true : ∀ K : ℕ, bitsVal (rp true K) = 2 ^ K - 1
  | 0 => rfl
  | K + 1 => by
    rw [rp, List.replicate_succ, bitsVal, List.length_replicate, ← rp, bitsVal_rp_true K]
    have := Nat.one_le_two_pow (n := K)
    simp only [Bool.toNat_true, one_mul, pow_succ]
    omega

theorem bitsVal_q (K : ℕ) : bitsVal (false :: rp true K) = 2 ^ K - 1 := by
  rw [bitsVal_cons_false, bitsVal_rp_true]

/-! ### One step -/

/-- Shift in a coin, then reduce modulo `q`. -/
def hornerStep : Prog 20 := .seq (push 12 11) (.seq (.prim (.tail 11)) (condSub 12 8 14))

/-- `12 := bitsVal c mod q` for the next `X` coins `c`. -/
def innerH : Prog 20 := .seq (.prim (.copy 13 6)) (.loop 13 hornerStep)

/-- The stages of the Horner loop. -/
def hornerG (t : Store 20) (K : ℕ) (i : ℕ) : Store 20 :=
  Function.update (Function.update t 12
    (Circuit.Component.bitsBE (K + 1) (bitsVal ((t 11).take i) % (2 ^ K - 1)))) 11 ((t 11).drop i)

theorem horner_mod (a b M : ℕ) : (2 * (a % M) + b) % M = (2 * a + b) % M := by
  rw [Nat.add_mod, Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, ← Nat.add_mod]

theorem horner_step {K : ℕ} (hK : 1 ≤ K) (t : Store 20) (h8 : t 8 = false :: rp true K)
    (h14 : t 14 = []) {i : ℕ} (hi : i < (t 11).length) (w : List Bool) :
    run hornerStep (Function.update (hornerG t K i) 13 w) =
      Function.update (hornerG t K (i + 1)) 13 w := by
  set M := 2 ^ K - 1 with hM
  have hM1 : 1 ≤ M := by
    have := Nat.pow_le_pow_right (show 0 < 2 by norm_num) hK; simp at this; omega
  have hM2 : M < 2 ^ K := by have := Nat.one_le_two_pow (n := K); omega
  set a := bitsVal ((t 11).take i) % M
  have ha : a < M := Nat.mod_lt _ (by omega)
  set b := hd ((t 11).drop i)
  set s := Function.update (hornerG t K i) 13 w
  have e12 : s 12 = false :: Circuit.Component.bitsBE K a := by
    simp only [s, hornerG, ← hM, Function.update_of_ne (show (12 : Fin 20) ≠ 13 by decide),
      Function.update_of_ne (show (12 : Fin 20) ≠ 11 by decide), Function.update_self]
    exact bitsBE_succ_of_lt (show a < 2 ^ K by omega)
  have e11 : s 11 = (t 11).drop i := by simp [s, hornerG]
  set s' := Function.update (Function.update s 12 (Circuit.Component.bitsBE K a ++ [b])) 11
    ((t 11).drop (i + 1))
  have e1 : run (.seq (push 12 11) (.prim (.tail 11))) s = s' := by
    simp only [run_seq, run_push, run_tail, e12, e11, List.cons_append, List.tail_cons]
    rw [Function.update_of_ne (by decide), e11, List.tail_drop]
  have h8' : s' 8 = false :: rp true K := by simp [s', s, hornerG, h8]
  have hv : bitsVal (s' 12) = 2 * a + b.toNat := by
    simp only [s', Function.update_of_ne (show (12 : Fin 20) ≠ 11 by decide), Function.update_self]
    rw [bitsVal_append_one, bitsVal_bitsBE, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨r, hrl, hrv, hrun⟩ := run_condSub (t := 12) (q := 8) (c := 14) (by decide) (by decide)
    (by decide) s' (n := K) (by simp [s']) (by rw [h8']; simp) (by rw [h8', bitsVal_q]; omega)
    (by rw [hv, h8', bitsVal_q]; cases b <;> simp <;> omega)
  have hr : r = Circuit.Component.bitsBE (K + 1) (bitsVal ((t 11).take (i + 1)) % M) := by
    refine eq_bitsBE hrl ?_
    rw [hrv, hv, h8', bitsVal_q, bitsVal_take_succ hi, ← hM, horner_mod]
  have e2 : run hornerStep s = run (condSub 12 8 14) s' := by
    rw [← e1]; rfl
  rw [e2, hrun, hr]
  funext x
  by_cases x12 : x = 12
  · subst x12; simp [hornerG, ← hM]
  by_cases x14 : x = 14
  · subst x14; simp [hornerG, h14]
  by_cases x11 : x = 11
  · subst x11; simp [s', hornerG]
  by_cases x13 : x = 13
  · subst x13; simp [s', s, hornerG]
  simp [s', s, hornerG, x12, x14, x11, x13]

/-- **Horner's rule**: the register ends with `bitsVal c mod q` for the first `X` coins `c`. -/
theorem run_innerH {K X : ℕ} (hK : 1 ≤ K) (t : Store 20) (h6 : t 6 = rp true X)
    (h8 : t 8 = false :: rp true K) (h12 : t 12 = rp false (K + 1)) (h13 : t 13 = [])
    (h14 : t 14 = []) (hX : X ≤ (t 11).length) :
    run innerH t = Function.update (Function.update t 11 ((t 11).drop X)) 12
      (Circuit.Component.bitsBE (K + 1) (bitsVal ((t 11).take X) % (2 ^ K - 1))) := by
  have e0 : hornerG t K 0 = t := by
    funext x; simp only [hornerG, Function.update_apply]
    split_ifs <;> simp_all [bitsBE_zero]
  have e1 : run (.prim (.copy 13 6)) t = Function.update (hornerG t K 0) 13 (rp true X) := by
    rw [e0, run_copy, h6]
  rw [innerH, run_seq, e1, run_stage 13 _ (hornerG t K) (rp true X) fun j hj w =>
    horner_step hK t h8 h14 (by simp at hj; omega) w, List.length_replicate]
  funext x
  simp only [hornerG, Function.update_apply]
  split_ifs <;> simp_all

/-! ### Steps -/

theorem cnt_hornerStep (M : ℕ) (t : Store 20) : cnt M hornerStep t = 14 * M + 23 := by
  simp only [hornerStep, push, sin, condSub, cnt, Prim.pad, ite_self]
  ring

/-- The steps of `innerH`. -/
def RinH (X M : ℕ) : ℕ := 2 * M + 3 + (1 + if X = 0 then 1 else X * (16 * M + 27))

theorem cnt_innerH (M X : ℕ) (t : Store 20) (h6 : t 6 = rp true X) :
    cnt M innerH t = RinH X M := by
  show cnt M (.prim _) t + cnt M (.loop 13 _) (run (.prim _) t) = _
  rw [cnt_loop_const M 13 _ _ (R := 14 * M + 23) fun _ _ => cnt_hornerStep M _]
  simp [cnt, Prim.pad, h6, RinH]
  ring

theorem noGrow_innerH : innerH.NoGrow := by
  simp [Prog.NoGrow, Prog.noGrowB, innerH, hornerStep, push, sin, condSub, Prim.noGrowB]

theorem obl_innerH : innerH.Obl := by
  unfold innerH hornerStep push sin
  exact .seq (.prim _) (.loop _ (.seq (.ifBit _ (.prim _) (.prim _) rfl)
    (.seq (.prim _) (obl_condSub _ _ _))))

/-- **`innerH` meets the specification of the coefficient loop** with `f c = bitsVal c mod q`. -/
theorem innerSpec_H {X K : ℕ} (hK : 1 ≤ K) (Hw : List Bool) :
    InnerSpec innerH X X K Hw (fun c => bitsVal c % (2 ^ K - 1)) (RinH X) where
  hrun t h6 h8 _ h12 h13 h14 _ _ hX := run_innerH hK t h6 h8 h12 h13 h14 hX
  hcnt M t h6 := cnt_innerH M X t h6
  lo M := by unfold RinH; split_ifs with h <;> [simp [h]; nlinarith]
  hi M := by unfold RinH; split_ifs <;> nlinarith
  noGrow := noGrow_innerH
  obl := obl_innerH
  wf := by simp [innerH, hornerStep, push, sin, condSub, Prog.WF, Prog.Preserves, Prim.writes]
  pres5 := by simp [innerH, hornerStep, push, sin, condSub, Prog.Preserves, Prim.writes]
  pres10 := by simp [innerH, hornerStep, push, sin, condSub, Prog.Preserves, Prim.writes]
  pres16 := by simp [innerH, hornerStep, push, sin, condSub, Prog.Preserves, Prim.writes]

end SigabaNeo.ComponentMachines.ExpLUTSamp

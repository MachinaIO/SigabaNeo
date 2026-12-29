import PE.ExpLUT.Impl.Samp.Horner
import PE.ExpLUT.Impl.Samp.Samp

/-!
# The big-box coefficient

A box coefficient of `B` coins `c` is `bitsVal c − 2^{B−1}` modulo `q = 2^K − 1`. The inner
program `innerB` runs Horner's rule (`innerH`) and subtracts `h = 2^{B−1} mod q`, kept on tape
`17`, modulo `q` (`subModB`). The extra program `extraB` computes `h` once, by Horner's rule over
the word `1 0^{m−1}`, `m = max(B, 1)`, written on the (still blank) coin tape.
-/

namespace SigabaNeo.ComponentMachines.ExpLUTSamp

open Cslib SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

/-! ### The inner program -/

def innerB : Prog 20 := .seq innerH (subModB 12 17 8 14)

/-- The steps of `subModB` with every sweep charged `M`. -/
def RB (M : ℕ) : ℕ := 2 * M + 3 + (2 * M + 3 + (2 * M + 3 + (2 * M + 3 + (1 + (2 * M + 3) +
  (2 * M + 3 + (2 * M + 3))))))

theorem cnt_subModB (M : ℕ) (t : Store 20) : cnt M (subModB 12 17 8 14) t = RB M := by
  simp only [subModB, condSub, add, sub, cnt, Prim.pad, ite_self, RB, Nat.add_zero]

theorem run_innerB {K X h : ℕ} (hK : 1 ≤ K) (hh : h < 2 ^ K - 1) (t : Store 20)
    (h6 : t 6 = rp true X) (h8 : t 8 = false :: rp true K) (h12 : t 12 = rp false (K + 1))
    (h13 : t 13 = []) (h14 : t 14 = []) (h17 : t 17 = Circuit.Component.bitsBE (K + 1) h)
    (hX : X ≤ (t 11).length) :
    run innerB t = Function.update (Function.update t 11 ((t 11).drop X)) 12
      (Circuit.Component.bitsBE (K + 1)
        ((bitsVal ((t 11).take X) % (2 ^ K - 1) + (2 ^ K - 1) - h) % (2 ^ K - 1))) := by
  rw [innerB, run_seq, run_innerH hK t h6 h8 h12 h13 h14 hX]
  set a := bitsVal ((t 11).take X) % (2 ^ K - 1)
  set s := Function.update (Function.update t 11 ((t 11).drop X)) 12 (Circuit.Component.bitsBE (K + 1) a)
  have h2 : 2 ≤ 2 ^ K := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hK
  have ha : a < 2 ^ K - 1 := Nat.mod_lt _ (by omega)
  have e12 : s 12 = Circuit.Component.bitsBE (K + 1) a := by simp [s]
  have e17 : s 17 = Circuit.Component.bitsBE (K + 1) h := by simp [s, h17]
  have e8 : s 8 = false :: rp true K := by simp [s, h8]
  have e14 : s 14 = [] := by simp [s, h14]
  have hq : bitsVal (s 8) = 2 ^ K - 1 := by rw [e8, bitsVal_q]
  have hlt : ∀ v, v < 2 ^ K - 1 → bitsVal (Circuit.Component.bitsBE (K + 1) v) = v := fun v hv => by
    rw [bitsVal_bitsBE, Nat.mod_eq_of_lt]
    rw [Nat.pow_succ]; omega
  obtain ⟨r, hrl, hrv, hrun⟩ := run_subModB (x := 12) (y := 17) (q := 8) (c := 14) (by decide)
    (by decide) (by decide) (by decide) s (n := K) (by simp [e12]) (by simp [e17])
    (by simp [e8]) (by rw [hq]; omega) (by rw [e12, hq, hlt a ha]; exact ha)
    (by rw [e17, hq, hlt h hh]; exact hh)
  have hr : r = Circuit.Component.bitsBE (K + 1) ((a + (2 ^ K - 1) - h) % (2 ^ K - 1)) :=
    eq_bitsBE hrl (by rw [hrv, e12, e17, hq, hlt a ha, hlt h hh])
  have : Function.update s 14 [] = s := by rw [← e14]; exact Function.update_eq_self _ _
  rw [hrun, this, hr]
  simp only [s, Function.update_idem]

/-- **`innerB` meets the specification of the coefficient loop**. -/
theorem innerSpec_B {X K h : ℕ} (hK : 1 ≤ K) (hh : h < 2 ^ K - 1) :
    InnerSpec innerB X X K (Circuit.Component.bitsBE (K + 1) h)
      (fun c => (bitsVal c % (2 ^ K - 1) + (2 ^ K - 1) - h) % (2 ^ K - 1))
      (fun M => RinH X M + RB M) where
  hrun t h6 h8 _ h12 h13 h14 _ h17 hX := run_innerB hK hh t h6 h8 h12 h13 h14 h17 hX
  hcnt M t h6 := by
    show cnt M innerH t + cnt M _ (run innerH t) = _
    rw [cnt_innerH M X t h6, cnt_subModB]
  lo M := by
    have := (innerSpec_H (X := X) hK []).lo M
    omega
  hi M := by
    unfold RinH RB; split_ifs <;> nlinarith
  noGrow := by
    simp [Prog.NoGrow, Prog.noGrowB, innerB, innerH, hornerStep, push, sin, condSub, subModB, add,
      sub, Prim.noGrowB]
  obl := by
    unfold innerB subModB add sub
    exact .seq obl_innerH (.seq (.prim _) (.seq (.prim _) (obl_condSub _ _ _)))
  wf := by
    simp [innerB, innerH, hornerStep, push, sin, condSub, subModB, add, sub, Prog.WF,
      Prog.Preserves, Prim.writes]
  pres5 := by
    simp [innerB, innerH, hornerStep, push, sin, condSub, subModB, add, sub, Prog.Preserves,
      Prim.writes]
  pres10 := by
    simp [innerB, innerH, hornerStep, push, sin, condSub, subModB, add, sub, Prog.Preserves,
      Prim.writes]
  pres16 := by
    simp [innerB, innerH, hornerStep, push, sin, condSub, subModB, add, sub, Prog.Preserves,
      Prim.writes]

/-! ### The extra program -/

def preH : Prog 20 :=
  .seq (.ifBlank 6 (.prim (.cons 6 true)) (nop 19)) <|
  .seq (.prim (.copy 11 6)) <| .seq (setZero 11) <| .seq (.prim (.tail 11)) <|
  .seq (.prim (.cons 11 true)) (.prim (.copy 12 9))

def postH : Prog 20 :=
  .seq (.prim (.copy 17 12)) <| .seq (.prim (.clear 12)) (.ifBlank 3 (.prim (.clear 6)) (nop 19))

def extraB : Prog 20 := .seq preH (.seq innerH postH)

/-- `max(B, 1)`. -/
def mB (X : ℕ) : ℕ := if X = 0 then 1 else X

/-- `2^{B−1} mod (2^K − 1)`. -/
def hB (K X : ℕ) : ℕ := 2 ^ (X - 1) % (2 ^ K - 1)

/-- The store before Horner's rule over `1 0^{m−1}`. -/
def S6 (n N K X : ℕ) : Store 20 :=
  Function.update (Function.update (Function.update (Sp n N K X) 6 (rp true (mB X))) 11
    (true :: rp false (mB X - 1))) 12 (rp false (K + 1))

theorem run_preH (n N K X : ℕ) : run preH (Sp n N K X) = S6 n N K X := by
  have e6 : Sp n N K X 6 = rp true X := rfl
  by_cases hX : X = 0
  · subst hX
    funext i; fin_cases i <;> simp [preH, run_ifBlank, run_prim, Prim.apply, e6, S6, mB, Sp, rp]
  · have hX' : rp true X ≠ [] := by simp [rp, hX]
    funext i; fin_cases i <;> simp [preH, run_ifBlank, run_prim, Prim.apply, e6, hX', S6, mB, hX, Sp, rp]

theorem bitsVal_one_zeros (j : ℕ) : bitsVal (true :: rp false j) = 2 ^ j := by
  have : bitsVal (rp false j) = 0 := by
    induction j with
    | zero => rfl
    | succ j ih => simp [rp, List.replicate_succ, bitsVal] at ih ⊢; exact ih
  simp [bitsVal, this, rp]

theorem run_innerH_S6 (n N K X : ℕ) (hK : K ≠ 0) :
    run innerH (S6 n N K X) = Function.update (Function.update (S6 n N K X) 11 []) 12
      (Circuit.Component.bitsBE (K + 1) (hB K X)) := by
  have hl : (true :: rp false (mB X - 1)).length = mB X := by
    simp [rp, mB]; split_ifs <;> omega
  rw [run_innerH (X := mB X) (Nat.one_le_iff_ne_zero.mpr hK) _ (by simp [S6])
    (by simp [S6, Sp]) (by simp [S6]) (by simp [S6, Sp]) (by simp [S6, Sp])
    (by simp [S6, hl])]
  have e11 : S6 n N K X 11 = true :: rp false (mB X - 1) := by simp [S6]
  rw [e11, List.drop_eq_nil_of_le (by rw [hl]), List.take_of_length_le (by rw [hl]),
    bitsVal_one_zeros]
  have : mB X - 1 = X - 1 := by simp only [mB]; split_ifs <;> omega
  rw [this, hB]

theorem run_extraB (n N K X : ℕ) (hK : K ≠ 0) :
    run extraB (Sp n N K X) = SpH n N K X X (Circuit.Component.bitsBE (K + 1) (hB K X)) := by
  rw [extraB, run_seq, run_preH, run_seq, run_innerH_S6 n N K X hK]
  by_cases hX : X = 0
  · subst hX
    funext i; fin_cases i <;> simp [postH, run_ifBlank, S6, SpH, Sp, mB, rp, Wb_zero]
  · have hW : Wb X ≠ [] := by rw [Ne, Wb_eq_nil]; exact hX
    funext i; fin_cases i <;> simp [postH, run_ifBlank, S6, SpH, Sp, mB, hX, hW, rp]

theorem wf_extraB : extraB.WF := by
  simp [extraB, preH, postH, innerH, hornerStep, push, sin, condSub, nop, setZero, Prog.WF,
    Prog.Preserves, Prim.writes]

theorem coinFree_extraB : extraB.CoinFree := rfl

theorem time_extraB (n N K X : ℕ) (hK : K ≠ 0) :
    exactTime extraB (Sp n N K X) ≤ 400 * (Lp n N K X + 1) * (Lp n N K X + 1) := by
  have hL := mp (n := n) (N := N) (K := K) (X := X)
  set L := Lp n N K X
  have hXL : X ≤ L := by simp only [L, Lp]; omega
  have t1 := exactTime_le_timeBound preH rfl L _ hL
  have m1 := maxLen_run_le preH rfl hL
  rw [run_preH] at m1
  have hlb : lenBound preH L ≤ L + 2 := by
    simp [lenBound, preH, nop, setZero, Prim.grow]
  have t2 := exactTime_le_cnt innerH (S6 n N K X)
    (maxLe_of_noGrow (M := L + 2) innerH noGrow_innerH _ (by omega))
  rw [cnt_innerH (L + 2) (mB X) _ (by simp [S6])] at t2
  have t2' := (innerSpec_H (X := mB X) (K := 1) le_rfl []).hi (L + 2)
  have m2 := maxLen_run_noGrow noGrow_innerH (S6 n N K X)
  have t3 := exactTime_le_timeBound postH rfl (L + 2) _ (by omega : maxLen (run innerH (S6 n N K X)) ≤ L + 2)
  have hb1 : timeBound preH L ≤ 40 * (L + 1) := by
    simp [timeBound, lenBound, preH, nop, setZero, Prim.pad, Prim.grow]; omega
  have hb3 : timeBound postH (L + 2) ≤ 40 * (L + 1) := by
    simp [timeBound, lenBound, postH, nop, Prim.pad, Prim.grow]; omega
  have hm : mB X + 1 ≤ 2 * (L + 1) := by simp only [mB]; split_ifs <;> omega
  have hp : 40 * (mB X + 1) * (L + 2 + 1) ≤ 40 * (2 * (L + 1)) * (3 * (L + 1)) :=
    Nat.mul_le_mul (Nat.mul_le_mul_left _ hm) (by omega)
  have e : 40 * (2 * (L + 1)) * (3 * (L + 1)) = 240 * ((L + 1) * (L + 1)) := by ring
  have e' : 400 * (L + 1) * (L + 1) = 400 * ((L + 1) * (L + 1)) := by ring
  have hLL : L + 1 ≤ (L + 1) * (L + 1) := Nat.le_mul_self _
  rw [extraB, exactTime_seq, run_preH, exactTime_seq]
  omega

end SigabaNeo.ComponentMachines.ExpLUTSamp

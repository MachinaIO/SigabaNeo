import SigabaNeoStd.Machines.ComponentMachine.Time
import SigabaNeoStd.Machines.Prog.WordModBlocks

/-!
# One's-complement arithmetic modulo `2^K − 1` on wide registers

A residue modulo the Mersenne number `2^K − 1` is held in a *wide register*: a word of `K + 1`
bits, big-endian, whose first bit is `0` and whose last `K` bits hold a value `v < 2^K`
(`wide K v`); both `0` and `2^K − 1` stand for zero. Every block here is a fixed sequence of
column primitives that never lengthens a word (`Prog.NoGrow`), with bit branches only between
primitives of the same skeleton, so it is oblivious.

* `maddRest A D TOP LOW`: from `A = wide' x` (`x < 2^{K+1}`, any first bit), fold the carry back
  in: `A := wide (x mod 2^K + ⌊x / 2^K⌋)` (`run_maddRest`), through the masks `TOP = 1 0^K`,
  `LOW = 0 1^K` and the scratch register `D`.
* `maddB A B …`: `A := A + B` (`run_maddB`); `dblB A …`: `A := 2 A` (`run_dblB`); `cmaddB R A B
  …`: `A := A + B` if the first bit of `R` is set, else `A := A` (`run_cmaddB`).
* `canonB A D ONE`: `A := 0` when `A = 2^K − 1` (`run_canonB`), through `ONE = 0^K 1`.

The values: `mfold K x = x mod 2^K + ⌊x / 2^K⌋` is below `2^K` for `x ≤ 2^{K+1} − 2` and equal
to `x` modulo `2^K − 1` (`mfold_lt`, `cast_mfold`).
-/

namespace SigabaNeo.ComponentMachines.RingArithmetic

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog

variable {k : ℕ}

/-! ### Values -/

/-- A wide register: `K + 1` bits holding `v`. -/
def wide (K v : ℕ) : List Bool := Component.bitsBE (K + 1) v

@[simp] theorem length_wide (K v : ℕ) : (wide K v).length = K + 1 := by simp [wide]

/-- The end-around carry fold. -/
def mfold (K x : ℕ) : ℕ := x % 2 ^ K + x / 2 ^ K

theorem mfold_lt {K x : ℕ} (hx : x + 2 ≤ 2 ^ (K + 1)) : mfold K x < 2 ^ K := by
  unfold mfold
  have hp : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
  rcases Nat.lt_or_ge x (2 ^ K) with h | h
  · rw [Nat.mod_eq_of_lt h, Nat.div_eq_of_lt h]; omega
  · have hd : x / 2 ^ K = 1 := by
      apply le_antisymm
      · exact Nat.lt_succ_iff.mp ((Nat.div_lt_iff_lt_mul (by positivity)).mpr (by omega))
      · exact (Nat.le_div_iff_mul_le (by positivity)).mpr (by omega)
    have hm : x % 2 ^ K = x - 2 ^ K := by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]
    rw [hd, hm]; omega

theorem cast_two_pow_M (K : ℕ) : ((2 ^ K : ℕ) : ZMod (2 ^ K - 1)) = 1 := by
  have h1 : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  have h : ((2 ^ K - 1 : ℕ) : ZMod (2 ^ K - 1)) = 0 := ZMod.natCast_self _
  rw [show 2 ^ K = (2 ^ K - 1) + 1 by omega, Nat.cast_add, h]
  simp

theorem cast_mfold (K x : ℕ) : ((mfold K x : ℕ) : ZMod (2 ^ K - 1)) = x := by
  conv_rhs => rw [← Nat.mod_add_div x (2 ^ K)]
  simp only [mfold, Nat.cast_add, Nat.cast_mul, cast_two_pow_M, one_mul]

/-- The canonical representative: `2^K − 1` becomes `0`. -/
def canonV (K v : ℕ) : ℕ := if v = 2 ^ K - 1 then 0 else v

theorem canonV_lt {K v : ℕ} (hv : v < 2 ^ K) : canonV K v < 2 ^ K - 1 ∨ K = 0 := by
  unfold canonV
  split_ifs with h
  · rcases Nat.eq_zero_or_pos K with hK | hK
    · exact Or.inr hK
    · left; have : 2 ≤ 2 ^ K := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hK
      omega
  · left; omega

theorem cast_canonV (K v : ℕ) : ((canonV K v : ℕ) : ZMod (2 ^ K - 1)) = v := by
  unfold canonV
  split_ifs with h
  · rw [h, ZMod.natCast_self]; simp
  · rfl

/-- The canonical representative is the value of the residue. -/
theorem canonV_eq_val {K v : ℕ} (hK : 0 < K) (hv : v < 2 ^ K) :
    canonV K v = ((v : ZMod (2 ^ K - 1))).val := by
  have hq : 1 ≤ 2 ^ K - 1 := by
    have : 2 ≤ 2 ^ K := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hK
    omega
  have : NeZero (2 ^ K - 1) := ⟨by omega⟩
  rw [ZMod.val_natCast]
  unfold canonV
  split_ifs with h
  · rw [h, Nat.mod_self]
  · rw [Nat.mod_eq_of_lt (by omega)]

/-! ### Digit operations -/

/-- The bitwise conjunction. -/
def andOp : DigitOp := fun x y _ => (x && y, false)

/-- The bitwise negation of the first word. -/
def notOp : DigitOp := fun x _ _ => (!x, false)

theorem carryOp_andOp : ∀ xs ys : List Bool, xs.length = ys.length →
    (carryOp andOp xs ys).2 = List.zipWith (· && ·) xs ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [carryOp, andOp, List.headD_cons, List.tail_cons, List.zipWith_cons_cons]
    rw [carryOp_andOp xs ys (by simpa using h)]

theorem carryOp_notOp : ∀ xs ys : List Bool, (carryOp notOp xs ys).2 = xs.map (!·)
  | [], _ => rfl
  | x :: xs, ys => by
    simp only [carryOp, notOp, List.map_cons]
    rw [carryOp_notOp xs]

theorem zipWith_and_replicate_false : ∀ (l : List Bool) (K : ℕ), l.length = K →
    List.zipWith (· && ·) l (List.replicate K false) = List.replicate K false
  | [], 0, _ => rfl
  | _ :: l, K + 1, h => by
    simp only [List.replicate_succ, List.zipWith_cons_cons, Bool.and_false]
    rw [zipWith_and_replicate_false l K (by simpa using h)]
  | [], _ + 1, h => by simp at h
  | _ :: _, 0, h => by simp at h

theorem zipWith_and_replicate_true : ∀ (l : List Bool) (K : ℕ), l.length = K →
    List.zipWith (· && ·) l (List.replicate K true) = l
  | [], 0, _ => rfl
  | _ :: l, K + 1, h => by
    simp only [List.replicate_succ, List.zipWith_cons_cons, Bool.and_true]
    rw [zipWith_and_replicate_true l K (by simpa using h)]
  | [], _ + 1, h => by simp at h
  | _ :: _, 0, h => by simp at h

/-! ### Masks -/

/-- `1 0^K`. -/
def topM (K : ℕ) : List Bool := true :: List.replicate K false
/-- `0 1^K`. -/
def lowM (K : ℕ) : List Bool := false :: List.replicate K true
/-- `0^K 1`. -/
def oneM (K : ℕ) : List Bool := List.replicate K false ++ [true]

theorem bitsVal_replicate_false : ∀ n : ℕ, bitsVal (List.replicate n false) = 0
  | 0 => rfl
  | n + 1 => by rw [List.replicate_succ, bitsVal_cons_false, bitsVal_replicate_false n]

theorem bitsVal_rep_append (K : ℕ) (c : Bool) :
    bitsVal (List.replicate K false ++ [c]) = c.toNat := by
  rw [bitsVal_append_one, bitsVal_replicate_false]; simp

theorem wide_zero (K : ℕ) : wide K 0 = List.replicate (K + 1) false :=
  (eq_bitsBE (by simp) (bitsVal_replicate_false _)).symm

theorem wide_eq {K v : ℕ} {l : List Bool} (hl : l.length = K + 1) (hv : bitsVal l = v) :
    l = wide K v := eq_bitsBE hl hv

theorem bitsVal_wide {K v : ℕ} (hv : v < 2 ^ (K + 1)) : bitsVal (wide K v) = v := by
  rw [wide, bitsVal_bitsBE, Nat.mod_eq_of_lt hv]

theorem toNat_testBit_of_lt {K x : ℕ} (hx : x < 2 ^ (K + 1)) : (x.testBit K).toNat = x / 2 ^ K := by
  rw [Nat.toNat_testBit, Nat.mod_eq_of_lt]
  exact (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [pow_succ] at hx; omega)

/-! ### Folding the carry -/

/-- From `A` holding `x < 2^{K+1}` in `K + 1` bits: `A := wide (mfold K x)`, `D := wide ⌊x/2^K⌋`. -/
def maddRest (A D TOP LOW : Fin k) : Prog k :=
  .seq (.prim (.copy D A)) (.seq (.prim (.carry andOp D TOP)) (.seq (push D D)
    (.seq (.prim (.carry andOp A LOW)) (add A D))))

section Rest

variable {A D TOP LOW : Fin k}

theorem run_maddRest (hAD : A ≠ D) (hAT : A ≠ TOP) (hAL : A ≠ LOW) (hDT : D ≠ TOP)
    (hDL : D ≠ LOW) {K x : ℕ} (hx : x < 2 ^ (K + 1)) (s : Store k) (hA : s A = wide K x)
    (hT : s TOP = topM K) (hL : s LOW = lowM K) :
    run (maddRest A D TOP LOW) s =
      Function.update (Function.update s D (wide K (x / 2 ^ K))) A (wide K (mfold K x)) := by
  have hw : wide K x = x.testBit K :: Component.bitsBE K x := by rw [wide, bitsBE_succ]
  have hlK : (Component.bitsBE K x).length = K := by simp
  -- the carry word
  have hD1 : (carryOp andOp (wide K x) (topM K)).2 = x.testBit K :: List.replicate K false := by
    rw [carryOp_andOp _ _ (by simp [topM]), hw, topM, List.zipWith_cons_cons, Bool.and_true,
      zipWith_and_replicate_false _ _ hlK]
  have hD2 : ((x.testBit K :: List.replicate K false) ++
      [hd (x.testBit K :: List.replicate K false)]).tail = wide K (x / 2 ^ K) := by
    rw [hd_cons, List.cons_append, List.tail_cons]
    exact wide_eq (by simp) (by rw [bitsVal_rep_append, toNat_testBit_of_lt hx])
  have hA1 : (carryOp andOp (wide K x) (lowM K)).2 = false :: Component.bitsBE K x := by
    rw [carryOp_andOp _ _ (by simp [lowM]), hw, lowM, List.zipWith_cons_cons, Bool.and_false,
      zipWith_and_replicate_true _ _ hlK]
  have hlt : x % 2 ^ K + x / 2 ^ K < 2 ^ (K + 1) := by
    have h1 := Nat.mod_lt x (show 0 < 2 ^ K by positivity)
    have h2 : x / 2 ^ K < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [pow_succ] at hx; omega)
    have : 2 ^ (K + 1) = 2 * 2 ^ K := by ring
    omega
  have hA2 : (carryOp addBit (false :: Component.bitsBE K x) (wide K (x / 2 ^ K))).2 =
      wide K (mfold K x) := by
    refine wide_eq (by simp) ?_
    rw [bitsVal_add _ _ (by simp), bitsVal_cons_false, bitsVal_bitsBE,
      bitsVal_wide (by
        have : x / 2 ^ K < 2 := (Nat.div_lt_iff_lt_mul (by positivity)).mpr (by rw [pow_succ] at hx; omega)
        have : 2 ≤ 2 ^ (K + 1) := by
          calc 2 = 2 ^ 1 := rfl
            _ ≤ 2 ^ (K + 1) := Nat.pow_le_pow_right (by omega) (by omega)
        omega)]
    simp only [List.length_cons, Component.length_bitsBE]
    rw [Nat.mod_eq_of_lt hlt]; rfl
  simp only [maddRest, run_seq, run_copy, run_push, run_prim, Prim.apply, add]
  simp only [Function.update_self, Function.update_of_ne hDT.symm, Function.update_of_ne hAD,
    Function.update_of_ne hAL.symm, Function.update_of_ne hAD.symm, hA, hT, hL, hD1, hD2,
    hA1, hA2]
  funext t
  simp only [Function.update_apply]
  split_ifs <;> simp_all

theorem noGrow_maddRest : (maddRest A D TOP LOW).NoGrow := rfl

end Rest

/-! ### Addition, doubling, conditional addition -/

/-- `A := A + B` modulo `2^K − 1`. -/
def maddB (A B D TOP LOW : Fin k) : Prog k := .seq (add A B) (maddRest A D TOP LOW)

/-- `A := 2 A` modulo `2^K − 1`. -/
def dblB (A D TOP LOW : Fin k) : Prog k := .seq (add A A) (maddRest A D TOP LOW)

/-- `A := A + B` modulo `2^K − 1` if the first bit of `R` is set. -/
def cmaddB (R A B D TOP LOW : Fin k) : Prog k :=
  .seq (.ifBit R (add A B) (.prim (.carry keepOp A B))) (maddRest A D TOP LOW)

section Ops

variable {R A B D TOP LOW : Fin k}

theorem two_pow_succ_eq (K : ℕ) : 2 ^ (K + 1) = 2 * 2 ^ K := by ring

theorem run_maddB (hAB : A ≠ B) (hAD : A ≠ D) (hAT : A ≠ TOP) (hAL : A ≠ LOW) (hDT : D ≠ TOP)
    (hDL : D ≠ LOW) {K a b : ℕ} (ha : a < 2 ^ K) (hb : b < 2 ^ K) (s : Store k)
    (hA : s A = wide K a) (hB : s B = wide K b) (hT : s TOP = topM K) (hL : s LOW = lowM K) :
    run (maddB A B D TOP LOW) s = Function.update (Function.update s D
      (wide K ((a + b) / 2 ^ K))) A (wide K (mfold K (a + b))) := by
  have hp := two_pow_succ_eq K
  have h1 : run (add A B) s = Function.update s A (wide K (a + b)) := by
    simp only [add, run_prim, Prim.apply, hA, hB]
    congr 1
    refine wide_eq (by simp) ?_
    rw [bitsVal_add _ _ (by simp), bitsVal_wide (by omega), bitsVal_wide (by omega),
      length_wide, Nat.mod_eq_of_lt (by omega)]
  simp only [maddB, run_seq, h1]
  rw [run_maddRest hAD hAT hAL hDT hDL (K := K) (x := a + b) (by omega) _ (by simp) (by simp [hAT.symm, hT])
    (by simp [hAL.symm, hL])]
  funext t; simp only [Function.update_apply]; split_ifs <;> simp_all

theorem run_dblB (hAD : A ≠ D) (hAT : A ≠ TOP) (hAL : A ≠ LOW) (hDT : D ≠ TOP)
    (hDL : D ≠ LOW) {K a : ℕ} (ha : a < 2 ^ K) (s : Store k)
    (hA : s A = wide K a) (hT : s TOP = topM K) (hL : s LOW = lowM K) :
    run (dblB A D TOP LOW) s = Function.update (Function.update s D
      (wide K ((a + a) / 2 ^ K))) A (wide K (mfold K (a + a))) := by
  have hp := two_pow_succ_eq K
  have h1 : run (add A A) s = Function.update s A (wide K (a + a)) := by
    simp only [add, run_prim, Prim.apply, hA]
    congr 1
    refine wide_eq (by simp) ?_
    rw [bitsVal_add _ _ (by simp), bitsVal_wide (by omega), length_wide,
      Nat.mod_eq_of_lt (by omega)]
  simp only [dblB, run_seq, h1]
  rw [run_maddRest hAD hAT hAL hDT hDL (K := K) (x := a + a) (by omega) _ (by simp) (by simp [hAT.symm, hT])
    (by simp [hAL.symm, hL])]
  funext t; simp only [Function.update_apply]; split_ifs <;> simp_all

theorem run_cmaddB (hAB : A ≠ B) (hAD : A ≠ D) (hAT : A ≠ TOP) (hAL : A ≠ LOW) (hDT : D ≠ TOP)
    (hDL : D ≠ LOW) (hAR : A ≠ R) {K a b : ℕ} (ha : a < 2 ^ K) (hb : b < 2 ^ K) (s : Store k)
    (hA : s A = wide K a) (hB : s B = wide K b) (hT : s TOP = topM K) (hL : s LOW = lowM K) :
    run (cmaddB R A B D TOP LOW) s = Function.update (Function.update s D
      (wide K ((a + (hd (s R)).toNat * b) / 2 ^ K))) A
        (wide K (mfold K (a + (hd (s R)).toNat * b))) := by
  have hp := two_pow_succ_eq K
  have h1 : run (.ifBit R (add A B) (.prim (.carry keepOp A B))) s =
      Function.update s A (wide K (a + (hd (s R)).toNat * b)) := by
    rw [run_ifBit]
    split_ifs with h
    · rw [h]
      simp only [add, run_prim, Prim.apply, hA, hB]
      congr 1
      refine wide_eq (by simp) ?_
      rw [bitsVal_add _ _ (by simp), bitsVal_wide (by omega), bitsVal_wide (by omega),
        length_wide, Nat.mod_eq_of_lt (by omega)]
      simp
    · rw [Bool.eq_false_iff.mpr h]
      simp only [run_prim, Prim.apply, hA, carryOp_keepOp, Bool.toNat_false, zero_mul,
        add_zero]
  simp only [cmaddB, run_seq, h1]
  rw [run_maddRest hAD hAT hAL hDT hDL (K := K) (x := a + (hd (s R)).toNat * b) (by cases hd (s R) <;> simp <;> omega) _ (by simp)
    (by simp [hAT.symm, hT]) (by simp [hAL.symm, hL])]
  funext t; simp only [Function.update_apply]; split_ifs <;> simp_all

end Ops

/-! ### The canonical representative -/

/-- `A := 0` if `A = 2^K − 1`, through the scratch `D` and `ONE = 0^K 1`. -/
def canonB (A D ONE : Fin k) : Prog k :=
  .seq (.prim (.copy D A)) (.seq (add D ONE)
    (.ifBit D (setZero A) (.prim (.carry keepOp A A))))

theorem run_canonB {A D ONE : Fin k} (hAD : A ≠ D) (hAO : A ≠ ONE) (hDO : D ≠ ONE) {K v : ℕ}
    (hv : v < 2 ^ K) (s : Store k) (hA : s A = wide K v) (hO : s ONE = oneM K) :
    run (canonB A D ONE) s =
      Function.update (Function.update s D (wide K (v + 1))) A (wide K (canonV K v)) := by
  have hp := two_pow_succ_eq K
  have hD : (carryOp addBit (wide K v) (oneM K)).2 = wide K (v + 1) := by
    refine wide_eq (by simp) ?_
    rw [bitsVal_add _ _ (by simp [oneM]), bitsVal_wide (by omega), oneM, bitsVal_rep_append,
      length_wide, Nat.mod_eq_of_lt (by simp; omega)]
    rfl
  have hhd : hd (wide K (v + 1)) = true ↔ v = 2 ^ K - 1 := by
    rw [hd_eq_true_iff (length_wide K _), bitsVal_wide (by omega)]; omega
  simp only [canonB, run_seq, run_copy, add, run_prim, Prim.apply, Function.update_self,
    Function.update_of_ne hDO.symm, hA, hO, hD, run_ifBit, Function.update_of_ne hAD]
  split_ifs with h
  · have hv' : v = 2 ^ K - 1 := hhd.mp h
    simp only [run_setZero, Function.update_of_ne hAD, hA, length_wide, canonV, hv', ite_true]
    rw [wide_zero, ← hv']
    funext t; simp only [Function.update_apply]; split_ifs <;> simp_all
  · have hv' : ¬ v = 2 ^ K - 1 := fun e => h (hhd.mpr e)
    simp only [run_prim, Prim.apply, Function.update_of_ne hAD, hA, carryOp_keepOp, canonV,
      hv', ite_false]
    funext t; simp only [Function.update_apply]; split_ifs <;> simp_all

end SigabaNeo.ComponentMachines.RingArithmetic

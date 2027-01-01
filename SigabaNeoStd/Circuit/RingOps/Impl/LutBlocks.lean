import SigabaNeoStd.Circuit.RingOps.Impl.LutProg

/-!
# Blocks of the `LutCoefs` program on binary words

Lemmas on words `bitsBE (n + 1) a` of a fixed width:

* `run_addModB'`, `run_condSub'`: the modular addition and reduction of
  `SigabaNeoStd.Machines.Prog.WordModBlocks` with the values in the words;
* `hd_sub_bitsBE`: the first digit of `a − b` (modulo `2^{n+1}`) is `a < b` for `a, b < 2^n`;
* `run_condAdd`: `P := P + A` exactly when both sign digits are `0`;
* `carryOp_xorOp_low`: the complement of the low `K` bits of a wide register;
* `hd_carryOp_parOp`: the parity digit.
-/

namespace SigabaNeo.Circuit.RingOps.LutTM

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.RingArithmetic

variable {k : ℕ}

/-! ### Words -/

theorem bitsBE_zero (n : ℕ) : Component.bitsBE n 0 = List.replicate n false :=
  (eq_bitsBE (by simp) (bitsVal_replicate_false n)).symm

theorem bitsVal_bitsBE_of_lt' {n a : ℕ} (ha : a < 2 ^ n) : bitsVal (Component.bitsBE n a) = a := by
  rw [bitsVal_bitsBE, Nat.mod_eq_of_lt ha]

theorem bitsBE_eq_of {l : List Bool} {n a : ℕ} (hl : l.length = n) (hv : bitsVal l = a) :
    l = Component.bitsBE n a := eq_bitsBE hl hv

theorem replicate_eq_bitsBE (n : ℕ) : List.replicate n false = Component.bitsBE n 0 :=
  (bitsBE_zero n).symm

/-! ### Modular blocks with values -/

theorem run_addModB' {x y q c : Fin k} (hxq : x ≠ q) (hxc : x ≠ c) (hqc : q ≠ c) (s : Tape.Store k)
    {n a b m : ℕ} (hx : s x = Component.bitsBE (n + 1) a) (hy : s y = Component.bitsBE (n + 1) b)
    (hq : s q = Component.bitsBE (n + 1) m) (hm : m < 2 ^ n) (ha : a < m) (hb : b < m) :
    run (addModB x y q c) s =
      Function.update (Function.update s c []) x (Component.bitsBE (n + 1) ((a + b) % m)) := by
  have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have va : bitsVal (s x) = a := by rw [hx]; exact bitsVal_bitsBE_of_lt' (by omega)
  have vb : bitsVal (s y) = b := by rw [hy]; exact bitsVal_bitsBE_of_lt' (by omega)
  have vm : bitsVal (s q) = m := by rw [hq]; exact bitsVal_bitsBE_of_lt' (by omega)
  obtain ⟨r, hrl, hrv, hrun⟩ := run_addModB hxq hxc hqc s (n := n) (by rw [hx]; simp) (by rw [hy]; simp)
    (by rw [hq]; simp) (by rw [vm]; exact hm) (by rw [va, vm]; exact ha) (by rw [vb, vm]; exact hb)
  rw [hrun, bitsBE_eq_of hrl (by rw [hrv, va, vb, vm])]

theorem run_condSub' {t q c : Fin k} (htq : t ≠ q) (htc : t ≠ c) (hqc : q ≠ c) (s : Tape.Store k)
    {n a m : ℕ} (hx : s t = Component.bitsBE (n + 1) a) (hq : s q = Component.bitsBE (n + 1) m)
    (hm : m < 2 ^ n) (ha : a < 2 * m) :
    run (condSub t q c) s =
      Function.update (Function.update s c []) t (Component.bitsBE (n + 1) (a % m)) := by
  have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have va : bitsVal (s t) = a := by rw [hx]; exact bitsVal_bitsBE_of_lt' (by omega)
  have vm : bitsVal (s q) = m := by rw [hq]; exact bitsVal_bitsBE_of_lt' (by omega)
  obtain ⟨r, hrl, hrv, hrun⟩ := run_condSub htq htc hqc s (n := n) (by rw [hx]; simp) (by rw [hq]; simp)
    (by rw [vm]; exact hm) (by rw [va, vm]; exact ha)
  rw [hrun, bitsBE_eq_of hrl (by rw [hrv, va, vm])]

theorem carryOp_add_bitsBE {n a b : ℕ} (h : a + b < 2 ^ n) :
    (carryOp addBit (Component.bitsBE n a) (Component.bitsBE n b)).2 = Component.bitsBE n (a + b) := by
  refine bitsBE_eq_of (by simp) ?_
  rw [bitsVal_add _ _ (by simp), bitsVal_bitsBE_of_lt' (by omega), bitsVal_bitsBE_of_lt' (by omega),
    Component.length_bitsBE, Nat.mod_eq_of_lt h]

/-- The first digit of a difference of words of `n + 1` bits holding values below `2^n` is the
borrow. -/
theorem hd_sub_bitsBE {n a b : ℕ} (ha : a < 2 ^ n) (hb : b < 2 ^ n) :
    hd (carryOp subBit (Component.bitsBE (n + 1) a) (Component.bitsBE (n + 1) b)).2 = decide (a < b) := by
  have hp : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
  have va : bitsVal (Component.bitsBE (n + 1) a) = a := bitsVal_bitsBE_of_lt' (by omega)
  have vb : bitsVal (Component.bitsBE (n + 1) b) = b := bitsVal_bitsBE_of_lt' (by omega)
  have hl : (carryOp subBit (Component.bitsBE (n + 1) a) (Component.bitsBE (n + 1) b)).2.length = n + 1 := by
    simp
  by_cases h : a < b
  · have := bitsVal_carryOp_sub_of_lt (a := Component.bitsBE (n + 1) a) (b := Component.bitsBE (n + 1) b)
      (by simp) (by rw [va, vb]; exact h)
    rw [va, vb, Component.length_bitsBE] at this
    rw [decide_eq_true h, hd_eq_true_iff hl]
    omega
  · have := bitsVal_carryOp_sub_of_le (a := Component.bitsBE (n + 1) a) (b := Component.bitsBE (n + 1) b)
      (by simp) (by rw [va, vb]; omega)
    rw [va, vb] at this
    rw [decide_eq_false h, Bool.eq_false_iff, ne_eq, hd_eq_true_iff hl]
    omega

/-! ### The conditional addition -/

theorem run_condAdd (D1 D2 P A : Fin 68) (s : Tape.Store 68) :
    run (condAdd D1 D2 P A) s = Function.update s P
      (if hd (s D1) = false ∧ hd (s D2) = false then (carryOp addBit (s P) (s A)).2 else s P) := by
  simp only [condAdd, run_ifBit, run_prim, Prim.apply, carryOp_keepOp, add]
  cases hd (s D1) <;> cases hd (s D2) <;> simp

/-- The test `v = t` from the two borrows. -/
theorem condAdd_test {n v t : ℕ} (hv : v < 2 ^ n) (ht : t < 2 ^ n) :
    (hd (carryOp subBit (Component.bitsBE (n + 1) v) (Component.bitsBE (n + 1) t)).2 = false ∧
      hd (carryOp subBit (Component.bitsBE (n + 1) t) (Component.bitsBE (n + 1) v)).2 = false) ↔ v = t := by
  rw [hd_sub_bitsBE hv ht, hd_sub_bitsBE ht hv]
  simp only [decide_eq_false_iff_not, not_lt]
  omega

/-! ### Complement and parity -/

theorem carryOp_xorOp : ∀ xs ys : List Bool, xs.length = ys.length →
    (carryOp xorOp xs ys).2 = List.zipWith xor xs ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [carryOp, xorOp, List.headD_cons, List.tail_cons, List.zipWith_cons_cons]
    rw [carryOp_xorOp xs ys (by simpa using h)]

theorem zipWith_xor_true : ∀ (l : List Bool) (n : ℕ), l.length = n →
    List.zipWith xor l (List.replicate n true) = l.map (!·)
  | [], 0, _ => rfl
  | [], _ + 1, h => by simp at h
  | _ :: _, 0, h => by simp at h
  | x :: l, n + 1, h => by
    simp only [List.replicate_succ, List.zipWith_cons_cons, List.map_cons, Bool.xor_true]
    rw [zipWith_xor_true l n (by simpa using h)]

theorem bitsVal_map_not : ∀ l : List Bool, bitsVal (l.map (!·)) + bitsVal l = 2 ^ l.length - 1
  | [] => by simp [bitsVal]
  | x :: l => by
    have ih := bitsVal_map_not l
    have h1 : 1 ≤ 2 ^ l.length := Nat.one_le_two_pow
    simp only [List.map_cons, bitsVal, List.length_map, List.length_cons, pow_succ]
    cases x <;> simp <;> omega

/-- The complement of the low `K` bits: `2^K − 1 − a`. -/
theorem carryOp_xorOp_low {K a : ℕ} (ha : a < 2 ^ K) :
    (carryOp xorOp (wide K a) (lowM K)).2 = wide K (2 ^ K - 1 - a) := by
  rw [carryOp_xorOp _ _ (by simp [lowM]), wide, bitsBE_succ, lowM, List.zipWith_cons_cons,
    Bool.xor_false, zipWith_xor_true _ K (by simp)]
  have hb : a.testBit K = false := Nat.testBit_eq_false_of_lt ha
  rw [hb]
  refine bitsBE_eq_of (by simp) ?_
  have := bitsVal_map_not (Component.bitsBE K a)
  rw [Component.length_bitsBE, bitsVal_bitsBE_of_lt' ha] at this
  simp only [bitsVal, Bool.toNat_false, zero_mul, zero_add]
  omega

theorem bitsBE_succ_last (n a : ℕ) :
    Component.bitsBE (n + 1) a = Component.bitsBE n (a / 2) ++ [a.testBit 0] := by
  simp only [Component.bitsBE, List.range_succ_eq_map, List.map_cons, List.map_map, List.reverse_cons]
  congr 2
  exact List.map_congr_left fun i _ => by simp [Nat.testBit_div_two]

theorem carryOp_parOp : ∀ (l : List Bool) (x : Bool),
    carryOp parOp (l ++ [x]) (List.replicate l.length false ++ [true]) =
      (x, List.replicate (l.length + 1) x)
  | [], x => by simp [carryOp, parOp]
  | a :: l, x => by
    have ih := carryOp_parOp l x
    simp only [List.cons_append, List.length_cons, List.replicate_succ, carryOp,
      List.headD_cons, List.tail_cons, ih, parOp]
    simp

/-- The parity digit: `hd` of the result is the last digit of the first word. -/
theorem hd_carryOp_parOp {n a : ℕ} :
    hd (carryOp parOp (Component.bitsBE (n + 1) a) (Component.bitsBE (n + 1) 1)).2 = decide (a % 2 = 1) := by
  have e2 : Component.bitsBE (n + 1) 1 = List.replicate n false ++ [true] := by
    rw [bitsBE_succ_last]; simp [bitsBE_zero]
  have h := carryOp_parOp (Component.bitsBE n (a / 2)) (a.testBit 0)
  rw [Component.length_bitsBE] at h
  rw [bitsBE_succ_last, e2, h]
  simp only [List.replicate_succ, hd_cons]
  rw [Nat.testBit_zero]

end SigabaNeo.Circuit.RingOps.LutTM

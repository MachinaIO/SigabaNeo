import SigabaNeoStd.Machines.ComponentMachine.Sampler.Horner
import SigabaNeoStd.Machines.ComponentMachine.Sampler.Samp

/-!
# The centered binomial coefficient

A `CBD(η)` coefficient of `2 η` coins `c` is `#{i < η : c_i} − #{i < η : c_{η + i}}` modulo
`q = 2^K − 1`. The inner program `innerC` adds the first `η` coins one by one into the register
`12` modulo `q` (`addModB`), then subtracts the next `η` (`subModB`). The extra program `extraC`
doubles the coin template of tape `10` (`2 η` coins per coefficient).
-/

namespace SigabaNeo.ComponentMachines.Sampler

open Cslib SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

/-! ### Modular addition and subtraction of a small word -/

theorem run_addModB' {x y q c : Fin k} (hxq : x ≠ q) (hxc : x ≠ c) (hqc : q ≠ c)
    (s : Store k) {n : ℕ} (hlx : (s x).length = n + 1) (hly : (s y).length = n + 1)
    (hlq : (s q).length = n + 1) (hq : bitsVal (s q) < 2 ^ n) (hx : bitsVal (s x) < bitsVal (s q))
    (hy : bitsVal (s y) ≤ bitsVal (s q)) :
    ∃ r : List Bool, r.length = n + 1 ∧
      bitsVal r = (bitsVal (s x) + bitsVal (s y)) % bitsVal (s q) ∧
      run (addModB x y q c) s = Function.update (Function.update s c []) x r := by
  set u := (carryOp addBit (s x) (s y)).2 with hu
  have hul : u.length = n + 1 := by simp [hu, hlx]
  have huv : bitsVal u = bitsVal (s x) + bitsVal (s y) :=
    bitsVal_carryOp_add (by rw [hlx, hly]) (by rw [hlx, pow_succ]; omega)
  obtain ⟨r, hrl, hrv, hrun⟩ := run_condSub hxq hxc hqc (Function.update s x u) (n := n)
    (by simpa using hul) (by simpa [Function.update_of_ne hxq.symm] using hlq)
    (by simpa [Function.update_of_ne hxq.symm] using hq)
    (by simp [Function.update_of_ne hxq.symm, huv]; omega)
  refine ⟨r, hrl, ?_, ?_⟩
  · simpa [Function.update_of_ne hxq.symm, huv] using hrv
  · rw [addModB, run_seq, run_prim, Prim.apply, ← hu, hrun, update_update_update hxc]

theorem run_subModB' {x y q c : Fin k} (hxy : x ≠ y) (hxq : x ≠ q) (hxc : x ≠ c) (hqc : q ≠ c)
    (s : Store k) {n : ℕ} (hlx : (s x).length = n + 1) (hly : (s y).length = n + 1)
    (hlq : (s q).length = n + 1) (hq : bitsVal (s q) < 2 ^ n) (hx : bitsVal (s x) < bitsVal (s q))
    (hy : bitsVal (s y) ≤ bitsVal (s q)) :
    ∃ r : List Bool, r.length = n + 1 ∧
      bitsVal r = (bitsVal (s x) + bitsVal (s q) - bitsVal (s y)) % bitsVal (s q) ∧
      run (subModB x y q c) s = Function.update (Function.update s c []) x r := by
  set u := (carryOp addBit (s x) (s q)).2 with hu
  have hul : u.length = n + 1 := by simp [hu, hlx]
  have huv : bitsVal u = bitsVal (s x) + bitsVal (s q) :=
    bitsVal_carryOp_add (by rw [hlx, hlq]) (by rw [hlx, pow_succ]; omega)
  set v := (carryOp subBit u (s y)).2 with hv
  have hvl : v.length = n + 1 := by simp [hv, hul]
  have hvv : bitsVal v = bitsVal (s x) + bitsVal (s q) - bitsVal (s y) := by
    rw [hv, bitsVal_carryOp_sub_of_le (by rw [hul, hly]) (by omega), huv]
  obtain ⟨r, hrl, hrv, hrun⟩ := run_condSub hxq hxc hqc (Function.update s x v) (n := n)
    (by simpa using hvl) (by simpa [Function.update_of_ne hxq.symm] using hlq)
    (by simpa [Function.update_of_ne hxq.symm] using hq)
    (by simp [Function.update_of_ne hxq.symm, hvv]; omega)
  refine ⟨r, hrl, ?_, ?_⟩
  · simpa [Function.update_of_ne hxq.symm, hvv] using hrv
  · rw [subModB, run_seq, run_prim, Prim.apply, run_seq, run_prim, Prim.apply,
      Function.update_self, Function.update_of_ne hxy.symm, Function.update_idem, ← hu, ← hv, hrun,
      update_update_update hxc]

/-! ### The inner program -/

/-- Read the next coin `b` into tape `15` as the word `0^K b`, then apply `op`. -/
def cbdStep (op : Prog 20) : Prog 20 :=
  .seq (.prim (.copy 15 9)) <| .seq (push 15 11) <| .seq (.prim (.tail 11)) <|
    .seq op (.prim (.clear 15))

def incStep : Prog 20 := cbdStep (addModB 12 15 8 14)
def decStep : Prog 20 := cbdStep (subModB 12 15 8 14)

def innerC : Prog 20 :=
  .seq (.prim (.copy 13 6)) <| .seq (.loop 13 incStep) <| .seq (.prim (.copy 13 6)) (.loop 13 decStep)

/-- The number of ones among the first `i` coins. -/
def cntB (c : List Bool) (i : ℕ) : ℕ := ∑ j : Fin i, if c.getD j false then 1 else 0

theorem cntB_succ (c : List Bool) (i : ℕ) :
    cntB c (i + 1) = cntB c i + (c.getD i false).toNat := by
  rw [cntB, Fin.sum_univ_castSucc]
  congr 1
  simp only [Fin.val_last]
  split <;> rename_i h
  · rw [h]; rfl
  · rw [Bool.eq_false_iff.mpr h]; rfl

/-- The stages of a loop of `cbdStep`: the register holds `(z i).val`, `i` coins consumed. -/
def cbdG (K : ℕ) (t : Store 20) (z : ℕ → ZMod (2 ^ K - 1)) (i : ℕ) : Store 20 :=
  Function.update (Function.update t 12 (Circuit.Component.bitsBE (K + 1) (z i).val)) 11 ((t 11).drop i)

theorem bitsVal_small {K : ℕ} (hK : 1 ≤ K) (v : ℕ) (hv : v < 2 ^ K - 1) :
    bitsVal (Circuit.Component.bitsBE (K + 1) v) = v := by
  rw [bitsVal_bitsBE, Nat.mod_eq_of_lt]
  rw [Nat.pow_succ]; omega

theorem push_coin (K : ℕ) (b : Bool) : (rp false (K + 1) ++ [b]).tail = rp false K ++ [b] := by
  simp [rp, List.replicate_succ]

theorem bitsVal_coin (K : ℕ) (b : Bool) : bitsVal (rp false K ++ [b]) = b.toNat := by
  rw [bitsVal_append_one]
  have : bitsVal (rp false K) = 0 := by
    induction K with
    | zero => rfl
    | succ K ih => simp [rp, List.replicate_succ, bitsVal] at ih ⊢; exact ih
  rw [this]; simp

theorem hd_drop : ∀ (l : List Bool) (i : ℕ), hd (l.drop i) = l.getD i false
  | [], i => by cases i <;> rfl
  | a :: l, 0 => rfl
  | a :: l, i + 1 => by simp [hd_drop l i]

theorem cbd_step {K : ℕ} (hK : 1 ≤ K) (op : Prog 20) (t : Store 20)
    (z : ℕ → ZMod (2 ^ K - 1)) (h8 : t 8 = false :: rp true K) (h9 : t 9 = rp false (K + 1))
    (h14 : t 14 = []) (h15 : t 15 = []) {i : ℕ} (hi : i < (t 11).length)
    (hop : ∀ s : Store 20, s 12 = Circuit.Component.bitsBE (K + 1) (z i).val →
      s 15 = rp false K ++ [((t 11).getD i false)] → s 8 = false :: rp true K →
      run op s = Function.update (Function.update s 14 []) 12
        (Circuit.Component.bitsBE (K + 1) (z (i + 1)).val))
    (w : List Bool) :
    run (cbdStep op) (Function.update (cbdG K t z i) 13 w) =
      Function.update (cbdG K t z (i + 1)) 13 w := by
  have hd' : hd ((t 11).drop i) = (t 11).getD i false := hd_drop _ _
  simp only [cbdStep, run_seq, run_copy, run_push, run_tail, run_clear]
  set s0 := Function.update (cbdG K t z i) 13 w
  have e9 : s0 9 = rp false (K + 1) := by simp [s0, cbdG, h9]
  have e11 : s0 11 = (t 11).drop i := by simp [s0, cbdG]
  rw [e9]
  set s1 := Function.update s0 15 (rp false (K + 1))
  have e11' : s1 11 = (t 11).drop i := by simp [s1, e11]
  have e15 : s1 15 = rp false (K + 1) := by simp [s1]
  rw [e15, e11', hd', push_coin]
  have e11'' : Function.update s1 15 (rp false K ++ [(t 11).getD i false]) 11 = (t 11).drop i := by
    simp [s1, e11]
  rw [e11'']
  set s2 := Function.update (Function.update s1 15 (rp false K ++ [(t 11).getD i false])) 11
    ((t 11).drop i).tail
  rw [hop s2 (by simp [s2, s1, s0, cbdG]) (by simp [s2]) (by simp [s2, s1, s0, cbdG, h8])]
  funext x
  by_cases x12 : x = 12
  · subst x12; simp [cbdG]
  by_cases x14 : x = 14
  · subst x14; simp [s2, s1, s0, cbdG, h14]
  by_cases x15 : x = 15
  · subst x15; simp [cbdG, h15]
  by_cases x11 : x = 11
  · subst x11; simp [s2, s1, s0, cbdG, List.tail_drop]
  by_cases x13 : x = 13
  · subst x13; simp [s2, s1, s0, cbdG]
  simp [s2, s1, s0, cbdG, x12, x14, x15, x11, x13]

theorem hop_inc {K : ℕ} (hK : 1 ≤ K) (a b : ZMod (2 ^ K - 1)) (cb : Bool)
    (hab : b = a + (cb.toNat : ZMod (2 ^ K - 1))) (s : Store 20)
    (h12 : s 12 = Circuit.Component.bitsBE (K + 1) a.val) (h15 : s 15 = rp false K ++ [cb])
    (h8 : s 8 = false :: rp true K) :
    run (addModB 12 15 8 14) s = Function.update (Function.update s 14 [])
      12 (Circuit.Component.bitsBE (K + 1) b.val) := by
  have h2 : 2 ≤ 2 ^ K := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hK
  haveI : NeZero (2 ^ K - 1) := ⟨by omega⟩
  have ha : a.val < 2 ^ K - 1 := ZMod.val_lt a
  have hq : bitsVal (s 8) = 2 ^ K - 1 := by rw [h8, bitsVal_q]
  obtain ⟨r, hrl, hrv, hrun⟩ := run_addModB' (x := 12) (y := 15) (q := 8) (c := 14)
    (by decide) (by decide) (by decide) s (n := K) (by simp [h12]) (by simp [h15])
    (by simp [h8]) (by rw [hq]; omega) (by rw [h12, hq, bitsVal_small hK _ ha]; exact ha)
    (by rw [h15, hq, bitsVal_coin]; cases cb <;> simp <;> omega)
  rw [hrun, eq_bitsBE hrl (x := b.val) (by
    rw [hrv, h12, h15, hq, bitsVal_small hK _ ha, bitsVal_coin, hab, ZMod.val_add,
      ZMod.val_natCast, Nat.add_mod_mod])]

theorem hop_dec {K : ℕ} (hK : 1 ≤ K) (a b : ZMod (2 ^ K - 1)) (cb : Bool)
    (hab : b = a - (cb.toNat : ZMod (2 ^ K - 1))) (s : Store 20)
    (h12 : s 12 = Circuit.Component.bitsBE (K + 1) a.val) (h15 : s 15 = rp false K ++ [cb])
    (h8 : s 8 = false :: rp true K) :
    run (subModB 12 15 8 14) s = Function.update (Function.update s 14 [])
      12 (Circuit.Component.bitsBE (K + 1) b.val) := by
  have h2 : 2 ≤ 2 ^ K := by
    calc 2 = 2 ^ 1 := rfl
      _ ≤ 2 ^ K := Nat.pow_le_pow_right (by omega) hK
  haveI : NeZero (2 ^ K - 1) := ⟨by omega⟩
  have ha : a.val < 2 ^ K - 1 := ZMod.val_lt a
  have hq : bitsVal (s 8) = 2 ^ K - 1 := by rw [h8, bitsVal_q]
  have hcb : cb.toNat ≤ 2 ^ K - 1 := by cases cb <;> simp <;> omega
  obtain ⟨r, hrl, hrv, hrun⟩ := run_subModB' (x := 12) (y := 15) (q := 8) (c := 14)
    (by decide) (by decide) (by decide) (by decide) s (n := K) (by simp [h12]) (by simp [h15])
    (by simp [h8]) (by rw [hq]; omega) (by rw [h12, hq, bitsVal_small hK _ ha]; exact ha)
    (by rw [h15, hq, bitsVal_coin]; exact hcb)
  rw [hrun, eq_bitsBE hrl (x := b.val) (by
    rw [hrv, h12, h15, hq, bitsVal_small hK _ ha, bitsVal_coin, ← ZMod.val_natCast,
      Nat.cast_sub (by omega), Nat.cast_add, ZMod.natCast_zmod_val, ZMod.natCast_self, hab]
    ring_nf)]

/-! ### The two loops -/

theorem cntB_zero (c : List Bool) : cntB c 0 = 0 := rfl

theorem cntB_congr {l l' : List Bool} {i : ℕ} (h : ∀ j < i, l.getD j false = l'.getD j false) :
    cntB l i = cntB l' i :=
  Finset.sum_congr rfl fun j _ => by rw [h j j.isLt]

/-- The value of a `CBD(η)` coefficient modulo `q`. -/
def cbdVal (K X : ℕ) (c : List Bool) : ℕ :=
  ((cntB c X : ZMod (2 ^ K - 1)) - (cntB (c.drop X) X : ZMod (2 ^ K - 1))).val

theorem cbdG_zero {K : ℕ} (t : Store 20) (z : ℕ → ZMod (2 ^ K - 1))
    (h12 : t 12 = Circuit.Component.bitsBE (K + 1) (z 0).val) : cbdG K t z 0 = t := by
  rw [cbdG, ← h12, Function.update_eq_self, List.drop_zero, Function.update_eq_self]

theorem run_loopInc {K X : ℕ} (hK : 1 ≤ K) (t : Store 20) (h8 : t 8 = false :: rp true K)
    (h9 : t 9 = rp false (K + 1)) (h14 : t 14 = []) (h15 : t 15 = []) (hX : X ≤ (t 11).length)
    (z : ℕ → ZMod (2 ^ K - 1))
    (hz : ∀ i, z (i + 1) = z i + (((t 11).getD i false).toNat : ZMod (2 ^ K - 1))) :
    run (.loop 13 incStep) (Function.update (cbdG K t z 0) 13 (rp true X)) =
      Function.update (cbdG K t z X) 13 [] := by
  have := run_stage 13 incStep (cbdG K t z) (rp true X) fun j hj w =>
    cbd_step hK _ t z h8 h9 h14 h15 (by simp at hj; omega) (fun s e12 e15 e8 =>
      hop_inc hK _ _ _ (hz j) s e12 e15 e8) w
  simpa using this

theorem run_loopDec {K X : ℕ} (hK : 1 ≤ K) (t : Store 20) (h8 : t 8 = false :: rp true K)
    (h9 : t 9 = rp false (K + 1)) (h14 : t 14 = []) (h15 : t 15 = []) (hX : X ≤ (t 11).length)
    (z : ℕ → ZMod (2 ^ K - 1))
    (hz : ∀ i, z (i + 1) = z i - (((t 11).getD i false).toNat : ZMod (2 ^ K - 1))) :
    run (.loop 13 decStep) (Function.update (cbdG K t z 0) 13 (rp true X)) =
      Function.update (cbdG K t z X) 13 [] := by
  have := run_stage 13 decStep (cbdG K t z) (rp true X) fun j hj w =>
    cbd_step hK _ t z h8 h9 h14 h15 (by simp at hj; omega) (fun s e12 e15 e8 =>
      hop_dec hK _ _ _ (hz j) s e12 e15 e8) w
  simpa using this

theorem run_innerC {K X : ℕ} (hK : 1 ≤ K) (t : Store 20) (h6 : t 6 = rp true X)
    (h8 : t 8 = false :: rp true K) (h9 : t 9 = rp false (K + 1))
    (h12 : t 12 = rp false (K + 1)) (h13 : t 13 = []) (h14 : t 14 = []) (h15 : t 15 = [])
    (hX : 2 * X ≤ (t 11).length) :
    run innerC t = Function.update (Function.update t 11 ((t 11).drop (2 * X))) 12
      (Circuit.Component.bitsBE (K + 1) (cbdVal K X ((t 11).take (2 * X)))) := by
  set z1 : ℕ → ZMod (2 ^ K - 1) := fun i => (cntB (t 11) i : ZMod (2 ^ K - 1))
  have e0 : cbdG K t z1 0 = t := cbdG_zero t z1 (by simp [z1, cntB_zero, h12, bitsBE_zero])
  have hz1 : ∀ i, z1 (i + 1) = z1 i + (((t 11).getD i false).toNat : ZMod (2 ^ K - 1)) := fun i => by
    simp only [z1, cntB_succ]; push_cast; rfl
  have r1 : run (.prim (.copy 13 6)) t = Function.update (cbdG K t z1 0) 13 (rp true X) := by
    rw [e0, run_copy, h6]
  set t' := Function.update (cbdG K t z1 X) 13 [] with ht'
  set c' := (t 11).drop X
  have e11 : t' 11 = c' := by simp [t', cbdG, c']
  set z2 : ℕ → ZMod (2 ^ K - 1) := fun i => z1 X - (cntB c' i : ZMod (2 ^ K - 1))
  have e0' : cbdG K t' z2 0 = t' := cbdG_zero t' z2 (by simp [t', cbdG, z2, cntB_zero])
  have hz2 : ∀ i, z2 (i + 1) = z2 i - (((t' 11).getD i false).toNat : ZMod (2 ^ K - 1)) :=
    fun i => by simp only [z2, e11, cntB_succ]; push_cast; ring
  have r2 : run (.prim (.copy 13 6)) t' = Function.update (cbdG K t' z2 0) 13 (rp true X) := by
    rw [e0', run_copy]; simp [t', cbdG, h6]
  rw [innerC, run_seq, r1, run_seq, run_loopInc hK t h8 h9 h14 h15 (by omega) z1 hz1, ← ht',
    run_seq, r2, run_loopDec hK t' (by simp [t', cbdG, h8]) (by simp [t', cbdG, h9])
      (by simp [t', cbdG, h14]) (by simp [t', cbdG, h15]) (by rw [e11]; simp [c']; omega) z2 hz2]
  have hv : (z2 X).val = cbdVal K X ((t 11).take (2 * X)) := by
    simp only [z2, z1, cbdVal]
    congr 2
    · congr 1; apply cntB_congr; intro j hj
      simp [List.getD_eq_getElem?_getD, List.getElem?_take, show j < 2 * X by omega]
    · congr 1; apply cntB_congr; intro j hj
      simp [c', List.getD_eq_getElem?_getD, List.getElem?_take, List.getElem?_drop,
        show X + j < 2 * X by omega]
  funext x
  by_cases x12 : x = 12
  · subst x12; simp [cbdG, hv]
  by_cases x11 : x = 11
  · subst x11; simp [cbdG, t', c', List.drop_drop, two_mul]
  by_cases x13 : x = 13
  · subst x13; simp [cbdG, t', h13]
  simp [cbdG, t', x12, x11, x13]

/-! ### Steps -/

def RC (X M : ℕ) : ℕ := 2 * M + 3 + (1 + if X = 0 then 1 else X * (2 * M + 4 + (20 * M + 32))) +
  (2 * M + 3 + (1 + if X = 0 then 1 else X * (2 * M + 4 + (22 * M + 35))))

theorem cnt_incStep (M : ℕ) (s : Store 20) : cnt M incStep s = 20 * M + 32 := by
  simp only [incStep, cbdStep, addModB, condSub, add, sub, push, sin, cnt, Prim.pad, ite_self]
  ring

theorem cnt_decStep (M : ℕ) (s : Store 20) : cnt M decStep s = 22 * M + 35 := by
  simp only [decStep, cbdStep, subModB, condSub, add, sub, push, sin, cnt, Prim.pad, ite_self]
  ring

theorem noGrow_innerC : innerC.NoGrow := by
  simp [Prog.NoGrow, Prog.noGrowB, innerC, incStep, decStep, cbdStep, addModB, subModB, condSub,
    add, sub, push, sin, Prim.noGrowB]

theorem cnt_innerC (M X : ℕ) (t : Store 20) (h6 : t 6 = rp true X) :
    cnt M innerC t = RC X M := by
  have hp : (Prog.seq (.prim (.copy 13 6)) (.loop 13 incStep)).Preserves 6 := by
    simp [incStep, cbdStep, addModB, condSub, add, sub, push, sin, Prog.Preserves, Prim.writes]
  have hcf : (Prog.seq (.prim (.copy 13 6)) (.loop 13 incStep)).CoinFree :=
    coinFree_of_noGrow (by
      simp [Prog.NoGrow, Prog.noGrowB, incStep, cbdStep, addModB, condSub, add, sub, push, sin,
        Prim.noGrowB])
  have h6' := run_eq_of_preserves _ hcf hp t
  show cnt M (.prim _) t + (cnt M (.loop 13 incStep) (run (.prim _) t) +
    (cnt M (.prim _) (run (.loop 13 incStep) (run (.prim _) t)) +
      cnt M (.loop 13 decStep) (run (.prim _) (run (.loop 13 incStep) (run (.prim _) t))))) = _
  rw [cnt_loop_const M 13 _ _ (R := 20 * M + 32) fun _ _ => cnt_incStep M _,
    cnt_loop_const M 13 _ _ (R := 22 * M + 35) fun _ _ => cnt_decStep M _]
  have h6'' : (run (.loop 13 incStep) (Function.update t 13 (List.replicate X true))) 6 =
      List.replicate X true := by
    simp only [run_seq, run_copy, h6, rp] at h6'; exact h6'
  simp [cnt, Prim.pad, h6, h6'', RC, rp]
  ring

/-- **`innerC` meets the specification of the coefficient loop**. -/
theorem innerSpec_C {X K : ℕ} (hK : 1 ≤ K) :
    InnerSpec innerC X (2 * X) K [] (cbdVal K X) (RC X) where
  hrun t h6 h8 h9 h12 h13 h14 h15 _ hX := run_innerC hK t h6 h8 h9 h12 h13 h14 h15 hX
  hcnt M t h6 := cnt_innerC M X t h6
  lo M := by unfold RC; split_ifs with h <;> [simp [h]; nlinarith]
  hi M := by unfold RC; split_ifs <;> nlinarith
  noGrow := noGrow_innerC
  obl := by
    unfold innerC incStep decStep cbdStep addModB subModB push sin
    exact .seq (.prim _) (.seq (.loop _ (.seq (.prim _) (.seq (.ifBit _ (.prim _) (.prim _) rfl)
      (.seq (.prim _) (.seq (.seq (.prim _) (obl_condSub _ _ _)) (.prim _))))))
      (.seq (.prim _) (.loop _ (.seq (.prim _) (.seq (.ifBit _ (.prim _) (.prim _) rfl)
      (.seq (.prim _) (.seq (.seq (.prim _) (.seq (.prim _) (obl_condSub _ _ _))) (.prim _))))))))
  wf := by
    simp [innerC, incStep, decStep, cbdStep, addModB, subModB, condSub, add, sub, push, sin,
      Prog.WF, Prog.Preserves, Prim.writes]
  pres5 := by
    simp [innerC, incStep, decStep, cbdStep, addModB, subModB, condSub, add, sub, push, sin,
      Prog.Preserves, Prim.writes]
  pres10 := by
    simp [innerC, incStep, decStep, cbdStep, addModB, subModB, condSub, add, sub, push, sin,
      Prog.Preserves, Prim.writes]
  pres16 := by
    simp [innerC, incStep, decStep, cbdStep, addModB, subModB, condSub, add, sub, push, sin,
      Prog.Preserves, Prim.writes]

/-! ### The extra program -/

def extraC : Prog 20 := .seq (.prim (.copy 18 5)) (rep 18 6 13 10 true)

theorem run_extraC (n N K X : ℕ) : run extraC (Sp n N K X) = SpH n N K X (2 * X) [] := by
  rw [extraC, run_seq, run_copy, run_rep (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) true _ (by rfl)]
  funext i
  fin_cases i <;> simp [SpH, Sp, rp, two_mul, Nat.mul_add]

theorem wf_extraC : extraC.WF := by
  simp [extraC, rep, fill, Prog.WF, Prog.Preserves, Prim.writes]

theorem coinFree_extraC : extraC.CoinFree := rfl

theorem time_extraC (n N K X : ℕ) :
    exactTime extraC (Sp n N K X) ≤ 100 * (Lp n N K X + 1) * (Lp n N K X + 1) := by
  have hL := mp (n := n) (N := N) (K := K) (X := X)
  set L := Lp n N K X
  set s' := run (.prim (.copy 18 5)) (Sp n N K X)
  have hs' : maxLen s' ≤ 2 * L := by
    simp only [s', run_copy]
    exact maxLen_update_le _ _ _ (by omega) (by simp [Sp, rp, L, Lp]; omega)
  obtain ⟨h1, h2⟩ := cnt_rep_le (A := 18) (B := 6) (C := 13) (D := 10) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) true s' (by simp [s', Sp]) hs'
    (by simp [s', Sp, rp, L, Lp]; omega)
  have h3 := exactTime_le_cnt _ _ h1
  have e : exactTime extraC (Sp n N K X) = 2 * (maxLen (Sp n N K X) + 0) + 3 +
      exactTime (rep 18 6 13 10 true) s' := rfl
  have hq : 20 * (2 * L + 1) * (2 * L + 1) ≤ 80 * ((L + 1) * (L + 1)) := by nlinarith
  have e' : 100 * (L + 1) * (L + 1) = 100 * ((L + 1) * (L + 1)) := by ring
  have hLL : L + 1 ≤ (L + 1) * (L + 1) := Nat.le_mul_self _
  omega

end SigabaNeo.ComponentMachines.Sampler

import SigabaNeoStd.Circuit.RingOps.Impl.RingAutProg

/-!
# `Aut` on column primitives: the parameter blocks

The runs of the blocks of `RingAutProg` that only read the parameters: the modulus `2N` and the
constant `1` (`run_setQ`), the exponent bits (`run_setE`), square-and-multiply (`run_expo`), the
generator `g mod 2N` (`run_setG`) and the unary words.
-/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo.Circuit.Ops

namespace AutTM

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.RingArithmetic SigabaNeo.ComponentMachines.Automorphism
open SigabaNeo.Lattices (gGen)

/-- The binary word of `v` in `w` bits. -/
abbrev bw (w v : ℕ) : List Bool := Component.bitsBE w v

/-- The parameter word of `v`. -/
abbrev pw (v : ℕ) : List Bool := Component.bitsBE (Nat.size v) v

abbrev rep (n : ℕ) (b : Bool := true) : List Bool := List.replicate n b

theorem bitsVal_pw (v : ℕ) : bitsVal (pw v) = v := bitsVal_bitsBE_size v

theorem length_bw (w v : ℕ) : (bw w v).length = w := Component.length_bitsBE w v

theorem bitsVal_bw {w v : ℕ} (h : v < 2 ^ w) : bitsVal (bw w v) = v := by
  rw [bitsVal_bitsBE, Nat.mod_eq_of_lt h]

theorem lt_two_pow_size (N : ℕ) : N < 2 ^ Nat.size N := Nat.lt_size_self N

/-! ### The modulus and the constant -/

theorem run_setQ (t : Tape.Store 59) {N : ℕ} (h1 : t 1 = pw N) :
    run setQ t = Function.update (Function.update t 12 (bw (Nat.size N + 3) (2 * N))) 13
      (bw (Nat.size N + 3) 1) := by
  have e1 : (false :: false :: (pw N ++ [false])) = bw (Nat.size N + 3) (2 * N) :=
    eq_bitsBE (by simp [Component.length_bitsBE]) (by
      rw [bitsVal_cons_false, bitsVal_cons_false, bitsVal_append_one, bitsVal_pw]; simp)
  have e2 : List.replicate (Nat.size N + 2) false ++ [true] = bw (Nat.size N + 3) 1 :=
    eq_bitsBE (by simp) (by rw [bitsVal_rep_append]; rfl)
  simp only [setQ, seqs, run_seq, run_copy, run_setZero, run_tail, run_prim, Prim.apply,
    Function.update_self, Function.update_idem, h1, Function.update_of_ne (show (13 : Fin 59) ≠ 12 by decide)]
  rw [← e1, ← e2]
  have hl : (false :: false :: (pw N ++ [false])).length = Nat.size N + 3 := by
    simp [Component.length_bitsBE]
  rw [hl, List.tail_replicate]
  rfl

/-! ### Square-and-multiply -/

/-- The register after `j` rounds. -/
def expG (t : Tape.Store 59) (w Q G : ℕ) (E : List Bool) (j : ℕ) : Tape.Store 59 :=
  Function.update (Function.update t 16 (bw (w + 1) (G ^ bitsVal (E.take j) % Q))) 22 (E.drop j)

theorem run_mulModN' {r a b q c n : Fin 59} (hra : r ≠ a) (hrb : r ≠ b) (hrq : r ≠ q)
    (hrc : r ≠ c) (hrn : r ≠ n) (hab : a ≠ b) (hac : a ≠ c) (han : a ≠ n) (hbq : b ≠ q)
    (hbc : b ≠ c) (hbn : b ≠ n) (hqc : q ≠ c) (hqn : q ≠ n) (hcn : c ≠ n)
    (s : Tape.Store 59) {w A B Q : ℕ} (hA : s a = bw (w + 1) A) (hB : bitsVal (s b) = B)
    (hQs : s q = bw (w + 1) Q) (hQ : Q < 2 ^ w) (hAQ : A < Q) (hc : s c = []) (hn : s n = []) :
    run (mulModN r a b q c n) s = Function.update (Function.update s r (bw (w + 1) (A * B % Q))) b [] := by
  have hQw : Q < 2 ^ (w + 1) := lt_of_lt_of_le hQ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hAw : A < 2 ^ (w + 1) := lt_trans hAQ hQw
  rw [run_mulModN]
  obtain ⟨R, hRl, hRv, hR⟩ := run_mulModB hra hrb hrq hrc hrn hab hac han hbq hbc hbn hqc hqn hcn s
    (m := w) (by rw [hA, length_bw]) (by rw [hQs, length_bw]) (by rw [hQs, bitsVal_bw hQw]; exact hQ)
    (by rw [hA, hQs, bitsVal_bw hAw, bitsVal_bw hQw]; exact hAQ) hc hn
  rw [hR, hA, hQs, hB, bitsVal_bw hAw, bitsVal_bw hQw] at *
  rw [eq_bitsBE hRl hRv]

theorem expo_step (t : Tape.Store 59) {w Q G : ℕ} {E : List Bool} (hQ : Q < 2 ^ w) (hQ2 : 2 ≤ Q)
    (hG : G < Q) (h12 : t 12 = bw (w + 1) Q)
    (h14 : t 14 = bw (w + 1) G) (h17 : t 17 = []) (h18 : t 18 = []) (h19 : t 19 = [])
    (h20 : t 20 = []) (h21 : t 21 = []) (j : ℕ) (hj : j < E.length)
    (u : List Bool) :
    run expBody (Function.update (expG t w Q G E j) 23 u) =
      Function.update (expG t w Q G E (j + 1)) 23 u := by
  set r := G ^ bitsVal (E.take j) % Q with hr
  have hrQ : r < Q := Nat.mod_lt _ (by omega)
  set s1 := Function.update (expG t w Q G E j) 23 u with hs1
  have s16 : s1 16 = bw (w + 1) r := by simp [s1, expG, hr]
  -- `Rc := Rw`
  set s2 := Function.update s1 17 (bw (w + 1) r) with hs2
  have hQw : Q < 2 ^ (w + 1) := lt_of_lt_of_le hQ (Nat.pow_le_pow_right (by norm_num) (by omega))
  have r1 : run (mulModN 18 16 17 12 20 21) s2 =
      Function.update (Function.update s2 18 (bw (w + 1) (r * r % Q))) 17 [] :=
    run_mulModN' (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) s2 (by simp [s2, s1, expG, hr]) (by simp [s2, bitsVal_bw (lt_trans hrQ hQw)])
      (by simp [s2, s1, expG, h12]) hQ hrQ (by simp [s2, s1, expG, h20])
      (by simp [s2, s1, expG, h21])
  set r1v := r * r % Q
  have hr1 : r1v < Q := Nat.mod_lt _ (by omega)
  set s3 := Function.update (Function.update (Function.update (Function.update s2 18
    (bw (w + 1) r1v)) 17 []) 16 (bw (w + 1) r1v)) 19 (bw (w + 1) G) with hs3
  have r2 : run (mulModN 18 16 19 12 20 21) s3 =
      Function.update (Function.update s3 18 (bw (w + 1) (r1v * G % Q))) 19 [] :=
    run_mulModN' (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) s3 (by simp [s3]) (by simp [s3, bitsVal_bw (lt_trans hG hQw)])
      (by simp [s3, s2, s1, expG, h12]) hQ hr1 (by simp [s3, s2, s1, expG, h20])
      (by simp [s3, s2, s1, expG, h21])
  have hb : (Function.update (Function.update s3 18 (bw (w + 1) (r1v * G % Q))) 19 []) 22 =
      E.drop j := by simp [s3, s2, s1, expG]
  have hstep : expR G Q r (hd (E.drop j)) = G ^ bitsVal (E.take (j + 1)) % Q := by
    rw [hr, expR_pow, bitsVal_take_succ hj]
  simp only [expBody, seqs, run_seq, run_copy]
  rw [s16, ← hs2, r1]
  have e3 : Function.update (Function.update (Function.update (Function.update s2 18
      (bw (w + 1) r1v)) 17 []) 16
      ((Function.update (Function.update s2 18 (bw (w + 1) r1v)) 17 []) 18)) 19
      ((Function.update (Function.update (Function.update s2 18 (bw (w + 1) r1v)) 17 []) 16
      ((Function.update (Function.update s2 18 (bw (w + 1) r1v)) 17 []) 18)) 14) = s3 := by
    simp [s3, s2, s1, expG, h14]
  rw [e3, r2, run_ifBit, hb]
  rw [hs3, hs2, hs1]
  clear r1 r2 e3 hb hs3 hs2 hs1
  cases hbit : hd (E.drop j)
  · rw [hbit] at hstep
    have hv : r1v = G ^ bitsVal (E.take (j + 1)) % Q := hstep
    simp only [Bool.false_eq_true, ite_false]
    funext i
    simp only [run_copy, run_tail, run_clear, expG, Function.update_apply]
    split_ifs <;> simp_all [List.tail_drop]
  · rw [hbit] at hstep
    have hv : r1v * G % Q = G ^ bitsVal (E.take (j + 1)) % Q := hstep
    simp only [ite_true]
    funext i
    simp only [run_copy, run_tail, run_clear, expG, Function.update_apply]
    split_ifs <;> simp_all [List.tail_drop]


theorem run_expo (t : Tape.Store 59) {w Q G : ℕ} {E : List Bool} (hQ : Q < 2 ^ w) (hQ2 : 2 ≤ Q)
    (hG : G < Q) (h12 : t 12 = bw (w + 1) Q) (h13 : t 13 = bw (w + 1) 1)
    (h14 : t 14 = bw (w + 1) G) (h15 : t 15 = E) (h17 : t 17 = []) (h18 : t 18 = [])
    (h19 : t 19 = []) (h20 : t 20 = []) (h21 : t 21 = []) (h22 : t 22 = []) (h23 : t 23 = []) :
    run expo t = Function.update t 16 (bw (w + 1) (G ^ bitsVal E % Q)) := by
  have h1Q : 1 % Q = 1 := Nat.mod_eq_of_lt (by omega)
  have hfin : expG t w Q G E E.length = Function.update t 16 (bw (w + 1) (G ^ bitsVal E % Q)) := by
    simp only [expG, List.take_length, List.drop_length]
    rw [← h22, Function.update_eq_self_iff.mpr]
    simp [h22]
  have h0 : run (seq (prim (.copy 16 13)) (prim (.copy 22 15))) t = expG t w Q G E 0 := by
    simp only [run_seq, run_copy, expG, List.take_zero, List.drop_zero, bitsVal_nil, pow_zero,
      h1Q, Function.update_of_ne (show (15 : Fin 59) ≠ 16 by decide), h13, h15]
  have e : run expo t = run (cloop 23 15 expBody)
      (run (seq (prim (.copy 16 13)) (prim (.copy 22 15))) t) := rfl
  have h15' : (expG t w Q G E 0) 15 = E := by simp [expG, h15]
  rw [e, h0, ← hfin]
  refine (run_cloop 23 15 _ (expG t w Q G E) _ rfl (by simp [expG, h15, h23]) fun j hj u => ?_).trans
    (by rw [h15'])
  rw [h15'] at hj
  exact expo_step t hQ hQ2 hG h12 h14 h17 h18 h19 h20 h21 j hj u

/-! ### Loops of one primitive -/

theorem run_cloop_cons {k : ℕ} {C S x : Fin k} (hCx : C ≠ x) (b : Bool) (s : Tape.Store k)
    (hC : s C = []) :
    run (cloop C S (.prim (.cons x b))) s =
      Function.update s x (List.replicate (s S).length b ++ s x) := by
  refine run_cloop C S _ (fun j => Function.update s x (List.replicate j b ++ s x)) s
    (by simp) (by simp [hCx, hC]) fun j _ u => ?_
  funext i
  simp only [run_prim, Prim.apply, Function.update_apply]
  split_ifs <;> simp_all [List.replicate_succ]

theorem run_cloop_tail {k : ℕ} {C S x : Fin k} (hCx : C ≠ x) (s : Tape.Store k) (hC : s C = []) :
    run (cloop C S (.prim (.tail x))) s = Function.update s x ((s x).drop (s S).length) := by
  refine run_cloop C S _ (fun j => Function.update s x ((s x).drop j)) s
    (by simp) (by simp [hCx, hC]) fun j _ u => ?_
  funext i
  simp only [run_tail, Function.update_apply]
  split_ifs <;> simp_all [List.tail_drop]

/-! ### The exponent bits -/

theorem pw_eq_nil {v : ℕ} : pw v = [] ↔ v = 0 := by
  rw [← List.length_eq_zero_iff, Component.length_bitsBE, Nat.size_eq_zero]

theorem tail_pw_eq_nil {v : ℕ} (hv : v ≠ 0) : (pw v).tail = [] ↔ v = 1 := by
  rw [← List.length_eq_zero_iff, List.length_tail, Component.length_bitsBE]
  constructor
  · intro h
    have h1 : Nat.size v ≤ 1 := by omega
    have := Nat.lt_size_self v
    have : 2 ^ Nat.size v ≤ 2 := Nat.pow_le_pow_right (by norm_num) h1
    omega
  · rintro rfl; rfl

theorem pad_eq_bw {W j : ℕ} :
    false :: (List.replicate (Nat.size j) false ++ pw W) = bw (Nat.size W + Nat.size j + 1) W :=
  eq_bitsBE (by simp [Component.length_bitsBE]; omega) (by
    rw [bitsVal_cons_false]
    induction Nat.size j with
    | zero => simp [bitsVal_pw]
    | succ m ih => rw [List.replicate_succ, List.cons_append, bitsVal_cons_false, ih])

theorem pad_eq_bw' {W j : ℕ} :
    false :: (List.replicate (Nat.size W) false ++ pw j) = bw (Nat.size W + Nat.size j + 1) j := by
  rw [show Nat.size W + Nat.size j = Nat.size j + Nat.size W by omega]; exact pad_eq_bw

/-- The subtraction with a guard bit: `W − j`, or `0` on a borrow. -/
theorem run_subE (t : Tape.Store 59) {L A B : ℕ} (hA : A < 2 ^ L) (hB : B < 2 ^ L)
    (h24 : t 24 = bw (L + 1) A) (h25 : t 25 = bw (L + 1) B) :
    run subE t = Function.update (Function.update t 24 (bw (L + 1) (A - B))) 15
      (bw (L + 1) (A - B)) := by
  have hA' : A < 2 ^ (L + 1) := lt_of_lt_of_le hA (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hB' : B < 2 ^ (L + 1) := lt_of_lt_of_le hB (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hlen : (bw (L + 1) A).length = (bw (L + 1) B).length := by simp [length_bw]
  set d := (carryOp subBit (bw (L + 1) A) (bw (L + 1) B)).2 with hdd
  have hdl : d.length = L + 1 := by simp [hdd, length_bw]
  simp only [subE, seqs, sub, run_seq, run_prim, Prim.apply, h24, h25, ← hdd, Function.update_self,
    run_ifBit]
  by_cases hle : B ≤ A
  · have hv : bitsVal d = A - B := by
      rw [hdd, bitsVal_carryOp_sub_of_le hlen (by rw [bitsVal_bw hA', bitsVal_bw hB']; exact hle),
        bitsVal_bw hA', bitsVal_bw hB']
    have hh : hd d = false := by
      rw [Bool.eq_false_iff, ne_eq, hd_eq_true_iff hdl, hv]; omega
    have hdw : d = bw (L + 1) (A - B) := eq_bitsBE hdl hv
    simp only [hh, Bool.false_eq_true, ite_false, run_prim, Prim.apply, Function.update_self,
      carryOp_keepOp, run_copy, Function.update_idem]
    rw [hdw]
  · have hv := bitsVal_carryOp_sub_of_lt hlen (by rw [bitsVal_bw hA', bitsVal_bw hB']; omega)
    rw [bitsVal_bw hA', bitsVal_bw hB', length_bw, ← hdd] at hv
    have hh : hd d = true := by
      rw [hd_eq_true_iff hdl]; rw [pow_succ] at hv; omega
    have hz : List.replicate d.length false = bw (L + 1) (A - B) := by
      rw [Nat.sub_eq_zero_of_le (by omega), hdl]
      exact eq_bitsBE (by simp) (bitsVal_replicate_false _)
    simp only [hh, ite_true, run_setZero, Function.update_self, run_copy, Function.update_idem, hz]

theorem run_setE (t : Tape.Store 59) {W j neg : ℕ} (h3 : t 3 = pw W) (h4 : t 4 = pw j)
    (h5 : t 5 = pw neg) (h24 : t 24 = []) (h25 : t 25 = []) (h26 : t 26 = []) (h27 : t 27 = []) :
    run setE t = Function.update t 15 (bw (Nat.size W + Nat.size j + 1) (expOf W j neg)) := by
  have e2 : run (seqs (.prim (.copy 24 3)) [.prim (.copy 25 4), cloop 27 4 (.prim (.cons 24 false)),
      cloop 27 3 (.prim (.cons 25 false)), .prim (.cons 24 false), .prim (.cons 25 false)]) t =
      Function.update (Function.update t 24 (bw (Nat.size W + Nat.size j + 1) W)) 25
        (bw (Nat.size W + Nat.size j + 1) j) := by
    simp only [seqs, run_seq, run_copy]
    rw [run_cloop_cons (S := (4 : Fin 59)) (by decide) false _ (by simp [h27])]
    rw [run_cloop_cons (S := (3 : Fin 59)) (by decide) false _ (by simp [h27])]
    simp only [run_prim, Prim.apply]
    rw [← pad_eq_bw, ← pad_eq_bw']
    simp [h3, h4]
    funext i; simp only [Function.update_apply]; split_ifs <;> simp_all
  have e : run setE t = run (seqs (.ifBlank 5 (.prim (.copy 15 25))
      (seqs (.prim (.copy 26 5)) [.prim (.tail 26), .ifBlank 26 subE (.prim (.copy 15 25))]))
      [.prim (.clear 24), .prim (.clear 25), .prim (.clear 26)])
      (Function.update (Function.update t 24 (bw (Nat.size W + Nat.size j + 1) W)) 25
        (bw (Nat.size W + Nat.size j + 1) j)) := by
    rw [← e2]; rfl
  have hW : W < 2 ^ (Nat.size W + Nat.size j) := lt_of_lt_of_le (Nat.lt_size_self W)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  have hj : j < 2 ^ (Nat.size W + Nat.size j) := lt_of_lt_of_le (Nat.lt_size_self j)
    (Nat.pow_le_pow_right (by norm_num) (by omega))
  rw [e]
  generalize Nat.size W + Nat.size j = L at hW hj ⊢
  simp only [seqs, run_seq, run_ifBlank, run_copy, run_tail, Function.update_self,
    Function.update_apply, show (5 : Fin 59) ≠ 25 by decide, show (5 : Fin 59) ≠ 24 by decide,
    ite_false, h5]
  by_cases hn0 : neg = 0
  · subst hn0
    simp only [show pw 0 = [] from rfl, ite_true, run_clear]
    have : expOf W j 0 = j := by simp [expOf]
    rw [this]
    funext i; simp only [Function.update_apply]; split_ifs <;> simp_all
  · rw [if_neg (fun h => hn0 (pw_eq_nil.mp h))]
    by_cases hn1 : neg = 1
    · subst hn1
      rw [if_pos ((tail_pw_eq_nil hn0).mpr rfl)]
      rw [run_subE _ hW hj (by simp) (by simp)]
      have : expOf W j 1 = W - j := by simp [expOf]
      rw [this]
      simp only [run_clear]
      funext i; simp only [Function.update_apply]; split_ifs <;> simp_all
    · rw [if_neg (fun h => hn1 ((tail_pw_eq_nil hn0).mp h))]
      have : expOf W j neg = j := by simp [expOf, hn1]
      rw [this]
      simp only [run_clear]
      funext i; simp only [Function.update_apply]; split_ifs <;> simp_all

/-! ### The generator -/

theorem bw_add {w a b : ℕ} (h : a + b < 2 ^ w) :
    (carryOp addBit (bw w a) (bw w b)).2 = bw w (a + b) := by
  have ha : a < 2 ^ w := by omega
  have hb : b < 2 ^ w := by omega
  refine eq_bitsBE (by simp [length_bw]) ?_
  rw [bitsVal_carryOp_add (by simp [length_bw]) (by rw [bitsVal_bw ha, bitsVal_bw hb, length_bw]; exact h),
    bitsVal_bw ha, bitsVal_bw hb]

theorem succ_divmod {W t : ℕ} (hW : 0 < W) :
    (t % W + 1 = W → (t + 1) % W = 0 ∧ (t + 1) / W = t / W + 1) ∧
      (t % W + 1 < W → (t + 1) % W = t % W + 1 ∧ (t + 1) / W = t / W) := by
  have e := Nat.mod_add_div t W
  constructor
  · intro h
    have : (t + 1) / W = t / W + 1 ∧ (t + 1) % W = 0 :=
      (Nat.div_mod_unique hW).mpr ⟨by rw [Nat.mul_succ]; omega, hW⟩
    exact ⟨this.2, this.1⟩
  · intro h
    have : (t + 1) / W = t / W ∧ (t + 1) % W = t % W + 1 :=
      (Nat.div_mod_unique hW).mpr ⟨by omega, h⟩
    exact ⟨this.2, this.1⟩

/-- The store after `t` counting rounds. -/
def divS (u : Tape.Store 59) (w W : ℕ) (t : ℕ) : Tape.Store 59 :=
  Function.update (Function.update u 34 (rep (W - t % W))) 14 (bw (w + 1) (1 + t / W))

theorem run_divLoop (u : Tape.Store 59) {w W N : ℕ} (hW : 1 ≤ W) (hg : 2 * N + 1 < 2 ^ (w + 1))
    (h32 : u 32 = rep (2 * N)) (h33 : u 33 = rep W) (h34 : u 34 = rep W)
    (h13 : u 13 = bw (w + 1) 1) (h14 : u 14 = bw (w + 1) 1) (h26 : u 26 = []) (h35 : u 35 = []) :
    run (cloop 35 32 divBody) u = divS u w W (2 * N) := by
  have h0 : divS u w W 0 = u := by
    funext i; simp only [divS, Function.update_apply]; split_ifs <;> simp_all
  have h32' : (divS u w W 0) 32 = rep (2 * N) := by rw [h0, h32]
  conv_lhs => rw [← h0]
  refine (run_cloop 35 32 _ (divS u w W) _ rfl (by simp [divS, h35]) fun t ht v => ?_).trans
    (by rw [h32', List.length_replicate])
  rw [h32', List.length_replicate] at ht
  obtain ⟨c1, c2⟩ := succ_divmod (t := t) (show 0 < W by omega)
  have hlt := Nat.mod_lt t (show 0 < W by omega)
  have hq : t / W ≤ t := Nat.div_le_self t W
  simp only [divBody, run_seq, run_tail, run_ifBlank, Function.update_self]
  have e34 : (Function.update (divS u w W t) 35 v) 34 = rep (W - t % W) := by simp [divS]
  rw [e34, List.tail_replicate]
  by_cases hb : t % W + 1 = W
  · obtain ⟨m1, m2⟩ := c1 hb
    rw [if_pos (by rw [List.replicate_eq_nil_iff]; omega)]
    simp only [run_seq, run_copy, add, run_prim, Prim.apply]
    have e14 : (Function.update (Function.update (Function.update (divS u w W t) 35 v) 34
        (rep (W - t % W - 1))) 34 (Function.update (Function.update (divS u w W t) 35 v) 34
        (rep (W - t % W - 1)) 33)) 14 = bw (w + 1) (1 + t / W) := by simp [divS]
    have e13 : (Function.update (Function.update (Function.update (divS u w W t) 35 v) 34
        (rep (W - t % W - 1))) 34 (Function.update (Function.update (divS u w W t) 35 v) 34
        (rep (W - t % W - 1)) 33)) 13 = bw (w + 1) 1 := by simp [divS, h13]
    have hb2 : 1 + t / W + 1 < 2 ^ (w + 1) := by
      have h' : t / W ≤ t := hq
      generalize t / W = q at h' ⊢
      omega
    rw [e14, e13, bw_add hb2]
    simp only [divS, m1, m2, Nat.sub_zero, show 1 + t / W + 1 = 1 + (t / W + 1) by ring]
    funext i; simp only [Function.update_apply]
    split_ifs <;> simp_all
  · obtain ⟨m1, m2⟩ := c2 (by omega)
    rw [if_neg (by rw [List.replicate_eq_nil_iff]; omega)]
    simp only [skip, run_seq, run_clear]
    simp only [divS, m1, m2, Nat.sub_sub]
    funext i; simp only [Function.update_apply]
    split_ifs <;> simp_all

theorem two_mul_lt_size (N : ℕ) : 2 * N < 2 ^ (Nat.size N + 1) := by
  have := Nat.lt_size_self N; rw [pow_succ]; omega

theorem gGen_le {N W : ℕ} : gGen N W ≤ 2 * N + 1 := by
  unfold gGen; have := Nat.div_le_self (2 * N) W; omega

theorem run_divG (u : Tape.Store 59) {w W N : ℕ} (hW : 1 ≤ W) (hg : 2 * N + 1 < 2 ^ (w + 1))
    (h3 : u 3 = pw W) (h7 : u 7 = []) (h8 : u 8 = []) (h9 : u 9 = []) (h32 : u 32 = rep (2 * N))
    (h13 : u 13 = bw (w + 1) 1) (h14 : u 14 = bw (w + 1) 1) (h26 : u 26 = []) (h33 : u 33 = [])
    (h34 : u 34 = []) (h35 : u 35 = []) :
    run divG u = Function.update u 14 (bw (w + 1) (1 + 2 * N / W)) := by
  have r1 : run (unaryB 3 7 8 33 9) u = Function.update u 33 (rep W) := by
    rw [run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide) (by decide) u h7 h8 h33 h9, h3, bitsVal_pw]
  simp only [divG, seqs, run_seq, r1, run_copy, Function.update_self]
  rw [run_divLoop _ hW hg (by simp [h32]) (by simp) (by simp) (by simp [h13]) (by simp [h14])
    (by simp [h26]) (by simp [h35])]
  simp only [divS, run_clear]
  funext i; simp only [Function.update_apply]; split_ifs <;> simp_all

/-- The generator before the reduction. -/
theorem run_setG1 (t : Tape.Store 59) {N W : ℕ} (hN : 1 ≤ N) (h1 : t 1 = pw N) (h3 : t 3 = pw W)
    (h13 : t 13 = bw (Nat.size N + 3) 1) (h32 : t 32 = rep (2 * N)) (h7 : t 7 = []) (h8 : t 8 = [])
    (h9 : t 9 = []) (h26 : t 26 = []) (h28 : t 28 = []) (h29 : t 29 = []) (h33 : t 33 = [])
    (h34 : t 34 = []) (h35 : t 35 = []) :
    run (seq (.prim (.copy 14 13)) (.ifBlank 3 skip (seqs (.prim (.copy 28 3))
      [cloop 29 1 (.prim (.tail 28)), .prim (.tail 28), .ifBlank 28 divG skip, .prim (.clear 28)]))) t =
      Function.update t 14 (bw (Nat.size N + 3) (gGen N W)) := by
  simp only [run_seq, run_copy, run_ifBlank]
  rw [show (Function.update t 14 (t 13)) 3 = pw W by simp [h3]]
  by_cases hW0 : W = 0
  · subst hW0
    simp only [show pw 0 = [] from rfl, ite_true, skip, run_clear]
    have : gGen N 0 = 1 := by simp [gGen]
    rw [this, h13]
    funext i; simp only [Function.update_apply]; split_ifs <;> simp_all
  · rw [if_neg (fun h => hW0 (pw_eq_nil.mp h))]
    simp only [seqs, run_seq, run_copy]
    rw [run_cloop_tail (by decide) _ (by simp [h29])]
    simp only [run_tail, run_ifBlank, Function.update_self, Function.update_apply, Fin.reduceEq,
      ite_false, ite_true, h1, h3, Component.length_bitsBE, List.tail_drop]
    by_cases hs : Nat.size W ≤ Nat.size N + 1
    · rw [if_pos (List.drop_eq_nil_of_le (by rw [Component.length_bitsBE]; exact hs))]
      rw [run_divG _ (w := Nat.size N + 2) (W := W) (N := N) (by omega)
        (by have := two_mul_lt_size N; have : 2 ^ (Nat.size N + 1) ≤ 2 ^ (Nat.size N + 2 + 1) :=
          Nat.pow_le_pow_right (by norm_num) (by omega); omega)
        (by simp [h3]) (by simp [h7]) (by simp [h8]) (by simp [h9]) (by simp [h32]) (by simp [h13])
        (by simp [h13]) (by simp [h26]) (by simp [h33]) (by simp [h34]) (by simp [h35])]
      simp only [run_clear, gGen]
      funext i; simp only [Function.update_apply]; split_ifs <;> simp_all
    · rw [if_neg (by rw [List.drop_eq_nil_iff, Component.length_bitsBE]; exact hs)]
      have hbig : 2 * N < W := lt_of_lt_of_le (two_mul_lt_size N)
        (Nat.lt_size.mp (by omega))
      have : gGen N W = 1 := by simp [gGen, Nat.div_eq_of_lt hbig]
      rw [this, ← h13]
      simp only [skip, run_clear]
      funext i; simp only [Function.update_apply]; split_ifs <;> simp_all

end AutTM

end SigabaNeo.Circuit.RingOps

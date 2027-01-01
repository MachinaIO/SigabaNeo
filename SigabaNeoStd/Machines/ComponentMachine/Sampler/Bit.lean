import SigabaNeoStd.Machines.ComponentMachine.Sampler.CBD

/-!
# Constant ring elements `0` or `1`

`SampleBit⟨n, N, K⟩` writes `n` ring elements of `N` coefficients of `K` bits; element `r` is
the constant `1` (if coin `r` is set and `q = 2^K − 1 > 1`) or `0`. Its word is `0^{K−1} c_r`
followed by `0^{(N−1) K}` (or `0^{N K}` when `K = 1`). The output register, filled with
`0^{n N K}` first, takes the bits by shifts (`push`): `O := (O ++ u).drop |u|` for each word `u`.
-/

namespace SigabaNeo.ComponentMachines.Sampler

open Cslib SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

/-! ### Shifts -/

/-- Shift the word `u` into `x` (`x` keeps its length). -/
def sh (u x : List Bool) : List Bool := (x ++ u).drop u.length

theorem sh_sh (u v x : List Bool) : sh v (sh u x) = sh (u ++ v) x := by
  simp only [sh]
  rw [← List.drop_append_of_le_length (by simp), List.drop_drop, List.append_assoc,
    List.length_append, Nat.add_comm]

theorem sh_nil (x : List Bool) : sh [] x = x := by simp [sh]

theorem length_sh (u x : List Bool) (h : u.length ≤ x.length + u.length) :
    (sh u x).length = x.length := by
  simp [sh]

theorem sh_full (u x : List Bool) (h : x.length = u.length) : sh u x = u := by
  simp [sh, ← h]

theorem run_push_sh (O f : Fin 20) (s : Store 20) :
    run (push O f) s = Function.update s O (sh [hd (s f)] (s O)) := by
  rw [run_push, sh, ← List.drop_one]; rfl

/-- `|C|` zeros shifted into `O`, the counter `C` consumed. -/
theorem run_zeros (C O Z : Fin 20) (hCO : C ≠ O) (hCZ : C ≠ Z) (hOZ : O ≠ Z) (s : Store 20)
    (hZ : s Z = []) :
    run (.loop C (push O Z)) s =
      Function.update (Function.update s O (sh (rp false (s C).length) (s O))) C [] := by
  have e : s = Function.update ((fun j => Function.update s O (sh (rp false j) (s O))) 0) C (s C) := by
    simp [sh_nil]
  have h := run_stage C (push O Z) (fun j => Function.update s O (sh (rp false j) (s O))) (s C)
    fun j _ w => by
      have hz' : (Function.update (Function.update s O (sh (rp false j) (s O))) C w) Z = [] := by
        rw [Function.update_of_ne hCZ.symm, Function.update_of_ne hOZ.symm, hZ]
      rw [run_push_sh, hz', hd_nil]
      simp only [Function.update_of_ne hCO.symm, Function.update_self, sh_sh]
      funext x
      by_cases xC : x = C
      · rw [xC]; simp [hCO]
      by_cases xO : x = O
      · rw [xO]; simp [hCO.symm, rp, List.replicate_succ']
      simp [xC, xO]
  rw [← e] at h
  exact h

theorem cnt_zeros (M : ℕ) (C O Z : Fin 20) (s : Store 20) :
    cnt M (.loop C (push O Z)) s = 1 + if s C = [] then 1 else (s C).length * (4 * M + 8) := by
  rw [cnt_loop_const M C _ s (R := 2 * M + 4) fun _ _ => by
    simp only [push, sin, cnt, Prim.pad, ite_self]; ring]
  congr 2; ring

/-! ### One element -/

/-- The first coefficient of an element: `0^{K−1} b`, or `0` when `K = 1`. -/
def firstW (K : ℕ) (b : Bool) : List Bool := if K = 1 then [false] else rp false (K - 1) ++ [b]

/-- The word of one element. -/
def elemW (N K : ℕ) (b : Bool) : List Bool := firstW K b ++ rp false ((N - 1) * K)

/-- The words of the first `j` elements. -/
def wordsW (N K : ℕ) (l : List Bool) (j : ℕ) : List Bool :=
  (List.range j).flatMap fun r => elemW N K (l.getD r false)

theorem wordsW_succ (N K : ℕ) (l : List Bool) (j : ℕ) :
    wordsW N K l (j + 1) = wordsW N K l j ++ elemW N K (l.getD j false) := by
  simp [wordsW, List.range_succ]

/-- Zeros, `K` at a time. -/
def zerosK : Prog 20 := .seq (.prim (.copy 13 7)) (.loop 13 (push 3 19))

def elemP : Prog 20 :=
  .seq (.prim (.copy 13 7)) <| .seq (.prim (.tail 13)) <|
  .seq (.ifBlank 13 (push 3 19) (.seq (.loop 13 (push 3 19)) (push 3 11))) <|
  .seq (.prim (.copy 14 17)) <| .seq (.loop 14 zerosK) (.prim (.tail 11))

/-- The stores of the element loop. -/
def bitG (s0 : Store 20) (l : List Bool) (N K j : ℕ) : Store 20 :=
  Function.update (Function.update s0 3 (sh (wordsW N K l j) (s0 3))) 11 (l.drop j)

theorem run_zerosK {K : ℕ} (s : Store 20) (h7 : s 7 = rp true K) (h13 : s 13 = [])
    (h19 : s 19 = []) :
    run zerosK s = Function.update s 3 (sh (rp false K) (s 3)) := by
  rw [zerosK, run_seq, run_copy, run_zeros 13 3 19 (by decide) (by decide) (by decide) _
    (by simp [h19])]
  funext x
  by_cases x13 : x = 13
  · subst x13; simp [h13]
  by_cases x3 : x = 3
  · subst x3; simp [h7]
  simp [x13, x3]

theorem run_loopZ {K : ℕ} (s : Store 20) (h7 : s 7 = rp true K) (h13 : s 13 = [])
    (h19 : s 19 = []) (m : ℕ) :
    run (.loop 14 zerosK) (Function.update s 14 (rp true m)) =
      Function.update (Function.update s 3 (sh (rp false (m * K)) (s 3))) 14 [] := by
  have e : Function.update s 14 (rp true m) =
      Function.update ((fun i => Function.update s 3 (sh (rp false (i * K)) (s 3))) 0) 14
        (rp true m) := by simp [sh_nil]
  have h := run_stage 14 zerosK (fun i => Function.update s 3 (sh (rp false (i * K)) (s 3)))
    (rp true m) fun j _ w => by
      rw [run_zerosK (K := K) _ (by simp [h7]) (by simp [h13]) (by simp [h19])]
      funext x
      by_cases x3 : x = 3
      · subst x3; simp [sh_sh, Nat.add_mul]
      by_cases x14 : x = 14
      · subst x14; simp
      simp [x3, x14]
  rw [← e] at h
  rw [h]; simp

theorem elem_step {N K : ℕ} (hK : 1 ≤ K) (s0 : Store 20) (l : List Bool) (h7 : s0 7 = rp true K)
    (h17 : s0 17 = rp true (N - 1)) (h13 : s0 13 = []) (h14 : s0 14 = []) (h19 : s0 19 = [])
    (h11 : s0 11 = l) {j : ℕ} (hj : j < l.length) (w : List Bool) :
    run elemP (Function.update (bitG s0 l N K j) 10 w) =
      Function.update (bitG s0 l N K (j + 1)) 10 w := by
  set t := Function.update (bitG s0 l N K j) 10 w
  have t7 : t 7 = rp true K := by simp [t, bitG, h7]
  have t17 : t 17 = rp true (N - 1) := by simp [t, bitG, h17]
  have t19 : t 19 = [] := by simp [t, bitG, h19]
  have t11 : t 11 = l.drop j := by simp [t, bitG]
  have t3 : t 3 = sh (wordsW N K l j) (s0 3) := by simp [t, bitG]
  have hb : hd (l.drop j) = l.getD j false := hd_drop l j
  -- the first coefficient
  set t1 := Function.update t 13 (rp true (K - 1))
  have e1 : run (.seq (.prim (.copy 13 7)) (.prim (.tail 13))) t = t1 := by
    simp only [run_seq, run_copy, run_tail, t7, Function.update_self, Function.update_idem, t1]
    simp [rp, List.tail_replicate]
  set t2 := Function.update (Function.update t 3 (sh (firstW K (l.getD j false)) (t 3))) 13 []
  have e2 : run (.ifBlank 13 (push 3 19) (.seq (.loop 13 (push 3 19)) (push 3 11))) t1 = t2 := by
    by_cases hK1 : K = 1
    · subst hK1
      rw [run_ifBlank, if_pos (by simp [t1]), run_push_sh]
      funext x
      by_cases x3 : x = 3
      · subst x3; simp [t2, t1, firstW, t19]
      by_cases x13 : x = 13
      · subst x13; simp [t2, t1, x3]
      simp [t2, t1, x3, x13]
    · rw [run_ifBlank, if_neg (by simp [t1, rp]; omega), run_seq,
        run_zeros 13 3 19 (by decide) (by decide) (by decide) _ (by simp [t1, t19]), run_push_sh]
      funext x
      by_cases x3 : x = 3
      · subst x3; simp [t2, t1, firstW, hK1, t11, hb, sh_sh]
      by_cases x13 : x = 13
      · subst x13; simp [t2, t1, x3]
      simp [t2, t1, x3, x13]
  have e3 : run (.seq (.prim (.copy 14 17)) (.seq (.loop 14 zerosK) (.prim (.tail 11)))) t2 =
      Function.update (Function.update (Function.update t 3
        (sh (elemW N K (l.getD j false)) (t 3))) 13 []) 11 (l.drop (j + 1)) := by
    rw [run_seq, run_copy, run_seq, show t2 17 = rp true (N - 1) by simp [t2, t17],
      run_loopZ (K := K) t2 (by simp [t2, t7]) (by simp [t2]) (by simp [t2, t19]), run_tail]
    funext x
    by_cases x3 : x = 3
    · subst x3; simp [t2, elemW, sh_sh]
    by_cases x11 : x = 11
    · subst x11; simp [t2, t11, List.tail_drop]
    by_cases x14 : x = 14
    · subst x14; simp [t2, t, bitG, h14]
    simp [t2, Function.update_apply, x3, x11, x14]
  have e : run elemP t = run (.seq (.prim (.copy 14 17)) (.seq (.loop 14 zerosK)
      (.prim (.tail 11)))) (run (.ifBlank 13 (push 3 19) (.seq (.loop 13 (push 3 19)) (push 3 11)))
      (run (.seq (.prim (.copy 13 7)) (.prim (.tail 13))) t)) := rfl
  rw [e, e1, e2, e3, t3, sh_sh, ← wordsW_succ]
  funext x
  by_cases x3 : x = 3
  · subst x3; simp [bitG]
  by_cases x11 : x = 11
  · subst x11; simp [bitG]
  by_cases x13 : x = 13
  · subst x13; simp [t, bitG, h13]
  by_cases x10 : x = 10
  · subst x10; simp [t, bitG]
  simp [t, bitG, x3, x11, x13, x10]

/-! ### Steps of one element -/

theorem cnt_zerosK (M : ℕ) {K : ℕ} (hK : 1 ≤ K) (s : Store 20) (h7 : s 7 = rp true K) :
    cnt M zerosK s = 2 * M + 4 + K * (4 * M + 8) := by
  show 2 * (M + 0) + 3 + cnt M (.loop 13 (push 3 19)) (run (.prim (.copy 13 7)) s) = _
  rw [cnt_zeros]
  simp [h7, rp, show K ≠ 0 by omega]
  ring

theorem cnt_loopZ (M : ℕ) {K : ℕ} (hK : 1 ≤ K) (s : Store 20) (h7 : s 7 = rp true K)
    (h13 : s 13 = []) (h19 : s 19 = []) (m : ℕ) :
    cnt M (.loop 14 zerosK) (Function.update s 14 (rp true m)) =
      1 + if m = 0 then 1 else m * (2 * M + 4 + (2 * M + 4 + K * (4 * M + 8))) := by
  have e : Function.update s 14 (rp true m) =
      Function.update ((fun i => Function.update s 3 (sh (rp false (i * K)) (s 3))) 0) 14
        (rp true m) := by simp [sh_nil]
  have h := cnt_stage M 14 zerosK (fun i => Function.update s 3 (sh (rp false (i * K)) (s 3)))
    (rp true m) (2 * M + 4 + K * (4 * M + 8)) (fun j _ w => by
      rw [run_zerosK (K := K) _ (by simp [h7]) (by simp [h13]) (by simp [h19])]
      funext x
      by_cases x3 : x = 3
      · subst x3; simp [sh_sh, Nat.add_mul]
      by_cases x14 : x = 14
      · subst x14; simp
      simp [x3, x14]) fun j _ w => cnt_zerosK M hK _ (by simp [h7])
  rw [← e] at h
  rw [h]; simp [rp]

/-- The steps of one element. -/
def RE (M N K : ℕ) : ℕ :=
  2 * M + 3 + (2 * M + 3 + ((1 + if K = 1 then 2 * M + 4 else
    (1 + (K - 1) * (4 * M + 8)) + (2 * M + 4)) + (2 * M + 3 + ((1 + if N - 1 = 0 then 1 else
    (N - 1) * (2 * M + 4 + (2 * M + 4 + K * (4 * M + 8)))) + (2 * M + 3)))))

theorem cnt_seq' (M : ℕ) (p q : Prog 20) (s : Store 20) :
    cnt M (.seq p q) s = cnt M p s + cnt M q (run p s) := rfl

theorem cnt_ifBlank' (M : ℕ) (i : Fin 20) (p q : Prog 20) (s : Store 20) :
    cnt M (.ifBlank i p q) s = 1 + if s i = [] then cnt M p s else cnt M q s := rfl

theorem cnt_push (M : ℕ) (O f : Fin 20) (s : Store 20) : cnt M (push O f) s = 2 * M + 4 := by
  simp only [push, sin, cnt, Prim.pad, ite_self]; ring

theorem cnt_prim' (M : ℕ) (p : Prim 20) (s : Store 20) : cnt M (.prim p) s = 2 * (M + p.pad) + 3 :=
  rfl

def firstP : Prog 20 := .ifBlank 13 (push 3 19) (.seq (.loop 13 (push 3 19)) (push 3 11))

theorem firstP_cf : firstP.CoinFree := rfl

theorem firstP_pres (i : Fin 20) (h3 : i ≠ 3) (h13 : i ≠ 13) : firstP.Preserves i := by
  simp [firstP, Prog.Preserves, push, sin, Prim.writes, Ne.symm h3, Ne.symm h13, h3, h13]

theorem cnt_elem (M : ℕ) {N K : ℕ} (hK : 1 ≤ K) (s0 : Store 20) (l : List Bool)
    (h7 : s0 7 = rp true K) (h17 : s0 17 = rp true (N - 1)) (h13 : s0 13 = []) (h14 : s0 14 = [])
    (h19 : s0 19 = []) (j : ℕ) (w : List Bool) :
    cnt M elemP (Function.update (bitG s0 l N K j) 10 w) = RE M N K := by
  set t := Function.update (bitG s0 l N K j) 10 w
  have t7 : t 7 = rp true K := by simp [t, bitG, h7]
  have t17 : t 17 = rp true (N - 1) := by simp [t, bitG, h17]
  have t19 : t 19 = [] := by simp [t, bitG, h19]
  set t1 := Function.update t 13 (rp true (K - 1))
  have e1 : run (.prim (.tail 13)) (run (.prim (.copy 13 7)) t) = t1 := by
    simp only [run_copy, run_tail, t7, Function.update_self, Function.update_idem, t1]
    simp [rp, List.tail_replicate]
  have hc2 : cnt M firstP t1 =
      1 + if K = 1 then 2 * M + 4 else (1 + (K - 1) * (4 * M + 8)) + (2 * M + 4) := by
    rw [firstP, cnt_ifBlank']
    by_cases hK1 : K = 1
    · subst hK1; rw [if_pos (by simp [t1]), cnt_push, if_pos rfl]
    · rw [if_neg (by simp [t1, rp]; omega), if_neg hK1, cnt_seq', cnt_zeros, cnt_push,
        if_neg (by simp [t1, rp]; omega)]
      simp [t1, rp]
  set t2 := run firstP t1
  have t2_7 : t2 7 = rp true K := by
    show run firstP t1 7 = _
    rw [run_eq_of_preserves _ firstP_cf (firstP_pres 7 (by decide) (by decide)) t1]
    simp [t1, t7]
  have t2_13 : t2 13 = [] := by
    by_cases hK1 : K = 1
    · subst hK1; simp [t2, firstP, run_ifBlank, t1, run_push_sh]
    · simp only [t2, firstP, run_ifBlank, t1, Function.update_self, rp, List.replicate_eq_nil_iff,
        show K - 1 ≠ 0 by omega, if_false, run_seq]
      rw [run_zeros 13 3 19 (by decide) (by decide) (by decide) _ (by simp [t19]), run_push_sh]
      simp
  have t2_17 : t2 17 = rp true (N - 1) := by
    show run firstP t1 17 = _
    rw [run_eq_of_preserves _ firstP_cf (firstP_pres 17 (by decide) (by decide)) t1]
    simp [t1, t17]
  have t2_19 : t2 19 = [] := by
    show run firstP t1 19 = _
    rw [run_eq_of_preserves _ firstP_cf (firstP_pres 19 (by decide) (by decide)) t1]
    simp [t1, t19]
  have ee : elemP = .seq (.prim (.copy 13 7)) (.seq (.prim (.tail 13)) (.seq firstP
      (.seq (.prim (.copy 14 17)) (.seq (.loop 14 zerosK) (.prim (.tail 11)))))) := rfl
  rw [ee, cnt_seq', cnt_seq', cnt_seq', cnt_seq', cnt_seq', e1, hc2]
  rw [show run (.prim (.copy 14 17)) (run firstP t1) = Function.update t2 14 (rp true (N - 1)) by
    rw [run_copy]; exact congrArg _ t2_17]
  rw [cnt_loopZ M hK t2 t2_7 t2_13 t2_19, cnt_prim', cnt_prim', cnt_prim', cnt_prim']
  simp only [Prim.pad, RE]
  ring

theorem RE_le (M N K : ℕ) (hN : 1 ≤ N) (hK : 1 ≤ K) : RE M N K ≤ 40 * (N * K) * (M + 1) := by
  obtain ⟨A, rfl⟩ := Nat.exists_eq_add_of_le hK
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le hN
  simp only [RE, Nat.add_sub_cancel_left, Nat.add_eq_left]
  have h1 := Nat.zero_le (A * M); have h2 := Nat.zero_le (B * M)
  have h3 := Nat.zero_le (A * B * M); have h4 := Nat.zero_le (A * B)
  split_ifs <;> ring_nf <;> nlinarith

theorem le_RE (M N K : ℕ) (hN : 1 ≤ N) (hK : 1 ≤ K) : (N * K) * (2 * M) ≤ RE M N K := by
  obtain ⟨A, rfl⟩ := Nat.exists_eq_add_of_le hK
  obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le hN
  simp only [RE, Nat.add_sub_cancel_left, Nat.add_eq_left]
  have h1 := Nat.zero_le (A * M); have h2 := Nat.zero_le (B * M)
  have h3 := Nat.zero_le (A * B * M); have h4 := Nat.zero_le (A * B)
  split_ifs <;> ring_nf <;> nlinarith

/-! ### The machine -/

def preMainB : Prog 20 :=
  .seq preBase (.seq (unaryB 1 13 14 17 15) (.seq (.prim (.tail 17)) (unaryB 0 13 14 10 15)))

def preB : Prog 20 := .ifBlank 0 sk (.ifBlank 1 sk (.ifBlank 2 sk preMainB))

def postMainB : Prog 20 := .seq (.prim (.copy 3 16)) (.seq (.loop 10 elemP) cleanup)

def postB : Prog 20 := .ifBlank 0 sk (.ifBlank 1 sk (.ifBlank 2 sk postMainB))

/-- The templates: `1^{N−1}` on tape `17`, the coin template `1^n` on tape `10`. -/
def SB (n N K : ℕ) : Store 20 :=
  Function.update (Function.update (Sp n N K 0) 17 (rp true (N - 1))) 10 (rp true n)

theorem run_preMainB (n N K : ℕ) : run preMainB (T0 n N K 0) = SB n N K := by
  rw [preMainB, run_seq, run_preBase, run_seq, run_unaryB (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl rfl
    rfl rfl, run_seq, run_tail, run_unaryB (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl]
  funext i; fin_cases i <;> simp [SB, Sp, bitsVal_Wb, rp, List.tail_replicate]

theorem time_preMainB (n N K : ℕ) :
    exactTime preMainB (T0 n N K 0) ≤ 400 * (Lp n N K 0 + 1) * (Lp n N K 0 + 1) := by
  have hL := mp (n := n) (N := N) (K := K) (X := 0)
  set L := Lp n N K 0
  have hN : N ≤ L := by simp only [L, Lp]; omega
  have hn : n ≤ L := by simp only [L, Lp]; omega
  have a1 := cnt_unary_le (src := 1) (rem := 13) (cnt' := 14) (dst := 17) (tmp := 15) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (Sp n N K 0) rfl rfl rfl rfl hL (by simp [Sp, bitsVal_Wb]; omega)
  set s1 := Function.update (Sp n N K 0) 17 (rp true (bitsVal (Sp n N K 0 1)))
  have er1 : run (unaryB 1 13 14 17 15) (Sp n N K 0) = s1 := run_unaryB (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    _ rfl rfl rfl rfl
  have m1 : maxLen s1 ≤ L := maxLen_update_le _ _ _ hL (by simp [Sp, bitsVal_Wb]; omega)
  have a2 := maxLe_cnt_prim (.tail 17) m1
  set s2 := run (.prim (.tail 17)) s1
  have m2 : maxLen s2 ≤ L := maxLen_update_le _ _ _ m1 (by simp [s1, Sp, bitsVal_Wb]; omega)
  have a3 := cnt_unary_le (src := 0) (rem := 13) (cnt' := 14) (dst := 10) (tmp := 15) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) s2 (by simp [s2, s1, Sp]) (by simp [s2, s1, Sp]) (by simp [s2, s1, Sp])
    (by simp [s2, s1, Sp]) m2 (by simp [s2, s1, Sp, bitsVal_Wb]; omega)
  have a23 := maxLe_cnt_seq a2 a3
  rw [← er1] at a23
  have a := maxLe_cnt_seq a1 a23
  have t := exactTime_le_cnt _ _ a.1
  have tb := time_preBase (n := n) (N := N) (K := K) (X := 0)
  have e : exactTime preMainB (T0 n N K 0) = exactTime preBase (T0 n N K 0) +
      exactTime (.seq (unaryB 1 13 14 17 15) (.seq (.prim (.tail 17)) (unaryB 0 13 14 10 15)))
        (Sp n N K 0) := by
    rw [preMainB, exactTime_seq, run_preBase]
  have e2 : 300 * (Lp n N K 0 + 1) * (Lp n N K 0 + 1) = 300 * ((L + 1) * (L + 1)) := by
    simp only [L]; ring
  have e3 : 400 * (L + 1) * (L + 1) = 400 * ((L + 1) * (L + 1)) := by ring
  have e4 : 40 * (L + 1) * (L + 1) = 40 * ((L + 1) * (L + 1)) := by ring
  have hLL : L + 1 ≤ (L + 1) * (L + 1) := Nat.le_mul_self _
  omega

theorem preB_zero {n N K : ℕ} (h : n = 0 ∨ N = 0 ∨ K = 0) :
    run preB (T0 n N K 0) = T0 n N K 0 ∧ exactTime preB (T0 n N K 0) ≤ 5 := by
  rcases h with rfl | rfl | rfl
  · simp [preB, run_ifBlank, exactTime_ifBlank]
  · by_cases hn : n = 0
    · subst hn; simp [preB, run_ifBlank, exactTime_ifBlank]
    · simp [preB, run_ifBlank, exactTime_ifBlank, Wb_eq_nil, hn]
  · by_cases hn : n = 0
    · subst hn; simp [preB, run_ifBlank, exactTime_ifBlank]
    · by_cases hN : N = 0
      · subst hN; simp [preB, run_ifBlank, exactTime_ifBlank, Wb_eq_nil, hn]
      · simp [preB, run_ifBlank, exactTime_ifBlank, Wb_eq_nil, hn, hN]

theorem postB_zero {n N K : ℕ} (h : n = 0 ∨ N = 0 ∨ K = 0) :
    run postB (T0 n N K 0) = T0 n N K 0 ∧ exactTime postB (T0 n N K 0) ≤ 5 := by
  rcases h with rfl | rfl | rfl
  · simp [postB, run_ifBlank, exactTime_ifBlank]
  · by_cases hn : n = 0
    · subst hn; simp [postB, run_ifBlank, exactTime_ifBlank]
    · simp [postB, run_ifBlank, exactTime_ifBlank, Wb_eq_nil, hn]
  · by_cases hn : n = 0
    · subst hn; simp [postB, run_ifBlank, exactTime_ifBlank]
    · by_cases hN : N = 0
      · subst hN; simp [postB, run_ifBlank, exactTime_ifBlank, Wb_eq_nil, hn]
      · simp [postB, run_ifBlank, exactTime_ifBlank, Wb_eq_nil, hn, hN]

theorem preB_main {n N K : ℕ} (hn : n ≠ 0) (hN : N ≠ 0) (hK : K ≠ 0) :
    run preB (T0 n N K 0) = SB n N K ∧
      exactTime preB (T0 n N K 0) = 3 + exactTime preMainB (T0 n N K 0) := by
  simp only [preB, run_ifBlank, exactTime_ifBlank, T0_0, T0_1, T0_2, Wb_eq_nil, hn, hN, hK,
    if_false, run_preMainB]
  exact ⟨trivial, by omega⟩

theorem postB_main {n N K : ℕ} (hn : n ≠ 0) (hN : N ≠ 0) (hK : K ≠ 0) (l : List Bool) :
    run postB (Function.update (SB n N K) 11 l) = run postMainB (Function.update (SB n N K) 11 l) ∧
      exactTime postB (Function.update (SB n N K) 11 l) =
        3 + exactTime postMainB (Function.update (SB n N K) 11 l) := by
  have e0 : Function.update (SB n N K) 11 l 0 = Wb n := rfl
  have e1 : Function.update (SB n N K) 11 l 1 = Wb N := rfl
  have e2 : Function.update (SB n N K) 11 l 2 = Wb K := rfl
  simp only [postB, run_ifBlank, exactTime_ifBlank, e0, e1, e2, Wb_eq_nil, hn, hN, hK, if_false]
  exact ⟨trivial, by omega⟩

theorem length_wordsW {N K : ℕ} (hN : 1 ≤ N) (hK : 1 ≤ K) (l : List Bool) (j : ℕ) :
    (wordsW N K l j).length = j * (N * K) := by
  induction j with
  | zero => simp [wordsW]
  | succ j ih =>
    rw [wordsW_succ, List.length_append, ih, elemW, firstW]
    split_ifs with h
    · subst h; simp; obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le hN; simp; ring
    · simp
      obtain ⟨A, rfl⟩ := Nat.exists_eq_add_of_le hK
      obtain ⟨B, rfl⟩ := Nat.exists_eq_add_of_le hN
      simp; ring

/-- The first store of the element loop. -/
def s0B (n N K : ℕ) (l : List Bool) : Store 20 :=
  Function.update (Function.update (SB n N K) 11 l) 3 (rp false (n * N * K))

theorem run_loopB {n N K : ℕ} (hN : N ≠ 0) (hK : K ≠ 0) (l : List Bool) (hl : l.length = n) :
    run (.loop 10 elemP) (s0B n N K l) = Function.update (bitG (s0B n N K l) l N K n) 10 [] := by
  have e : s0B n N K l = Function.update (bitG (s0B n N K l) l N K 0) 10 (rp true n) := by
    funext x
    by_cases x10 : x = 10
    · subst x10; simp [s0B, SB, bitG]
    by_cases x3 : x = 3
    · subst x3; simp [bitG, wordsW, sh_nil]
    by_cases x11 : x = 11
    · subst x11; simp [bitG, s0B]
    simp [bitG, x10, x3, x11]
  have h := run_stage 10 elemP (bitG (s0B n N K l) l N K) (rp true n) fun j hj w =>
    elem_step (Nat.one_le_iff_ne_zero.mpr hK) _ l (by simp [s0B, SB, Sp]) (by simp [s0B, SB])
      (by simp [s0B, SB, Sp]) (by simp [s0B, SB, Sp]) (by simp [s0B, SB, Sp]) (by simp [s0B])
      (by simp at hj; omega) w
  rw [← e] at h
  simpa using h

theorem run_postMainB {n N K : ℕ} (hN : N ≠ 0) (hK : K ≠ 0) (l : List Bool) (hl : l.length = n) :
    run postMainB (Function.update (SB n N K) 11 l) = ofList [Wb n, Wb N, Wb K, wordsW N K l n] := by
  have e : run (.prim (.copy 3 16)) (Function.update (SB n N K) 11 l) = s0B n N K l := by
    rw [run_copy]; simp [s0B, SB, Sp]
  rw [postMainB, run_seq, e, run_seq, run_loopB hN hK l hl]
  have hw : (wordsW N K l n).length = (rp false (n * N * K)).length := by
    rw [length_wordsW (Nat.one_le_iff_ne_zero.mpr hN) (Nat.one_le_iff_ne_zero.mpr hK)]; simp; ring
  funext i; fin_cases i <;> simp [cleanup, bitG, s0B, SB, Sp, sh_full _ _ hw.symm]

theorem s0B_eq (n N K : ℕ) (l : List Bool) :
    s0B n N K l = Function.update (bitG (s0B n N K l) l N K 0) 10 (rp true n) := by
  funext x
  by_cases x10 : x = 10
  · subst x10; simp [s0B, SB, bitG]
  by_cases x3 : x = 3
  · subst x3; simp [bitG, wordsW, sh_nil]
  by_cases x11 : x = 11
  · subst x11; simp [bitG, s0B]
  simp [bitG, x10, x3, x11]

theorem cnt_loopB (M : ℕ) {n N K : ℕ} (hn : n ≠ 0) (hN : N ≠ 0) (hK : K ≠ 0) (l : List Bool)
    (hl : l.length = n) :
    cnt M (.loop 10 elemP) (s0B n N K l) = 1 + n * (2 * M + 4 + RE M N K) := by
  have h := cnt_stage M 10 elemP (bitG (s0B n N K l) l N K) (rp true n) (RE M N K)
    (fun j hj w => elem_step (Nat.one_le_iff_ne_zero.mpr hK) _ l (by simp [s0B, SB, Sp])
      (by simp [s0B, SB]) (by simp [s0B, SB, Sp]) (by simp [s0B, SB, Sp]) (by simp [s0B, SB, Sp])
      (by simp [s0B]) (by simp at hj; omega) w)
    (fun j _ w => cnt_elem M (Nat.one_le_iff_ne_zero.mpr hK) _ l (by simp [s0B, SB, Sp])
      (by simp [s0B, SB]) (by simp [s0B, SB, Sp]) (by simp [s0B, SB, Sp]) (by simp [s0B, SB, Sp])
      j w)
  rw [← s0B_eq] at h
  rw [h]; simp [rp, hn]

theorem noGrow_postMainB : postMainB.NoGrow := by
  simp [Prog.NoGrow, Prog.noGrowB, postMainB, elemP, zerosK, cleanup, push, sin, Prim.noGrowB]

theorem time_postMainB {n N K : ℕ} (hn : n ≠ 0) (hN : N ≠ 0) (hK : K ≠ 0) (l : List Bool)
    (hl : l.length = n) :
    exactTime postMainB (Function.update (SB n N K) 11 l) ≤
        200 * (n * N * K) * (Lp n N K 0 + 1) ∧
      (n * N * K) * (n * N * K) ≤ exactTime postMainB (Function.update (SB n N K) 11 l) := by
  have hn1 : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr hn
  have hN1 : 1 ≤ N := Nat.one_le_iff_ne_zero.mpr hN
  have hK1 : 1 ≤ K := Nat.one_le_iff_ne_zero.mpr hK
  set s := Function.update (SB n N K) 11 l
  have e : run (.prim (.copy 3 16)) s = s0B n N K l := by
    rw [run_copy]; simp [s, s0B, SB, Sp]
  constructor
  · set M := Lp n N K 0
    have hL := mp (n := n) (N := N) (K := K) (X := 0)
    have hm : maxLen s ≤ M := by
      refine maxLen_update_le _ _ _ (maxLen_update_le _ _ _ (maxLen_update_le _ _ _ hL ?_) ?_) ?_
      · simp [M, Lp]; omega
      · simp [M, Lp]; omega
      · simp [M, Lp]; omega
    have t := exactTime_le_cnt _ _ (maxLe_of_noGrow postMainB noGrow_postMainB s hm)
    rw [postMainB, cnt_seq', cnt_seq', e, cnt_loopB M hn hN hK l hl] at t
    have hc : cnt M cleanup (run (.loop 10 elemP) (s0B n N K l)) ≤ 50 * (M + 1) := by
      simp only [cleanup, cnt_seq', cnt_prim', Prim.pad]; omega
    have hR := RE_le M N K hN1 hK1
    have hNK : 1 ≤ N * K := Nat.mul_le_mul hN1 hK1
    have h1 : n * (2 * M + 4 + RE M N K) ≤ n * (44 * (N * K) * (M + 1)) := by
      apply Nat.mul_le_mul_left
      have : 2 * M + 4 ≤ 4 * (N * K) * (M + 1) := by nlinarith
      nlinarith
    have h2 : n * (44 * (N * K) * (M + 1)) = 44 * (n * N * K) * (M + 1) := by ring
    have h3 : 1 ≤ n * N * K := by
      have := Nat.mul_le_mul hn1 hNK; simpa [Nat.mul_assoc] using this
    have h4 : 2 * (M + 0) + 3 + 1 + 50 * (M + 1) ≤ 60 * (n * N * K) * (M + 1) := by nlinarith
    rw [cnt_prim'] at t
    simp only [Prim.pad] at t
    have q1 : 44 * (n * N * K) * (M + 1) = 44 * ((n * N * K) * (M + 1)) := by ring
    have q2 : 60 * (n * N * K) * (M + 1) = 60 * ((n * N * K) * (M + 1)) := by ring
    have q3 : 200 * (n * N * K) * (M + 1) = 200 * ((n * N * K) * (M + 1)) := by ring
    rw [postMainB]
    omega
  · have hcf : (Prog.loop 10 elemP).CoinFree := rfl
    have p16 : (Prog.loop 10 elemP).Preserves 16 := by
      simp [Prog.Preserves, elemP, zerosK, push, sin, Prim.writes]
    have m16 := maxGe_of_preserves _ hcf p16 (s0B n N K l)
    have e16 : (s0B n N K l 16).length = n * N * K := by simp [s0B, SB, Sp]
    rw [e16] at m16
    have g := cnt_le_exactTime _ _ m16
    rw [cnt_loopB _ hn hN hK l hl] at g
    have hR := le_RE (n * N * K) N K hN1 hK1
    have ee : exactTime postMainB s = exactTime (.prim (.copy 3 16)) s +
        (exactTime (.loop 10 elemP) (s0B n N K l) +
          exactTime cleanup (run (.loop 10 elemP) (s0B n N K l))) := by
      rw [postMainB, exactTime_seq, exactTime_seq, e]
    have h1 : n * (N * K * (2 * (n * N * K))) ≤ n * (2 * (n * N * K) + 4 + RE (n * N * K) N K) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 : n * (N * K * (2 * (n * N * K))) = 2 * ((n * N * K) * (n * N * K)) := by ring
    omega

end SigabaNeo.ComponentMachines.Sampler

import SigabaNeoStd.Circuit.Ops.Shapes
import SigabaNeoStd.Circuit.Ops.PortBlocks
import SigabaNeoStd.Circuit.Ops.ArithBlocks

/-!
# `KeyEq` on column primitives

`KeyEq⟨L, W⟩` compares the bit strings `(q, k)` and `(key, len)`: `k = len` and the first `k` of
the `L` bits of `q` and `key` agree. On sixteen tapes (`0` `L`, `1` `W`, `2` `q`, `3` `k`, `4` `key`,
`5` `len`, then scratch) the program runs one round per position `j < L`, whatever `k` is: it pops
`q_j` and `key_j`, compares a `W`-bit counter `j mod 2^W` with `k` to keep the flag `k ≤ j`, and
records a mismatch `q_j ≠ key_j` before the flag. At the end it writes `[k = len ∧ ¬mismatch]`.
Every primitive is a straight-line column machine and no branch reads data, so the running time
depends only on `L` and `W`: `Θ((L + 1)(L + W + log L + log W))` steps.
-/

namespace SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

namespace KeyEqTM

open PortTM

/-- The digit operation writing `0 … 0 1`. -/
def oneOp : DigitOp := fun _ _ c => (!c, true)

theorem carryOp_oneOp : ∀ (xs ys : List Bool),
    (carryOp oneOp xs ys).1 = !xs.isEmpty ∧
      (carryOp oneOp xs ys).2 = (List.replicate xs.length false ++ [true]).tail
  | [], _ => ⟨rfl, rfl⟩
  | x :: xs, ys => by
    obtain ⟨h1, h2⟩ := carryOp_oneOp xs ys.tail
    refine ⟨rfl, ?_⟩
    simp only [carryOp, oneOp, h1, h2, List.length_cons, List.replicate_succ, List.cons_append,
      List.tail_cons]
    cases xs <;> simp [List.replicate_succ]

/-! ### Primitives on stores given as lists -/

section ListStores

variable {k : ℕ}

/-- A primitive on a store given as the list of its words. -/
def lapply : Prim k → List (List Bool) → List (List Bool)
  | .clear i, l => l.set i []
  | .copy i j, l => l.set i (l.getD j [])
  | .carry f i j, l => l.set i (carryOp f (l.getD i []) (l.getD j [])).2
  | .tail i, l => l.set i (l.getD i []).tail
  | .pop i j, l => (l.set i (l.getD i []).tail).set j ((l.getD i []).take 1)
  | .eq i j f, l => l.set f [decide (l.getD i [] = l.getD j [])]
  | .cons i b, l => l.set i (b :: l.getD i [])
  | .snoc i b, l => l.set i (l.getD i [] ++ [b])
  | .consHead i j, l => l.set i ((l.getD j []).take 1 ++ l.getD i [])
  | .snocHead i j, l => l.set i (l.getD i [] ++ (l.getD j []).take 1)

theorem apply_ofList (p : Prim k) (l : List (List Bool)) (hl : l.length = k) :
    p.apply (ofList l) = ofList (lapply p l) := by
  have h : ∀ i : Fin k, i.val < l.length := fun i => hl ▸ i.isLt
  cases p <;> simp only [Prim.apply, lapply, ofList_apply, update_ofList _ _ _ (h _)]
  all_goals first | rfl | rw [update_ofList _ _ _ (by simp [h])]

theorem tailAt_ofList (i : Fin k) (l : List (List Bool)) (hl : l.length = k) :
    Tape.tailAt i (ofList l) = ofList (l.set i (l.getD i []).tail) := by
  rw [Tape.tailAt, ofList_apply, update_ofList _ _ _ (hl ▸ i.isLt)]

theorem run_prim_ofList (p : Prim k) (l : List (List Bool)) (hl : l.length = k) :
    run (prim p) (ofList l) = ofList (lapply p l) := apply_ofList p l hl

end ListStores

/-! ### The program -/

/-- The program before the rounds. -/
def pre : Prog 16 :=
  seqs (prim (.copy 6 2))
    [prim (.copy 7 4), prim (.copy 15 2), prim (.copy 8 3), prim (.carry zeroOp 8 8),
     prim (.copy 9 8), prim (.carry oneOp 9 9),
     prim (.eq 11 11 11), prim (.carry norOp 11 11),
     prim (.eq 14 14 14), prim (.carry norOp 14 14)]

/-- One round, the loop counter being tape `15`. -/
def body : Prog 16 :=
  seqs (prim (.pop 6 12))
    [prim (.pop 7 13), prim (.eq 8 3 10), prim (.carry orOp 11 10), prim (.carry addBit 8 9),
     prim (.eq 12 13 10), prim (.carry norOp 10 11), prim (.carry orOp 14 10),
     prim (.clear 12), prim (.clear 13), prim (.clear 10)]

/-- The rounds. -/
def main : Prog 16 := loop 15 body

/-- The answer to tape `0`, the rest cleared. -/
def post : Prog 16 :=
  seqs (prim (.eq 3 5 10))
    [prim (.carry andNotOp 10 14), prim (.copy 0 10),
     prim (.clear 1), prim (.clear 2), prim (.clear 3), prim (.clear 4), prim (.clear 5),
     prim (.clear 6), prim (.clear 7), prim (.clear 8), prim (.clear 9), prim (.clear 11),
     prim (.clear 12), prim (.clear 13), prim (.clear 14), prim (.clear 15), prim (.clear 10)]

def prog : Prog 16 := seq (seq pre main) post

theorem wf : prog.WF := wf_of_wfB rfl
theorem coinFree : prog.CoinFree := rfl
theorem f1 : F1 prog := rfl

theorem obp : ObP ∅ prog := by
  unfold prog pre main body post
  simp only [seqs]
  obp_tac

/-! ### Correctness -/

/-- A mismatch before the cut `λ` among the first `j` positions. -/
def bad (X Y : List Bool) (lam : ℕ) : ℕ → Bool
  | 0 => false
  | j + 1 => bad X Y lam j || (!decide (X.getD j false = Y.getD j false) && !decide (lam ≤ j))

theorem bad_iff (X Y : List Bool) (lam : ℕ) : ∀ j,
    bad X Y lam j = true ↔ ∃ i < j, i < lam ∧ X.getD i false ≠ Y.getD i false
  | 0 => by simp [bad]
  | j + 1 => by
    rw [bad, Bool.or_eq_true, bad_iff X Y lam j]
    constructor
    · rintro (⟨i, hi, h⟩ | h)
      · exact ⟨i, by omega, h⟩
      · simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
        exact ⟨j, by omega, by omega, h.1⟩
    · rintro ⟨i, hi, hl, hne⟩
      by_cases h : i < j
      · exact .inl ⟨i, h, hl, hne⟩
      · right
        have : i = j := by omega
        subst this
        simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not]
        exact ⟨hne, by omega⟩

theorem take_eq_iff {X Y : List Bool} {L : ℕ} (hX : X.length = L) (hY : Y.length = L) (lam : ℕ) :
    X.take lam = Y.take lam ↔ bad X Y lam L = false := by
  rw [← Bool.not_eq_true, bad_iff]
  constructor
  · rintro h ⟨i, hi, hl, hne⟩
    apply hne
    have := congrArg (fun l => l.getD i false) h
    simpa [List.getD_eq_getElem?_getD, List.getElem?_take, hl] using this
  · intro h
    refine List.ext_getElem (by simp [hX, hY]) fun i h₁ h₂ => ?_
    simp only [List.length_take] at h₁
    by_contra hne
    apply h
    refine ⟨i, by omega, by omega, fun e => hne ?_⟩
    simp only [List.getElem_take]
    have hx : i < X.length := by omega
    have hy : i < Y.length := by omega
    simpa [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx, List.getElem?_eq_getElem hy]
      using e

/-- The store before round `j`. -/
def G (A B X K Y N : List Bool) (j : ℕ) : Tape.Store 16 :=
  ofList [A, B, X, K, Y, N, X.drop j, Y.drop j, Component.bitsBE K.length j,
    (List.replicate K.length false ++ [true]).tail, [], [hit true (bitsVal K) j], [], [],
    [bad X Y (bitsVal K) j], X.drop j]

theorem run_pre (A B X K Y N : List Bool) :
    run pre (ofList [A, B, X, K, Y, N] : Tape.Store 16) = G A B X K Y N 0 := by
  have hz := carryOp_zeroOp_snd K K
  have ho := (carryOp_oneOp (List.replicate K.length false) (List.replicate K.length false)).2
  rw [List.length_replicate] at ho
  funext i
  fin_cases i <;> simp [pre, seqs, run_prim, Prim.apply, G, hz, ho, norOp, carryOp_one, hit, bad,
    bitsBE_zero]

theorem run_step (A B X K Y N : List Bool) {j : ℕ} (hX : j < X.length) (hY : j < Y.length) :
    roundStep 15 body (G A B X K Y N j) = G A B X K Y N (j + 1) := by
  have hlam : bitsVal K < 2 ^ K.length := bitsVal_lt K
  have hinc := carryOp_add_succ (E := (List.replicate K.length false ++ [true]).tail)
    (length_E K.length) (bitsVal_E K.length) j
  have hH := hit_succ true hlam j
  have he : decide (Component.bitsBE K.length j = K) = decide (j % 2 ^ K.length = bitsVal K) :=
    decide_eq_decide.mpr (bitsBE_eq_iff rfl j)
  have hdX : X.drop j = X[j] :: X.drop (j + 1) := List.drop_eq_getElem_cons hX
  have hdY : Y.drop j = Y[j] :: Y.drop (j + 1) := List.drop_eq_getElem_cons hY
  have hgX : X.getD j false = X[j] := by simp [List.getD_eq_getElem?_getD, hX]
  have hgY : Y.getD j false = Y[j] := by simp [List.getD_eq_getElem?_getD, hY]
  have hF : hit true (bitsVal K) (j + 1) = decide (bitsVal K ≤ j) := by
    simp [hit]
  simp only [Bool.true_and] at hH
  simp only [roundStep, body, seqs, run_seq, G]
  simp only [tailAt_ofList, run_prim_ofList, List.length_cons, List.length_nil,
    lapply, Fin.isValue, Fin.coe_ofNat_eq_mod, Nat.reduceMod, List.getD_cons_succ, List.getD_cons_zero,
    List.set_cons_succ, List.set_cons_zero]
  rw [hinc, hdX, hdY]
  simp only [carryOp_one, orOp, norOp, List.tail_cons, List.take_succ_cons, List.take_zero,
    List.headD_cons, he, hH, hF, bad, hgX, hgY, List.cons.injEq, and_true]

theorem iter (A B X K Y N : List Bool) (hXY : X.length = Y.length) :
    ∀ j ≤ X.length, (roundStep 15 body)^[j] (G A B X K Y N 0) = G A B X K Y N j
  | 0, _ => rfl
  | j + 1, h => by
    rw [Function.iterate_succ_apply', iter A B X K Y N hXY j (by omega),
      run_step A B X K Y N (by omega) (by omega)]

theorem run_main (A B X K Y N : List Bool) (hXY : X.length = Y.length) :
    run main (G A B X K Y N 0) = G A B X K Y N X.length := by
  rw [main, run_loop]
  exact iter A B X K Y N hXY X.length le_rfl

theorem run_post (A B X K Y N : List Bool) (j : ℕ) :
    run post (G A B X K Y N j) = ofList [[decide (K = N) && !bad X Y (bitsVal K) j]] := by
  funext i
  fin_cases i <;> simp [post, seqs, run_prim, Prim.apply, G, andNotOp, carryOp_one]

theorem run_prog (A B X K Y N : List Bool) (hXY : X.length = Y.length) :
    run prog (ofList [A, B, X, K, Y, N] : Tape.Store 16) =
      ofList [[decide (K = N) && !bad X Y (bitsVal K) X.length]] := by
  simp only [prog, run_seq, run_pre, run_main _ _ _ _ _ _ hXY, run_post]

/-! ### The Component -/

theorem inputStore_eq (L W : ℕ) (q : List ℕ) (k : ℕ) (key : List ℕ) (len : ℕ) :
    KeyEq.inputStore 16 [L, W] [q, [k], key, [len]] =
      ofList [Component.bitsBE (Nat.size L) L, Component.bitsBE (Nat.size W) W, q.flatMap (Component.bitsBE 1),
        Component.bitsBE W k, key.flatMap (Component.bitsBE 1), Component.bitsBE W len] := by
  funext i
  fin_cases i <;> simp [Component.inputStore, Component.words, KeyEq, pt, Component.env, Size.eval, List.lookup]

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : KeyEq.Admissible ps xs) :
    ∃ L W q k key len, ps = [L, W] ∧ xs = [q, [k], key, [len]] ∧ q.length = L ∧
      (∀ y ∈ q, y < 2) ∧ k < 2 ^ W ∧ key.length = L ∧ (∀ y ∈ key, y < 2) ∧ len < 2 ^ W := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [L, W], [q, kk, key, ll], _, _ =>
    simp only [KeyEq, pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hsh
    obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, ⟨h5, h6⟩, ⟨h7, h8⟩⟩ := hsh
    simp only [Component.env, Size.eval, List.lookup, List.zip_cons_cons, List.zip_nil_right] at h1 h3 h5 h7
    simp only [Size.eval, Component.env, List.lookup, List.zip_cons_cons, List.zip_nil_right] at h2 h4 h6 h8
    match kk, ll, h3, h7 with
    | [k], [len], _, _ =>
      refine ⟨L, W, q, k, key, len, rfl, rfl, by simpa using h1, ?_, ?_, by simpa using h5, ?_, ?_⟩
      · simpa using h2
      · simpa using h4
      · simpa using h6
      · simpa using h8

theorem bitsBE_inj {W a b : ℕ} (ha : a < 2 ^ W) (hb : b < 2 ^ W) :
    Component.bitsBE W a = Component.bitsBE W b ↔ a = b := by
  constructor
  · intro h
    have := congrArg bitsVal h
    rwa [bitsVal_bitsBE, bitsVal_bitsBE, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
  · rintro rfl; rfl

theorem implements :
    (toComponent (progM (relay KeyEq prog))).Implements KeyEq
      fun ps => exactTime (relay KeyEq prog) (canon KeyEq 16 ps) :=
  implements_prog KeyEq prog wf coinFree (P := ∅) (by simp) obp (fun _ => rfl) (by decide)
    fun ps xs h => by
    obtain ⟨L, W, q, k, key, len, rfl, rfl, hq, hq2, hk, hkey, hkey2, hlen⟩ := admissible h
    have hX : (q.flatMap (Component.bitsBE 1)).length = (key.flatMap (Component.bitsBE 1)).length := by
      rw [flatMap_bitsBE_one hq2, flatMap_bitsBE_one hkey2, length_natsToBits,
        length_natsToBits, hq, hkey]
    rw [inputStore_eq, run_prog _ _ _ _ _ _ hX]
    have e : KeyEq.meaning [L, W] [q, [k], key, [len]] [] =
        [[(decide (k = len) &&
          queryWord L q k == queryWord L key len).toNat]] := rfl
    have ho : ∀ b : Bool, KeyEq.outputStore0 16 [L, W] [[b.toNat]] = ofList [[b]] := by
      intro b
      funext i
      fin_cases i <;> cases b <;> simp [Component.outputStore0, Component.words, KeyEq, pt, Size.eval, Component.bitsBE]
    rw [e, ho]
    congr 3
    rw [flatMap_bitsBE_one hq2, flatMap_bitsBE_one hkey2, bitsVal_bitsBE, Nat.mod_eq_of_lt hk,
      length_natsToBits, hq]
    have hl1 : (natsToBits q).length = L := by rw [length_natsToBits, hq]
    have hl2 : (natsToBits key).length = L := by rw [length_natsToBits, hkey]
    by_cases hkl : k = len
    · subst hkl
      have := take_eq_iff hl1 hl2 k
      simp only [queryWord, fit_of_length hq, fit_of_length hkey, decide_true,
        Bool.true_and]
      cases hb : bad (natsToBits q) (natsToBits key) k L
      · simp [this.mpr hb]
      · have : ¬ (natsToBits q).take k = (natsToBits key).take k := fun h' => by
          rw [this.mp h'] at hb; exact absurd hb (by simp)
        simp [this]
    · simp [hkl, (bitsBE_inj hk hlen).not.mpr hkl]

/-! ### Running time -/

theorem canon_eq (L W : ℕ) :
    canon KeyEq 16 [L, W] = KeyEq.inputStore 16 [L, W]
      [List.replicate L 0, [0], List.replicate L 0, [0]] := by
  simp [canon, Component.zeroInputs, KeyEq, pt, Component.env, Size.eval]

theorem cnt_pre (M : ℕ) (s : Tape.Store 16) : cnt M pre s = 11 * (2 * M + 3) := by
  simp only [pre, seqs, cnt, Prim.pad]; ring

theorem cnt_body (M : ℕ) (s : Tape.Store 16) : cnt M body s = 11 * (2 * M + 3) := by
  simp only [body, seqs, cnt, Prim.pad]; ring

theorem cnt_post (M : ℕ) (s : Tape.Store 16) : cnt M post s = 18 * (2 * M + 3) := by
  simp only [post, seqs, cnt, Prim.pad]; ring

theorem cnt_main (A B X K Y N : List Bool) (M : ℕ) :
    cnt M main (G A B X K Y N 0) =
      1 + if X = [] then 1 else X.length * (2 * M + 4 + 11 * (2 * M + 3)) := by
  rw [main, cnt_loop_const M 15 body _ (R := 11 * (2 * M + 3)) fun j _ => cnt_body M _]
  simp [G]

theorem steps_bounds (L W : ℕ) :
    let M0 := max (max (Nat.size L) (Nat.size W)) (max L W)
    11 * (2 * M0 + 3) + L * (2 * M0) ≤ exactTime prog (canon KeyEq 16 [L, W]) ∧
      exactTime prog (canon KeyEq 16 [L, W]) ≤
        29 * (2 * (M0 + 1) + 3) + 2 + L * (2 * (M0 + 1) + 4 + 11 * (2 * (M0 + 1) + 3)) := by
  intro M0
  rw [canon_eq, inputStore_eq]
  set A := Component.bitsBE (Nat.size L) L
  set B := Component.bitsBE (Nat.size W) W
  set X := (List.replicate L 0).flatMap (Component.bitsBE 1)
  set K := Component.bitsBE W 0
  have hX : X.length = L := by
    simp [X, List.length_flatMap, Component.length_bitsBE, List.sum_replicate]
  have hA : A.length = Nat.size L := Component.length_bitsBE _ _
  have hB : B.length = Nat.size W := Component.length_bitsBE _ _
  have hK : K.length = W := Component.length_bitsBE _ _
  have hpre := run_pre A B X K X K
  constructor
  · have hp : ∀ c : Fin 16, c.val < 6 → (seq pre main).Preserves c := fun c hc =>
      preserves_of_preservesB (by fin_cases c <;> simp at hc <;> rfl)
    have g0 := maxGe_of_preserves (c := 0) (seq pre main) rfl (hp 0 (by decide))
      (ofList [A, B, X, K, X, K] : Tape.Store 16)
    have g1 := maxGe_of_preserves (c := 1) (seq pre main) rfl (hp 1 (by decide))
      (ofList [A, B, X, K, X, K] : Tape.Store 16)
    have g2 := maxGe_of_preserves (c := 2) (seq pre main) rfl (hp 2 (by decide))
      (ofList [A, B, X, K, X, K] : Tape.Store 16)
    have g3 := maxGe_of_preserves (c := 3) (seq pre main) rfl (hp 3 (by decide))
      (ofList [A, B, X, K, X, K] : Tape.Store 16)
    have g := ArithTM.MaxGe.max (ArithTM.MaxGe.max g0 g1) (ArithTM.MaxGe.max g2 g3)
    have e : max (max ((ofList [A, B, X, K, X, K] : Tape.Store 16) 0).length
        ((ofList [A, B, X, K, X, K] : Tape.Store 16) 1).length)
        (max ((ofList [A, B, X, K, X, K] : Tape.Store 16) 2).length
          ((ofList [A, B, X, K, X, K] : Tape.Store 16) 3).length) = M0 := by
      simp [hA, hB, hX, hK, M0]
    rw [e] at g
    have h1 := cnt_le_exactTime _ _ g
    have h2 : exactTime (seq pre main) (ofList [A, B, X, K, X, K] : Tape.Store 16) ≤
        exactTime prog (ofList [A, B, X, K, X, K]) := by
      simp only [prog, exactTime_seq]; omega
    simp only [cnt] at h1
    rw [cnt_pre, hpre, cnt_main, hX] at h1
    split_ifs at h1 with hx
    · have : L = 0 := by rw [← hX, hx]; rfl
      subst this; simp only [Nat.zero_mul, Nat.add_zero]; omega
    · nlinarith
  · have hM : maxLen (ofList [A, B, X, K, X, K] : Tape.Store 16) ≤ M0 + 1 := by
      refine maxLen_ofList_le ?_
      simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, hA, hB,
        hX, hK, M0]
      omega
    have h1 := exactTime_le_cnt _ _ (maxLe_of_f1 (by omega) prog f1 _ hM)
    have e2 : cnt (M0 + 1) prog (ofList [A, B, X, K, X, K] : Tape.Store 16) =
        cnt (M0 + 1) pre (ofList [A, B, X, K, X, K]) +
          cnt (M0 + 1) main (run pre (ofList [A, B, X, K, X, K])) +
          cnt (M0 + 1) post (run main (run pre (ofList [A, B, X, K, X, K]))) := rfl
    rw [e2, cnt_pre, hpre, cnt_main, cnt_post, hX] at h1
    split_ifs at h1 <;> omega

end KeyEqTM

/-- **`KeyEq` on column primitives**: one round per position, whatever the lengths;
`Θ((L + 1)(L + W + log L + log W))` steps. -/
def KeyEq.tm : Impl KeyEq :=
  progImpl KeyEq KeyEq.shaped KeyEqTM.prog
    (.mul (.add "L" (.const 1)) (.add (.add "L" "W") (.add (.clog2 "L") (.clog2 "W"))))
    KeyEqTM.implements rfl
    ⟨400, by norm_num, fun ps hps => by
    match ps, hps with
    | [L, W], _ =>
      have h := KeyEqTM.steps_bounds L W
      have e1 : KeyEq.env [L, W] "L" = L := rfl
      have e2 : KeyEq.env [L, W] "W" = W := rfl
      simp only [Size.eval, e1, e2]
      simp only at h
      have c1 := clog_le_size L; have c2 := clog_le_size W
      have c3 := size_le_clog L; have c4 := size_le_clog W
      set M0 := max (max (Nat.size L) (Nat.size W)) (max L W)
      set S := L + W + (Nat.clog 2 L + Nat.clog 2 W)
      have hM1 : M0 ≤ S + 2 := by omega
      have hM2 : S ≤ 4 * M0 := by omega
      have hL : L + 1 ≤ (L + 1) * S + 1 := by
        rcases Nat.eq_zero_or_pos S with h0 | h0
        · have : L = 0 := by omega
          subst this; omega
        · nlinarith
      have p1 : L * M0 ≤ L * (S + 2) := Nat.mul_le_mul_left _ hM1
      have p2 : L * S ≤ L * (4 * M0) := Nat.mul_le_mul_left _ hM2
      constructor <;> nlinarith⟩

end SigabaNeo.Circuit.Ops

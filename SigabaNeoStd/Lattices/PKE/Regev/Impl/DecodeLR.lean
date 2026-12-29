import SigabaNeoStd.Lattices.PKE.Regev.Impl.Shapes
import SigabaNeoStd.Circuit.Ops.Basic

namespace SigabaNeo.Lattices.PKE.Regev

open SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

namespace DecodeLRTM

def andOp : DigitOp := fun x y _ => (x && y, false)
def orOp : DigitOp := fun x y _ => (x || y, false)
def andNotOp : DigitOp := fun x y _ => (x && !y, false)
def notAndOp : DigitOp := fun x y _ => (!x && y, false)
def zeroOp : DigitOp := fun _ _ _ => (false, false)

abbrev P (p : Prim 13) : Prog 13 := .prim p

/-- Straight-line programs. -/
def line : List (Prim 13) → Prog 13
  | [] => P (.clear 12)
  | [p] => P p
  | p :: ps => .seq (P p) (line ps)

/-- The first six bits of `q` on tape `7`. -/
def blockT : List (Prim 13) :=
  [.copy 6 2] ++ (List.replicate 6 [.snocHead 7 6, .tail 6]).flatten ++ [.clear 6]

/-- The pattern test on tape `8`. -/
def blockP : List (Prim 13) :=
  [.cons 9 false, .cons 9 true, .cons 9 false, .cons 9 false, .cons 9 true, .cons 9 false,
   .carry andOp 9 7,
   .cons 10 false, .cons 10 false, .cons 10 true, .cons 10 false, .cons 10 false, .cons 10 true,
   .carry orOp 10 9, .eq 7 10 8, .clear 9, .clear 10]

/-- `k = 6` on tape `11`, `k < 6` on tape `12`. -/
def blockK : List (Prim 13) :=
  [.copy 9 3, .carry zeroOp 9 9, .snoc 9 true, .snoc 9 true, .snoc 9 false, .cons 9 false,
   .copy 10 3, .cons 10 false, .cons 10 false, .cons 10 false, .cons 10 false,
   .eq 10 9 11, .carry subBit 10 9, .pop 10 12, .clear 9, .clear 10]

/-- `L = 6`, then `ok` on tape `8`. -/
def blockC : List (Prim 13) :=
  [.cons 9 false, .cons 9 true, .cons 9 true, .eq 0 9 10, .carry andNotOp 10 12,
   .carry orOp 11 10, .carry andOp 8 11, .carry andNotOp 8 4,
   .clear 9, .clear 10, .clear 11, .clear 12]

/-- `μ` and `used'`, the outputs. -/
def blockO : List (Prim 13) :=
  [.copy 9 7, .tail 9, .pop 9 10, .tail 9, .tail 9, .pop 9 11, .clear 9,
   .copy 12 5, .carry andOp 12 11, .copy 9 5, .carry notAndOp 9 10, .carry orOp 12 9,
   .copy 9 8, .carry andOp 9 12, .copy 10 8, .carry orOp 10 4,
   .copy 0 8, .copy 1 9, .copy 2 10,
   .clear 3, .clear 4, .clear 5, .clear 6, .clear 7, .clear 8, .clear 9, .clear 10, .clear 11,
   .clear 12]

def prims : List (Prim 13) := blockT ++ blockP ++ blockK ++ blockC ++ blockO

def prog : Prog 13 := line prims

theorem wf : prog.WF := wf_of_wfB rfl
theorem coinFree : prog.CoinFree := rfl

theorem carryOp_single (f : DigitOp) (x : Bool) (ys : List Bool) :
    carryOp f [x] ys = ((f x (ys.headD false) false).2, [(f x (ys.headD false) false).1]) := rfl

theorem run_line_cons (p : Prim 13) (ps : List (Prim 13)) (s : Tape.Store 13) (h : ps ≠ []) :
    run (line (p :: ps)) s = run (line ps) (p.apply s) := by
  match ps, h with
  | q :: qs, _ => rfl

theorem carryOp_zeroOp : ∀ xs ys : List Bool, (carryOp zeroOp xs ys).2 = List.replicate xs.length false
  | [], _ => rfl
  | x :: xs, ys => by simp [carryOp, zeroOp, carryOp_zeroOp xs, List.replicate_succ]

def S6 : List Bool := [false, true, false, false, true, false]
def C6 : List Bool := [true, false, false, true, false, false]
def eqPat (T : List Bool) : Bool := decide (T = (carryOp orOp C6 (carryOp andOp S6 T).2).2)
def K4 (K : List Bool) : List Bool := false :: false :: false :: false :: K
def Z4 (K : List Bool) : List Bool := false :: (List.replicate K.length false ++ [true, true, false])
def eqK (K : List Bool) : Bool := decide (K4 K = Z4 K)
def ltK (K : List Bool) : Bool := ((carryOp subBit (K4 K) (Z4 K)).2.take 1).headD false
def isL6 (A0 : List Bool) : Bool := decide (A0 = [true, true, false])
def okB (A0 T K : List Bool) (u : Bool) : Bool :=
  (eqPat T && (eqK K || (isL6 A0 && !ltK K))) && !u

def bit1 (T : List Bool) : Bool := (T.tail.take 1).headD false
def bit4 (T : List Bool) : Bool := (T.tail.tail.tail.tail.take 1).headD false
def muB (A0 T K : List Bool) (u b : Bool) : Bool :=
  okB A0 T K u && ((b && bit4 T) || (!b && bit1 T))

theorem run_rest (A0 A1 Q K T : List Bool) (u b : Bool) :
    run (line (blockP ++ blockK ++ blockC ++ blockO))
        (ofList [A0, A1, Q, K, [u], [b], [], T] : Tape.Store 13) =
      ofList [[okB A0 T K u], [muB A0 T K u b], [okB A0 T K u || u]] := by
  funext i
  fin_cases i <;> simp [line, blockP, blockK, blockC, blockO, run_prim, Prim.apply, ofList,
    carryOp_single, carryOp_zeroOp, andOp, orOp, andNotOp, notAndOp, okB, muB, eqPat, eqK, ltK,
    isL6, K4, Z4, S6, C6, bit1, bit4] <;> rfl

theorem run_T (A0 A1 Q K : List Bool) (u b : Bool) :
    run (line blockT) (ofList [A0, A1, Q, K, [u], [b]] : Tape.Store 13) =
      ofList [A0, A1, Q, K, [u], [b], [], Q.take 6] := by
  funext i
  fin_cases i <;> simp [line, blockT, run_prim, Prim.apply, ofList]
  all_goals rcases Q with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, Q⟩⟩⟩⟩⟩⟩ <;> simp

theorem fit_of_length {L : ℕ} {xs : List ℕ} (h : xs.length = L) : fit L xs = xs := by
  simp [fit, ← h]

theorem run_line_append : ∀ (l₁ l₂ : List (Prim 13)) (s : Tape.Store 13), l₁ ≠ [] → l₂ ≠ [] →
    run (line (l₁ ++ l₂)) s = run (line l₂) (run (line l₁) s)
  | [], _, _, h, _ => absurd rfl h
  | [p], l₂, s, _, h₂ => by
    obtain ⟨q, qs, rfl⟩ := List.exists_cons_of_ne_nil h₂
    rfl
  | p :: q :: ps, l₂, s, _, h₂ => by
    rw [List.cons_append, run_line_cons p _ s (by simp), run_line_append (q :: ps) l₂ _ (by simp) h₂,
      run_line_cons p (q :: ps) s (by simp)]

theorem run_prog (A0 A1 Q K : List Bool) (u b : Bool) :
    run prog (ofList [A0, A1, Q, K, [u], [b]] : Tape.Store 13) =
      ofList [[okB A0 (Q.take 6) K u], [muB A0 (Q.take 6) K u b], [okB A0 (Q.take 6) K u || u]] := by
  rw [prog, prims, List.append_assoc, List.append_assoc, List.append_assoc,
    run_line_append _ _ _ (by simp [blockT]) (by simp [blockP]), run_T, ← List.append_assoc,
    ← List.append_assoc, run_rest]

/-! ### The tests -/

theorem decodeLR_of_length {l : List Bool} (h : l.length ≠ 6) : decodeLR l = none := by
  unfold decodeLR
  split
  · simp at h
  · rfl

theorem decodeLR_take (Q : List Bool) (k : ℕ) :
    decodeLR (Q.take k) =
      if k = 6 ∨ (Q.length = 6 ∧ 6 ≤ k) then decodeLR (Q.take 6) else none := by
  split_ifs with h
  · rcases h with rfl | ⟨hl, hk⟩
    · rfl
    · rw [List.take_of_length_le (by omega), List.take_of_length_le (by omega)]
  · exact decodeLR_of_length (by simp only [List.length_take]; omega)

theorem pat_spec (Q : List Bool) :
    eqPat (Q.take 6) = (decodeLR (Q.take 6)).isSome ∧
      ∀ x y, decodeLR (Q.take 6) = some (x, y) → bit1 (Q.take 6) = x ∧ bit4 (Q.take 6) = y := by
  rcases Q with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, Q⟩⟩⟩⟩⟩⟩ <;>
    simp [eqPat, decodeLR, carryOp, andOp, orOp, S6, C6, bit1, bit4]
  cases a <;> cases c <;> cases d <;> cases f <;> simp

theorem replicate_false_append (n : ℕ) (l : List Bool) :
    bitsVal (List.replicate n false ++ l) = bitsVal l := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, bitsVal_cons_false, ih]

theorem eqK_eq {K : List Bool} : eqK K = decide (bitsVal K = 6) := by
  unfold eqK K4 Z4
  have hv : bitsVal (List.replicate K.length false ++ [true, true, false]) = 6 := by
    rw [replicate_false_append]; rfl
  refine Bool.eq_iff_iff.mpr ?_
  simp only [decide_eq_true_eq, List.cons.injEq, true_and]
  constructor
  · intro h
    have := congrArg bitsVal h
    simpa [hv] using this
  · intro h
    exact eq_of_bitsVal_eq (by simp) (by simp [hv, h])

theorem ltK_eq {K : List Bool} : ltK K = decide (bitsVal K < 6) := by
  unfold ltK K4 Z4
  have hv : bitsVal (List.replicate K.length false ++ [true, true, false]) = 6 := by
    rw [replicate_false_append]; rfl
  rw [carryOp, subC_borrow _ _ (by simp)]
  simp [subBit, hv]

theorem isL6_eq (L : ℕ) : isL6 (Component.bitsBE (Nat.size L) L) = decide (L = 6) := by
  unfold isL6
  refine Bool.eq_iff_iff.mpr ?_
  simp only [decide_eq_true_eq]
  constructor
  · intro h
    have := bitsVal_bitsBE_size L
    rw [h] at this
    exact this.symm.trans rfl
  · rintro rfl
    decide

/-! ### The Component -/

theorem inputStore_eq (L W : ℕ) (q : List ℕ) (k u b : ℕ) :
    DecodeLR.inputStore 13 [L, W] [q, [k], [u], [b]] =
      ofList [Component.bitsBE (Nat.size L) L, Component.bitsBE (Nat.size W) W, q.flatMap (Component.bitsBE 1),
        Component.bitsBE W k, Component.bitsBE 1 u, Component.bitsBE 1 b] := by
  funext i
  fin_cases i <;> simp [Component.inputStore, Component.words, DecodeLR, pt, Component.env, Size.eval, List.lookup]

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : DecodeLR.Admissible ps xs) :
    ∃ L W q k u b, ps = [L, W] ∧ xs = [q, [k], [u], [b]] ∧ q.length = L ∧ (∀ y ∈ q, y < 2) ∧
      k < 2 ^ W ∧ u < 2 ∧ b < 2 := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [L, W], [q, kk, uu, bb], _, _ =>
    simp only [DecodeLR, pt, List.zip_cons_cons, List.zip_nil_right, List.mem_cons,
      List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq] at hsh
    obtain ⟨⟨hq, hq'⟩, ⟨hk, hk'⟩, ⟨hu, hu'⟩, ⟨hb, hb'⟩⟩ := hsh
    simp only [Size.eval, Component.env] at hq hk hu hb hq' hk' hu' hb'
    match kk, uu, bb, hk, hu, hb with
    | [k], [u], [b], _, _, _ =>
      refine ⟨L, W, q, k, u, b, rfl, rfl, by simpa using hq, by simpa using hq', ?_, ?_, ?_⟩
      · simpa [List.lookup] using hk'
      · simpa using hu'
      · simpa using hb'

theorem bitsBE_toNat (x : Bool) : Component.bitsBE 1 x.toNat = [x] := by cases x <;> rfl

theorem obp : ObP ∅ prog := by
  unfold prog prims blockT blockP blockK blockC blockO
  simp only [List.replicate, List.flatten, List.cons_append, List.nil_append]
  obp_tac

/-- **The tests decide the query.** -/
theorem spec (L W k : ℕ) (q : List ℕ) (hl : q.length = L) (hk : k < 2 ^ W) (u b : ℕ) :
    DecodeLR.meaning [L, W] [q, [k], [u], [b]] [] =
    [[(okB (Component.bitsBE (Nat.size L) L) ((natsToBits q).take 6) (Component.bitsBE W k) (u != 0)).toNat],
      [(muB (Component.bitsBE (Nat.size L) L) ((natsToBits q).take 6) (Component.bitsBE W k) (u != 0)
        (b != 0)).toNat],
      [(okB (Component.bitsBE (Nat.size L) L) ((natsToBits q).take 6) (Component.bitsBE W k) (u != 0) ||
        (u != 0)).toNat]] := by
  have hQ : (natsToBits q).length = L := by rw [length_natsToBits, hl]
  have hK : bitsVal (Component.bitsBE W k) = k := by rw [bitsVal_bitsBE, Nat.mod_eq_of_lt hk]
  obtain ⟨hp, hxy⟩ := pat_spec (natsToBits q)
  simp only [DecodeLR, queryWord, elem, port, par, List.getD_cons_zero, List.getD_cons_succ,
    List.headD_cons]
  rw [fit_of_length hl]
  generalize (u != 0) = u'
  generalize (b != 0) = b'
  generalize natsToBits q = Q at hQ hp hxy
  unfold muB okB
  rw [eqK_eq, ltK_eq, isL6_eq, hK, hp, decodeLR_take, hQ]
  by_cases hc : k = 6 ∨ (L = 6 ∧ 6 ≤ k)
  · have hc' : (decide (k = 6) || (decide (L = 6) && !decide (k < 6))) = true := by
      rcases hc with h | ⟨h1, h2⟩
      · simp [h]
      · simp [h1]; omega
    simp only [hc, ↓reduceIte, hc']
    rcases hd : decodeLR (Q.take 6) with _ | ⟨x, y⟩
    · cases u' <;> simp
    · obtain ⟨h1, h4⟩ := hxy x y hd
      rw [h1, h4]
      cases u' <;> cases b' <;> cases x <;> cases y <;> simp
  · have hc' : (decide (k = 6) || (decide (L = 6) && !decide (k < 6))) = false := by
      simp only [not_or, not_and] at hc
      by_cases h : L = 6
      · simp [hc.1, h]; omega
      · simp [hc.1, h]
    simp only [hc, ↓reduceIte, hc']
    cases u' <;> simp

theorem implements :
    (toComponent (progM (relay DecodeLR prog))).Implements DecodeLR
      fun ps => exactTime (relay DecodeLR prog) (canon DecodeLR 13 ps) :=
  implements_prog DecodeLR prog wf coinFree (P := ∅) (by simp) obp (fun _ => rfl) (by decide)
    fun ps xs h => by
    obtain ⟨L, W, q, k, u, b, rfl, rfl, hl, hq, hk, hu, hb⟩ := admissible h
    rw [inputStore_eq, bitsBE_one hu, bitsBE_one hb, flatMap_bitsBE_one hq, run_prog,
      spec L W k q hl hk u b]
    funext i
    fin_cases i <;> simp [Component.outputStore0, Component.words, DecodeLR, pt, Size.eval, bitsBE_toNat]

/-! ### Running time -/

theorem grow_le (p : Prim 13) : p.grow ≤ 1 := by cases p <;> simp [Prim.grow]
theorem pad_le (p : Prim 13) : p.pad ≤ 1 := by cases p <;> simp [Prim.pad]

/-- A straight line of `N` primitives sweeps words at most `L + N` long. -/
theorem timeBound_line : ∀ (ps : List (Prim 13)) (L : ℕ),
    timeBound (line ps) L ≤ (ps.length + 1) * (2 * (L + ps.length + 1) + 3)
  | [], L => by simp only [line, timeBound, Prim.pad]; nlinarith
  | [p], L => by simp only [line, timeBound]; have := pad_le p; simp; nlinarith
  | p :: q :: ps, L => by
    have ih := timeBound_line (q :: ps) (L + p.grow)
    show 2 * (L + p.pad) + 3 + timeBound (line (q :: ps)) (L + p.grow) ≤ _
    have := pad_le p; have := grow_le p
    simp only [List.length_cons] at ih ⊢
    nlinarith

theorem length_prims : prims.length = 88 := rfl

/-- The longest word at the start. -/
def M (L W : ℕ) : ℕ := max (max L W) 1

theorem canon_eq (L W : ℕ) :
    canon DecodeLR 13 [L, W] =
      ofList [Component.bitsBE (Nat.size L) L, Component.bitsBE (Nat.size W) W,
        (List.replicate L 0).flatMap (Component.bitsBE 1), Component.bitsBE W 0, Component.bitsBE 1 0,
        Component.bitsBE 1 0] := by
  rw [canon, show DecodeLR.zeroInputs [L, W] = [List.replicate L 0, [0], [0], [0]] by
    simp [Component.zeroInputs, DecodeLR, pt, Component.env, Size.eval], inputStore_eq]

theorem maxLen_canon (L W : ℕ) : maxLen (canon DecodeLR 13 [L, W]) = M L W := by
  rw [canon_eq]
  have hq : ((List.replicate L 0).flatMap (Component.bitsBE 1)).length = L := by
    simp [List.length_flatMap, Component.length_bitsBE, List.sum_replicate]
  have hL := size_le_self L
  have hW := size_le_self W
  set l := [Component.bitsBE (Nat.size L) L, Component.bitsBE (Nat.size W) W,
        (List.replicate L 0).flatMap (Component.bitsBE 1), Component.bitsBE W 0, Component.bitsBE 1 0, Component.bitsBE 1 0]
  refine le_antisymm (maxLen_ofList_le ?_) ?_
  · simp only [l, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq,
      Component.length_bitsBE, hq, M]
    omega
  · have h2 := le_maxLen_ofList (k := 13) l 2
    have h3 := le_maxLen_ofList (k := 13) l 3
    have h4 := le_maxLen_ofList (k := 13) l 4
    have e2 : (l.getD (2 : Fin 13).val []).length = L := hq
    have e3 : (l.getD (3 : Fin 13).val []).length = W := Component.length_bitsBE W 0
    have e4 : (l.getD (4 : Fin 13).val []).length = 1 := Component.length_bitsBE 1 0
    rw [e2] at h2; rw [e3] at h3; rw [e4] at h4
    simp only [M]
    omega

theorem steps_bounds (L W : ℕ) :
    2 * M L W + 3 ≤ exactTime prog (canon DecodeLR 13 [L, W]) ∧
      exactTime prog (canon DecodeLR 13 [L, W]) ≤ 89 * (2 * (M L W + 89) + 3) := by
  constructor
  · have := le_exactTime_seq_left (P (.copy 6 2)) (line (prims.drop 1)) (canon DecodeLR 13 [L, W])
    rw [exactTime_prim, maxLen_canon] at this
    exact this
  · have h := exactTime_le_timeBound prog coinFree _ _ (maxLen_canon L W).le
    have h2 := timeBound_line prims (M L W)
    rw [length_prims] at h2
    exact h.trans h2

end DecodeLRTM

/-- **`DecodeLR` on column primitives**: 88 primitives, `Θ(L + W)` steps. -/
def DecodeLR.tm : Circuit.Impl DecodeLR :=
  progImpl DecodeLR DecodeLR.shaped DecodeLRTM.prog (.add "L" "W")
    DecodeLRTM.implements rfl
    ⟨20000, by norm_num, fun ps hps => by
    match ps, hps with
    | [L, W], _ =>
      have h := DecodeLRTM.steps_bounds L W
      have e1 : DecodeLR.env [L, W] "L" = L := rfl
      have e2 : DecodeLR.env [L, W] "W" = W := rfl
      simp only [Size.eval, e1, e2]
      simp only [DecodeLRTM.M] at h
      constructor <;> omega⟩

end SigabaNeo.Lattices.PKE.Regev

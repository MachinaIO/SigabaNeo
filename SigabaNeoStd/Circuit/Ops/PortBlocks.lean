import SigabaNeoStd.Circuit.Ops.Basic
import SigabaNeoStd.Machines.ComponentMachine.Unary

/-!
# Shared blocks of the word-port machines

The machines of `PortRead` and `PortWrite` (`SigabaNeoStd.Circuit.Ops.PortRead`,
`…PortWrite`) run on `24` tapes and share one loop: a pass over a bit string that cuts it at a
length held in binary, with a running time that does not depend on that length.

* `F1`: programs without coins whose primitives never lengthen a word, except `eq`, which writes a
  one-bit word. On words at most `M ≥ 1` long they keep every word at most `M` long
  (`maxLe_of_f1`).
* `cnt_loop_le`, `cntU`: upper bounds on the charged time `cnt` of loops and loop-free programs.
* `body`: one round of the cutting pass. Round `j` pops the bit `x_j` of the source word (tape
  `18`), compares the counter `j mod 2^W` (tape `14`) with the limit `λ` (tape `12`), keeps a flag
  `λ ≤ j` (tape `15`, only when tape `20` is not blank), shifts `x_j ∧ ¬(λ ≤ j)` into the output
  register (tape `21`) and counts the positions `j < |x|` before the cut (tape `22`).
  `run_loop_body` gives the store after `n` rounds.
-/

namespace SigabaNeo.Circuit.Ops.PortTM

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

variable {k : ℕ}

/-! ### Programs that lengthen no word but by `eq` -/

/-- The primitives that write no word longer than the longest one, or a one-bit word. -/
def f1PrimB : Prim k → Bool
  | .eq _ _ _ => true
  | p => p.noGrowB

/-- No coin, and only `f1PrimB` primitives. -/
def f1B : Prog k → Bool
  | prim p => f1PrimB p
  | coin _ => false
  | seq p q => f1B p && f1B q
  | ifBlank _ p q => f1B p && f1B q
  | ifBit _ p q => f1B p && f1B q
  | loop _ body => f1B body

/-- `F1 p`: `p` has no coin and lengthens no word beyond one bit but by its own words. -/
def F1 (p : Prog k) : Prop := f1B p = true

instance (p : Prog k) : Decidable (F1 p) := inferInstanceAs (Decidable (_ = _))

theorem coinFree_of_f1 : ∀ {p : Prog k}, F1 p → p.CoinFree
  | prim _, _ => rfl
  | coin _, h => absurd h (by simp [F1, f1B])
  | seq p q, h => by
    simp only [F1, f1B, Bool.and_eq_true] at h
    exact (Bool.and_eq_true _ _).mpr ⟨coinFree_of_f1 h.1, coinFree_of_f1 h.2⟩
  | ifBlank _ p q, h => by
    simp only [F1, f1B, Bool.and_eq_true] at h
    exact (Bool.and_eq_true _ _).mpr ⟨coinFree_of_f1 h.1, coinFree_of_f1 h.2⟩
  | ifBit _ p q, h => by
    simp only [F1, f1B, Bool.and_eq_true] at h
    exact (Bool.and_eq_true _ _).mpr ⟨coinFree_of_f1 h.1, coinFree_of_f1 h.2⟩
  | loop _ body, h => coinFree_of_f1 (p := body) h

theorem maxLen_apply_f1 {p : Prim k} (hp : f1PrimB p = true) {M : ℕ} (hM : 1 ≤ M) {s : Tape.Store k}
    (hs : maxLen s ≤ M) : maxLen (p.apply s) ≤ M := by
  by_cases he : ∃ i j f, p = .eq i j f
  · obtain ⟨i, j, f, rfl⟩ := he
    exact maxLen_update_le s f _ hs (by simpa using hM)
  · have hng : p.noGrowB = true := by
      cases p <;> simp_all [f1PrimB]
    have h := Prim.maxLen_apply p s hs
    rwa [Prim.grow_of_noGrowB hng, Nat.add_zero] at h

theorem maxLen_run_f1 {M : ℕ} (hM : 1 ≤ M) : ∀ (p : Prog k), F1 p → ∀ s : Tape.Store k,
    maxLen s ≤ M → maxLen (run p s) ≤ M
  | prim p, h, s, hs => maxLen_apply_f1 h hM hs
  | coin _, h, _, _ => absurd h (by simp [F1, f1B])
  | seq p q, h, s, hs => by
    simp only [F1, f1B, Bool.and_eq_true] at h
    exact maxLen_run_f1 hM q h.2 _ (maxLen_run_f1 hM p h.1 s hs)
  | ifBlank i p q, h, s, hs => by
    simp only [F1, f1B, Bool.and_eq_true] at h
    rw [run_ifBlank]; split_ifs
    · exact maxLen_run_f1 hM p h.1 s hs
    · exact maxLen_run_f1 hM q h.2 s hs
  | ifBit i p q, h, s, hs => by
    simp only [F1, f1B, Bool.and_eq_true] at h
    rw [run_ifBit]; split_ifs
    · exact maxLen_run_f1 hM p h.1 s hs
    · exact maxLen_run_f1 hM q h.2 s hs
  | loop i body, h, s, hs => by
    have hb : F1 body := h
    rw [run_loop]
    generalize (s i).length = n
    induction n with
    | zero => exact hs
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact maxLen_run_f1 hM body hb _ ((maxLen_tailAt i _).trans ih)

/-- An `F1` program keeps every word at most `M ≥ 1` long. -/
theorem maxLe_of_f1 {M : ℕ} (hM : 1 ≤ M) : ∀ (p : Prog k), F1 p → ∀ s : Tape.Store k,
    maxLen s ≤ M → MaxLe M p s
  | prim _, _, s, hs => hs
  | coin _, h, _, _ => absurd h (by simp [F1, f1B])
  | seq p q, h, s, hs => by
    simp only [F1, f1B, Bool.and_eq_true] at h
    exact ⟨maxLe_of_f1 hM p h.1 s hs, maxLe_of_f1 hM q h.2 _ (maxLen_run_f1 hM p h.1 s hs)⟩
  | ifBlank i p q, h, s, hs => by
    simp only [F1, f1B, Bool.and_eq_true] at h
    simp only [MaxLe]; split_ifs
    · exact maxLe_of_f1 hM p h.1 s hs
    · exact maxLe_of_f1 hM q h.2 s hs
  | ifBit i p q, h, s, hs => by
    simp only [F1, f1B, Bool.and_eq_true] at h
    simp only [MaxLe]; split_ifs
    · exact maxLe_of_f1 hM p h.1 s hs
    · exact maxLe_of_f1 hM q h.2 s hs
  | loop i body, h, s, hs => by
    have hb : F1 body := h
    have hiter : ∀ j, maxLen ((roundStep i body)^[j] s) ≤ M := by
      intro j
      induction j with
      | zero => exact hs
      | succ j ih =>
        rw [Function.iterate_succ_apply', roundStep]
        exact maxLen_run_f1 hM body hb _ ((maxLen_tailAt i _).trans ih)
    exact fun j _ => ⟨hiter j, maxLe_of_f1 hM body hb _ ((maxLen_tailAt i _).trans (hiter j))⟩

/-! ### Charged time -/

/-- A loop whose rounds are charged at most `R`. -/
theorem cnt_loop_le (M : ℕ) (i : Fin k) (body : Prog k) (s : Tape.Store k) {R : ℕ}
    (hR : ∀ j < (s i).length, cnt M body (tailAt i ((roundStep i body)^[j] s)) ≤ R) :
    cnt M (loop i body) s ≤ 2 + (s i).length * (2 * M + 4 + R) := by
  simp only [cnt]
  split_ifs
  · omega
  · have : ∑ j ∈ Finset.range (s i).length,
        ((2 * M + 3 + cnt M body (tailAt i ((roundStep i body)^[j] s))) + 1) ≤
        ∑ _j ∈ Finset.range (s i).length, (2 * M + 4 + R) :=
      Finset.sum_le_sum fun j hj => by have := hR j (Finset.mem_range.mp hj); omega
    rw [Finset.sum_const, Finset.card_range, smul_eq_mul] at this
    omega

/-- A bound on the charged time of a program without loops (`0` for a loop). -/
def cntU (M : ℕ) : Prog k → ℕ
  | prim p => 2 * (M + p.pad) + 3
  | coin _ => 2 * M + 4
  | seq p q => cntU M p + cntU M q
  | ifBlank _ p q => 1 + max (cntU M p) (cntU M q)
  | ifBit _ p q => 1 + max (cntU M p) (cntU M q)
  | loop _ _ => 0

/-- `p` has no loop. -/
def loopFreeB : Prog k → Bool
  | prim _ | coin _ => true
  | seq p q | ifBlank _ p q | ifBit _ p q => loopFreeB p && loopFreeB q
  | loop _ _ => false

theorem cnt_le_cntU (M : ℕ) : ∀ (p : Prog k), loopFreeB p = true → ∀ s : Tape.Store k,
    cnt M p s ≤ cntU M p
  | prim _, _, _ => le_rfl
  | coin _, _, _ => le_rfl
  | seq p q, h, s => by
    simp only [loopFreeB, Bool.and_eq_true] at h
    exact Nat.add_le_add (cnt_le_cntU M p h.1 s) (cnt_le_cntU M q h.2 _)
  | ifBlank i p q, h, s => by
    simp only [loopFreeB, Bool.and_eq_true] at h
    simp only [cnt, cntU]; split_ifs
    · have := cnt_le_cntU M p h.1 s; omega
    · have := cnt_le_cntU M q h.2 s; omega
  | ifBit i p q, h, s => by
    simp only [loopFreeB, Bool.and_eq_true] at h
    simp only [cnt, cntU]; split_ifs
    · have := cnt_le_cntU M p h.1 s; omega
    · have := cnt_le_cntU M q h.2 s; omega
  | loop _ _, h, _ => absurd h (by simp [loopFreeB])

end SigabaNeo.Circuit.Ops.PortTM

/-! ### The cutting pass -/

namespace SigabaNeo.Circuit.Ops.PortTM

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

/-- `x ∨ y` on one-bit words. -/
def orOp : DigitOp := fun x y _ => (x || y, false)
/-- `x ∧ ¬y` on one-bit words. -/
def andNotOp : DigitOp := fun x y _ => (x && !y, false)
/-- `¬x ∧ ¬y` on one-bit words. -/
def norOp : DigitOp := fun x y _ => (!x && !y, false)

theorem carryOp_one (f : DigitOp) (x : Bool) (ys : List Bool) :
    (carryOp f [x] ys).2 = [(f x (ys.headD false) false).1] := rfl

/-- One round of the cutting pass, the loop counter being tape `17`. -/
def body : Prog 24 :=
  seqs (prim (.pop 18 19))
    [prim (.eq 14 12 16),
     ifBlank 20 (nop 15) (prim (.carry orOp 15 16)),
     prim (.carry addBit 14 13),
     prim (.carry andNotOp 19 15),
     push 21 19,
     prim (.eq 19 8 16),
     prim (.carry norOp 16 15),
     ifBit 16 (prim (.carry addBit 22 13)) (prim (.carry keepOp 22 13)),
     prim (.clear 19),
     prim (.clear 16)]

/-- The flag after `j` rounds: the cut `λ` has been passed. -/
def hit (en : Bool) (lam j : ℕ) : Bool := en && decide (lam < j)

/-- The output bit of round `i`. -/
def outBit (S : List Bool) (en : Bool) (lam i : ℕ) : Bool := S.getD i false && !(en && decide (lam ≤ i))

/-- Round `i` reads a bit before the cut. -/
def valid (S : List Bool) (en : Bool) (lam i : ℕ) : Bool :=
  decide (i < S.length) && !(en && decide (lam ≤ i))

/-- The output bits of the first `j` rounds. -/
def outs (S : List Bool) (en : Bool) (lam j : ℕ) : List Bool := (List.range j).map (outBit S en lam)

/-- The number of the first `j` rounds that read a bit before the cut. -/
def nval (S : List Bool) (en : Bool) (lam j : ℕ) : ℕ := ((List.range j).filter (valid S en lam)).length

/-- The store after `j` rounds. -/
def G (s : Tape.Store 24) (W j : ℕ) : Tape.Store 24 :=
  let en := !(s 20).isEmpty
  let lam := bitsVal (s 12)
  Function.update (Function.update (Function.update (Function.update (Function.update
    (Function.update (Function.update s 14 (Component.bitsBE W j)) 15 [hit en lam j]) 16 [])
    18 ((s 18).drop j)) 19 []) 21 ((s 21 ++ outs (s 18) en lam j).drop j))
    22 (Component.bitsBE W (nval (s 18) en lam j))

theorem bitsBE_mod (W x : ℕ) : Component.bitsBE W (x % 2 ^ W) = Component.bitsBE W x := by
  simp only [Component.bitsBE]
  congr 1
  refine List.map_congr_left fun i hi => ?_
  rw [List.mem_range] at hi
  simp [Nat.testBit_mod_two_pow, hi]

theorem bitsBE_zero (W : ℕ) : Component.bitsBE W 0 = List.replicate W false := by
  induction W with
  | zero => rfl
  | succ W ih => rw [bitsBE_succ, ih, Nat.zero_testBit, List.replicate_succ]

/-- Incrementing the counter. -/
theorem carryOp_add_succ {W : ℕ} {E : List Bool} (hE : E.length = W) (hEv : bitsVal E = 1 % 2 ^ W)
    (j : ℕ) : (carryOp addBit (Component.bitsBE W j) E).2 = Component.bitsBE W (j + 1) := by
  rw [← bitsBE_mod W (j + 1)]
  refine eq_bitsBE (by simp) ?_
  rw [bitsVal_add _ _ (by simp [hE]), bitsVal_bitsBE, hEv, Component.length_bitsBE]
  exact (Nat.add_mod _ _ _).symm

/-- Comparing the counter with the limit. -/
theorem bitsBE_eq_iff {W : ℕ} {LW : List Bool} (hL : LW.length = W) (j : ℕ) :
    Component.bitsBE W j = LW ↔ j % 2 ^ W = bitsVal LW := by
  constructor
  · rintro rfl; rw [bitsVal_bitsBE]
  · intro h
    exact eq_of_bitsVal_eq (by simp [hL]) (by rw [bitsVal_bitsBE, h])

theorem hit_succ (en : Bool) {lam W : ℕ} (hlam : lam < 2 ^ W) (j : ℕ) :
    (hit en lam j || (en && decide (j % 2 ^ W = lam))) = hit en lam (j + 1) := by
  cases en
  · simp [hit]
  · simp only [hit, Bool.true_and]
    by_cases h : lam < j
    · simp [h, show lam < j + 1 by omega]
    · have : (j % 2 ^ W = lam) ↔ lam = j := by
        constructor
        · intro e
          have := Nat.mod_le j (2 ^ W)
          rcases Nat.lt_or_ge j (2 ^ W) with hj | hj
          · rw [Nat.mod_eq_of_lt hj] at e; omega
          · omega
        · rintro rfl; exact Nat.mod_eq_of_lt hlam
      simp only [h, decide_false, Bool.false_or, decide_eq_decide, this]
      omega

theorem outs_succ (S : List Bool) (en : Bool) (lam j : ℕ) :
    outs S en lam (j + 1) = outs S en lam j ++ [outBit S en lam j] := by
  simp [outs, List.range_succ]

theorem nval_succ (S : List Bool) (en : Bool) (lam j : ℕ) :
    nval S en lam (j + 1) = nval S en lam j + (valid S en lam j).toNat := by
  simp only [nval, List.range_succ, List.filter_append, List.length_append]
  cases h : valid S en lam j <;> simp [h]

theorem length_outs (S : List Bool) (en : Bool) (lam j : ℕ) : (outs S en lam j).length = j := by
  simp [outs]

theorem shift_succ (O : List Bool) (S : List Bool) (en : Bool) (lam j : ℕ) :
    (((O ++ outs S en lam j).drop j) ++ [outBit S en lam j]).tail =
      (O ++ outs S en lam (j + 1)).drop (j + 1) := by
  rw [outs_succ, ← List.append_assoc, ← List.drop_append_of_le_length (by simp [length_outs]),
    ← List.tail_drop]

section
variable (s : Tape.Store 24) (W j : ℕ)
@[simp] theorem G_8 : G s W j 8 = s 8 := rfl
@[simp] theorem G_12 : G s W j 12 = s 12 := rfl
@[simp] theorem G_13 : G s W j 13 = s 13 := rfl
@[simp] theorem G_14 : G s W j 14 = Component.bitsBE W j := rfl
@[simp] theorem G_15 : G s W j 15 = [hit (!(s 20).isEmpty) (bitsVal (s 12)) j] := rfl
@[simp] theorem G_16 : G s W j 16 = [] := rfl
@[simp] theorem G_18 : G s W j 18 = (s 18).drop j := rfl
@[simp] theorem G_19 : G s W j 19 = [] := rfl
@[simp] theorem G_20 : G s W j 20 = s 20 := rfl
@[simp] theorem G_21 : G s W j 21 = (s 21 ++ outs (s 18) (!(s 20).isEmpty) (bitsVal (s 12)) j).drop j := rfl
@[simp] theorem G_22 : G s W j 22 = Component.bitsBE W (nval (s 18) (!(s 20).isEmpty) (bitsVal (s 12)) j) := rfl
end

theorem run_body {s : Tape.Store 24} {W : ℕ} (hL : (s 12).length = W) (hE : (s 13).length = W)
    (hEv : bitsVal (s 13) = 1 % 2 ^ W) (hZ : s 8 = []) (j : ℕ) (w : List Bool) :
    run body (Function.update (G s W j) 17 w) = Function.update (G s W (j + 1)) 17 w := by
  have hlam : bitsVal (s 12) < 2 ^ W := hL ▸ bitsVal_lt _
  have hinc := carryOp_add_succ hE hEv j
  have hsh := shift_succ (s 21) (s 18) (!(s 20).isEmpty) (bitsVal (s 12)) j
  have hnv := nval_succ (s 18) (!(s 20).isEmpty) (bitsVal (s 12)) j
  have hinc2 := carryOp_add_succ hE hEv (nval (s 18) (!(s 20).isEmpty) (bitsVal (s 12)) j)
  have hD1 : (s 18).drop (j + 1) = ((s 18).drop j).tail := (List.tail_drop).symm
  have hH : (hit true (bitsVal (s 12)) j || decide (Component.bitsBE W j = s 12)) =
      decide (bitsVal (s 12) ≤ j) := by
    have := hit_succ true hlam j
    have e : decide (Component.bitsBE W j = s 12) = decide (j % 2 ^ W = bitsVal (s 12)) :=
      decide_eq_decide.mpr (bitsBE_eq_iff hL j)
    simp only [Bool.true_and] at this
    rw [e, this]; simp [hit, Nat.lt_succ_iff]
  have hhit1 : hit true (bitsVal (s 12)) (j + 1) = decide (bitsVal (s 12) ≤ j) := by
    simp [hit, Nat.lt_succ_iff]
  by_cases h20 : s 20 = []
  · have hen : (!(s 20).isEmpty) = false := by simp [h20]
    rw [hen] at hsh hnv hinc2
    rcases hD : (s 18).drop j with _ | ⟨x, r⟩
    · have hj : (s 18).length ≤ j := List.drop_eq_nil_iff.mp hD
      have ho : outBit (s 18) false (bitsVal (s 12)) j = false := by
        simp [outBit, List.getD_eq_getElem?_getD, hj]
      have hv : valid (s 18) false (bitsVal (s 12)) j = false := by simp [valid, hj]
      rw [ho] at hsh; rw [hv] at hnv
      simp only [body, seqs, run_seq, run_prim, Prim.apply, run_ifBlank, run_ifBit, run_push, run_nop,
        Function.update_self, ne_eq, not_false_eq_true, Function.update_of_ne, G_8, G_12, G_13, G_14,
        G_15, G_18, G_20, G_21, G_22, hZ, hinc, carryOp_one, Fin.reduceEq, ite_true, h20, hD, ite_false]
      funext t
      fin_cases t <;> simp [G, h20, hD, hD1, hinc, hinc2, hit, carryOp_keepOp, carryOp_one, norOp, andNotOp, orOp,
        hsh, hnv]
    · have hj : j < (s 18).length := by
        by_contra h; rw [List.drop_eq_nil_iff.mpr (by omega)] at hD; simp at hD
      have hx : (s 18)[j]? = some x := by rw [← List.head?_drop, hD]; rfl
      have ho : outBit (s 18) false (bitsVal (s 12)) j = x := by
        simp [outBit, List.getD_eq_getElem?_getD, hx]
      have hv : valid (s 18) false (bitsVal (s 12)) j = true := by simp [valid, hj]
      rw [ho] at hsh; rw [hv] at hnv
      simp only [body, seqs, run_seq, run_prim, Prim.apply, run_ifBlank, run_ifBit, run_push, run_nop,
        Function.update_self, ne_eq, not_false_eq_true, Function.update_of_ne, G_8, G_12, G_13, G_14,
        G_15, G_18, G_20, G_21, G_22, hZ, hinc, carryOp_one, Fin.reduceEq, ite_true, h20, hD, ite_false]
      funext t
      fin_cases t <;> simp [G, h20, hD, hD1, hinc, hinc2, hit, carryOp_keepOp, carryOp_one, norOp, andNotOp, orOp,
        hsh, hnv]
  · have hen : (!(s 20).isEmpty) = true := by simp [h20]
    rw [hen] at hsh hnv hinc2
    rcases hD : (s 18).drop j with _ | ⟨x, r⟩
    · have hj : (s 18).length ≤ j := List.drop_eq_nil_iff.mp hD
      have ho : outBit (s 18) true (bitsVal (s 12)) j = false := by
        simp [outBit, List.getD_eq_getElem?_getD, hj]
      have hv : valid (s 18) true (bitsVal (s 12)) j = false := by simp [valid, hj]
      rw [ho] at hsh; rw [hv] at hnv
      simp only [body, seqs, run_seq, run_prim, Prim.apply, run_ifBlank, run_ifBit, run_push, run_nop,
        Function.update_self, ne_eq, not_false_eq_true, Function.update_of_ne, G_8, G_12, G_13, G_14,
        G_15, G_18, G_20, G_21, G_22, hZ, hinc, carryOp_one, Fin.reduceEq, ite_true, h20, hD, ite_false,
        hen, orOp, List.headD_cons, hH]
      funext t
      fin_cases t <;> simp [G, h20, hD, hD1, hinc, hinc2, carryOp_keepOp, carryOp_one, norOp, andNotOp, orOp,
        hsh, hnv, hen, hhit1]
    · have hj : j < (s 18).length := by
        by_contra h; rw [List.drop_eq_nil_iff.mpr (by omega)] at hD; simp at hD
      have hx : (s 18)[j]? = some x := by rw [← List.head?_drop, hD]; rfl
      have ho : outBit (s 18) true (bitsVal (s 12)) j = (x && !decide (bitsVal (s 12) ≤ j)) := by
        simp [outBit, List.getD_eq_getElem?_getD, hx]
      have hv : valid (s 18) true (bitsVal (s 12)) j = !decide (bitsVal (s 12) ≤ j) := by
        simp [valid, hj]
      rw [ho] at hsh; rw [hv] at hnv
      by_cases hjl : bitsVal (s 12) ≤ j
      · simp only [body, seqs, run_seq, run_prim, Prim.apply, run_ifBlank, run_ifBit, run_push, run_nop,
          Function.update_self, ne_eq, not_false_eq_true, Function.update_of_ne, G_8, G_12, G_13, G_14,
          G_15, G_18, G_20, G_21, G_22, hZ, hinc, carryOp_one, Fin.reduceEq, ite_true, h20, hD,
          ite_false, hen, orOp, List.headD_cons, hH, hjl, decide_true]
        simp only [hjl, decide_true, Bool.not_true, Bool.and_false] at hsh hnv
        funext t
        fin_cases t <;> simp [G, h20, hD, hD1, hinc, hinc2, carryOp_keepOp, carryOp_one, norOp,
          andNotOp, orOp, hsh, hnv, hen, hhit1, hjl]
      · simp only [body, seqs, run_seq, run_prim, Prim.apply, run_ifBlank, run_ifBit, run_push, run_nop,
          Function.update_self, ne_eq, not_false_eq_true, Function.update_of_ne, G_8, G_12, G_13, G_14,
          G_15, G_18, G_20, G_21, G_22, hZ, hinc, carryOp_one, Fin.reduceEq, ite_true, h20, hD,
          ite_false, hen, orOp, List.headD_cons, hH, hjl, decide_false]
        simp only [hjl, decide_false, Bool.not_false, Bool.and_true] at hsh hnv
        funext t
        fin_cases t <;> simp [G, h20, hD, hD1, hinc, hinc2, carryOp_keepOp, carryOp_one, norOp,
          andNotOp, orOp, hsh, hnv, hen, hhit1, hjl]

/-- **The cutting pass**: `n` rounds from the store `G s W 0` give `G s W n`. -/
theorem run_loop_body {s : Tape.Store 24} {W : ℕ} (hL : (s 12).length = W)
    (hE : (s 13).length = W) (hEv : bitsVal (s 13) = 1 % 2 ^ W) (hZ : s 8 = []) (w : List Bool) :
    run (loop 17 body) (Function.update (G s W 0) 17 w) =
      Function.update (G s W w.length) 17 [] := by
  have h := run_loop_iter (σ := ℕ) 17 body (G s W) (· + 1) (fun _ => True)
    (fun j w _ => run_body hL hE hEv hZ j w) (fun _ _ => trivial) w 0 trivial
  rw [h]
  congr 2
  clear h
  induction w.length with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih]

theorem wf_body : body.WF := wf_of_wfB rfl
theorem coinFree_body : body.CoinFree := rfl
theorem f1_body : F1 body := rfl
theorem loopFree_body : loopFreeB body = true := rfl
theorem obl_body : body.Obl :=
  .seq (.prim _) (.seq (.prim _) (.seq (.ifBlank _ (.prim _) (.prim _)) (.seq (.prim _)
    (.seq (.prim _) (.seq (.ifBit _ (.prim _) (.prim _) rfl) (.seq (.prim _) (.seq (.prim _)
    (.seq (.ifBit _ (.prim _) (.prim _) rfl) (.seq (.prim _) (.prim _))))))))))

theorem preserves_body {t : Fin 24} (ht : t.val < 12 ∨ t = 13 ∨ t = 17 ∨ t = 20 ∨ t = 23) :
    body.Preserves t := by
  apply preserves_of_preservesB
  fin_cases t <;> simp at ht <;> rfl

theorem cntU_body (M : ℕ) : cntU M body = 22 * M + 36 := by
  simp [cntU, body, seqs, nop, push, sin, Prim.pad]; omega

/-! ### Shared lemmas of the word-port machines -/

theorem length_E (W : ℕ) : (List.replicate W false ++ [true]).tail.length = W := by simp

theorem bitsVal_E (W : ℕ) : bitsVal (List.replicate W false ++ [true]).tail = 1 % 2 ^ W := by
  cases W with
  | zero => rfl
  | succ W =>
    rw [List.replicate_succ, List.cons_append, List.tail_cons, bitsVal_append_one]
    have : bitsVal (List.replicate W false) = 0 := by
      induction W with
      | zero => rfl
      | succ W ih => rw [List.replicate_succ, bitsVal_cons_false, ih]
    rw [this, Nat.mod_eq_of_lt (Nat.one_lt_two_pow (by omega))]; rfl

theorem G_zero {s : Tape.Store 24} {W : ℕ} (h14 : s 14 = List.replicate W false)
    (h15 : s 15 = [false]) (h16 : s 16 = []) (h19 : s 19 = []) (h22 : s 22 = List.replicate W false) :
    Function.update (G s W 0) 17 (s 17) = s := by
  funext t
  fin_cases t <;> simp [G, h14, h15, h16, h19, h22, bitsBE_zero, hit, outs, nval]

theorem take_append_replicate (bs : List Bool) (L : ℕ) :
    (bs ++ List.replicate L false).take L = (List.range L).map (bs.getD · false) := by
  refine List.ext_getElem (by simp) fun i h₁ h₂ => ?_
  simp only [List.getElem_take, List.getElem_map, List.getElem_range, List.getD_eq_getElem?_getD]
  rw [List.getElem_append]
  split_ifs with h
  · simp [h]
  · simp [List.getElem?_eq_none (by omega : bs.length ≤ i)]

theorem length_filter_lt (lam : ℕ) : ∀ n,
    ((List.range n).filter fun i => decide (i < lam)).length = min lam n
  | 0 => by simp
  | n + 1 => by
    rw [List.range_succ, List.filter_append, List.length_append, length_filter_lt lam n]
    by_cases h : n < lam
    · simp [h]; omega
    · simp [h]; omega

theorem outBit_eq_getD (X : List Bool) (en : Bool) (lam i : ℕ) :
    outBit X en lam i = (if en then X.take lam else X).getD i false := by
  cases en
  · simp [outBit]
  · simp only [outBit, Bool.true_and, ite_true, List.getD_eq_getElem?_getD, List.getElem?_take]
    by_cases h : lam ≤ i
    · simp [h, show ¬ i < lam by omega]
    · simp [h, show i < lam by omega]

theorem exactTime_seq' (p q : Prog 24) (t : Tape.Store 24) :
    exactTime (seq p q) t = exactTime p t + exactTime q (run p t) := rfl

/-- The time of a unary conversion, charged at `M`. -/
theorem exactTime_unaryB_le {src dst : Fin 24} (h1 : src ≠ 7) (h2 : src ≠ 8) (h3 : src ≠ dst)
    (h4 : src ≠ 9) (h6 : (7 : Fin 24) ≠ dst) (h8 : (8 : Fin 24) ≠ dst) (h10 : dst ≠ 9)
    (s : Tape.Store 24) (hrem : s 7 = []) (hcnt : s 8 = []) (hdst : s dst = []) (htmp : s 9 = [])
    {M : ℕ} (hM : maxLen s ≤ M) (hv : bitsVal (s src) ≤ M) :
    exactTime (unaryB src 7 8 dst 9) s ≤ 20 * ((s src).length + bitsVal (s src) + 1) * (M + 1) :=
  (exactTime_le_cnt _ s (maxLe_unaryB h1 h2 h3 h4 (by decide) h6 (by decide) h8 (by decide) h10 s
    hrem hcnt hdst htmp hM hv)).trans
    (cnt_unaryB_le h1 h2 h3 h4 (by decide) h6 (by decide) h8 (by decide) h10 s hrem hcnt hdst htmp M)

/-! ### Implementations whose public tapes change on the way -/

/-- A deterministic Component from a coin-free program whose exact time on every admissible input is its
time on the zero inputs, with final words of the same lengths; the machine is that of
`relay component p`. -/
theorem implements_prog' (component : Circuit.Component) (p : Prog k) (hp : p.WF) (hc : p.CoinFree)
    (hT : ∀ ps xs, component.Admissible ps xs →
      exactTime p (component.inputStore k ps xs) = exactTime p (canon component k ps))
    (hL : ∀ ps xs, component.Admissible ps xs →
      SameLens (run p (component.inputStore k ps xs)) (run p (canon component k ps)))
    (hrand : ∀ ps, component.randAt ps = 0)
    (hk : component.params.length + component.outputs.length ≤ k)
    (hrun : ∀ ps xs, component.Admissible ps xs →
      run p (component.inputStore k ps xs) = component.outputStore0 k ps (component.meaning ps xs [])) :
    (toComponent (progM (relay component p))).Implements component fun ps => exactTime (relay component p) (canon component k ps) := by
  refine implements_toComponent _ component _ fun ps xs hx =>
    ⟨PMF.pure (run (relay component p) (component.inputStore k ps xs)), ?_, ?_⟩
  · rw [← exactTime_relay_congr component p (hT ps xs hx) (hL ps xs hx)]
    exact exact_progM _ (wf_relay component hp) (coinFree_relay component hc) _
  · rw [ComponentMachines.law_of_randAt_eq_zero component (hrand ps), PMF.pure_map, PMF.pure_map]
    congr 1
    funext i
    simp only [cut, Function.comp]
    split_ifs with hi
    · exact run_relay_agree component hk p hx.1 _ _ (hrun ps xs hx) i hi
    · rfl

/-- `p` with the public tapes `P`, then `q` with no public tape: the time on every admissible
input is the time on the zero inputs. -/
theorem exactTime_seq_canon (component : Circuit.Component) {p q : Prog k} {P : Finset (Fin k)}
    (hP : ∀ i ∈ P, ParamOrBlank component i.val) (hp : ObP P p) (hq : ObP ∅ q) :
    ∀ ps xs, component.Admissible ps xs →
      exactTime (seq p q) (component.inputStore k ps xs) = exactTime (seq p q) (canon component k ps) := by
  intro ps xs hx
  obtain ⟨e₁, a₁⟩ := hp.agree (agree_canon component hP hx)
  obtain ⟨e₂, -⟩ := hq.agree (P := ∅) ⟨a₁.1, by simp⟩
  simp only [exactTime, e₁, e₂]

/-- The final words of `seq p q` have the same lengths on every admissible input as on the zero
inputs. -/
theorem sameLens_seq_canon (component : Circuit.Component) {p q : Prog k} {P : Finset (Fin k)}
    (hP : ∀ i ∈ P, ParamOrBlank component i.val) (hp : ObP P p) (hq : ObP ∅ q) :
    ∀ ps xs, component.Admissible ps xs →
      SameLens (run (seq p q) (component.inputStore k ps xs)) (run (seq p q) (canon component k ps)) := by
  intro ps xs hx
  obtain ⟨-, a₁⟩ := hp.agree (agree_canon component hP hx)
  obtain ⟨-, a₂⟩ := hq.agree (P := ∅) ⟨a₁.1, by simp⟩
  exact a₂.1

end SigabaNeo.Circuit.Ops.PortTM

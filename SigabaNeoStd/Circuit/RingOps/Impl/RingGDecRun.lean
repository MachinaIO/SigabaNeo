import SigabaNeoStd.Circuit.Ops.RotBlocks
import SigabaNeoStd.Circuit.Ops.Mask

/-!
# The bit-plane program of `GDec` and `GInvT`

A column program on twenty-three tapes for the binary decomposition of ring elements of
`ℤ_{2^K − 1}[X]/(X^N + 1)`, given as `N` coefficients of `K` bits each:

* `0`–`2` the parameters `n`, `N`, `K`; `3` the input word `X`;
* `4`–`6` the unary words `1^n`, `1^N`, `1^K` (`7`–`9` scratch for `unaryB`);
* `10`–`13` loop counters; `14` the skip count `D`; `15` the stream `S`; `16` a coefficient `Wd`;
  `17` the bit `R`; `18` the masked word `Y`; `19` the output `O`; `20` blank; `21`, `22` spare.

`mask` reads `n N` coefficients `x` of `X` and appends to `Y` the canonical representative
`x mod (2^K − 1)` (`mkw`): the coefficient is zeroed when all its bits are set, by a balanced
branch between two digit operations. `elem` then writes, for the first ring element of `Y`, the
`K` bit planes: for `i < K` and `j < N` the word `0^{K−1} b` with `b` bit `i` of coefficient `j`,
read from `Y` shifted by `K − 1 − i` bits. `dropRow` drops the element from `Y`.
-/

namespace SigabaNeo.Circuit.RingOps

open SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.Circuit.Ops.LogicTM SigabaNeo.ComponentMachines.BranchGate Cslib Turing

namespace GDecTM

open RotBlocksTM (rep iterate_snoc)

/-! ### The program -/

/-- A primitive on a blank tape. -/
def skip : Prog 23 := .prim (.clear 20)

/-- Move `K` bits from the front of `b` to the end of `a`. -/
def mvK (a b : Fin 23) : Prog 23 :=
  .seq (.prim (.copy 13 6)) (.loop 13 (.seq (.prim (.snocHead a b)) (.prim (.tail b))))

/-- One coefficient: `Wd :=` the next `K` bits of `X`, zeroed if all set, appended to `Y`. -/
def maskBody : Prog 23 :=
  .seq (mvK 16 3) (.seq (.prim (.eq 16 6 17))
    (.seq (.ifBit 17 (.prim (.carry MaskTM.zeroOp 16 6)) (.prim (.carry MaskTM.keepA 16 6)))
      (.seq (mvK 18 16) (.prim (.clear 17)))))

/-- `N` coefficients. -/
def maskRow : Prog 23 := .seq (.prim (.copy 12 5)) (.loop 12 maskBody)

/-- `n N` coefficients. -/
def mask : Prog 23 := .seq (.prim (.copy 11 4)) (.loop 11 maskRow)

/-- `O := O ++ 0^{K−1} ++ S.take 1`, `S := S.drop K`. -/
def jBody : Prog 23 :=
  .seq (.prim (.copy 13 6)) (.seq (.prim (.tail 13)) (.seq (.loop 13 (.prim (.snoc 19 false)))
    (.seq (.prim (.snocHead 19 15)) (.seq (.prim (.copy 13 6)) (.loop 13 (.prim (.tail 15)))))))

/-- One bit plane: `S := Y.drop |D|`, `N` rounds of `jBody`, then `D := D.tail`. -/
def iBody : Prog 23 :=
  .seq (.prim (.copy 15 18)) (.seq (.prim (.copy 13 14)) (.seq (.loop 13 (.prim (.tail 15)))
    (.seq (.prim (.copy 12 5)) (.seq (.loop 12 jBody) (.seq (.prim (.clear 15))
      (.prim (.tail 14)))))))

/-- The `K` bit planes of the first ring element of `Y`. -/
def elem : Prog 23 :=
  .seq (.prim (.copy 14 6)) (.seq (.prim (.tail 14)) (.seq (.prim (.copy 11 6))
    (.seq (.loop 11 iBody) (.prim (.clear 14)))))

/-- `Y := Y.drop (N K)`. -/
def dropRow : Prog 23 :=
  .seq (.prim (.copy 12 5)) (.loop 12 (.seq (.prim (.copy 13 6)) (.loop 13 (.prim (.tail 18)))))

def eBody : Prog 23 := .seq elem dropRow

/-- The bit planes of the `n` ring elements of `Y`. -/
def out : Prog 23 := .seq (.prim (.copy 10 4)) (.loop 10 eBody)

/-- `|O|` idle rounds. -/
def idle : Prog 23 := .seq (.prim (.copy 10 19)) (.loop 10 skip)

def unary3 : Prog 23 :=
  .seq (unaryB 0 7 8 4 9) (.seq (unaryB 1 7 8 5 9) (unaryB 2 7 8 6 9))

def partA : Prog 23 := .seq unary3 (.seq mask (.seq out idle))

def finB : Prog 23 :=
  line (.copy 0 19) [.clear 1, .clear 2, .clear 4, .clear 5, .clear 6, .clear 19]

def prog : Prog 23 := .seq partA finB

theorem wf : prog.WF := by
  simp [prog, partA, finB, line, unary3, unaryB, unaryBody, mask, maskRow, maskBody, mvK, out,
    eBody, elem, iBody, jBody, dropRow, idle, skip, Prog.WF, Prog.Preserves, Prim.writes]

theorem coinFree : prog.CoinFree := rfl

/-- The tapes whose words are the same for all inputs of the same parameters. -/
def P : Finset (Fin 23) := Finset.univ \ {3, 10, 15, 16, 17, 18, 19}

theorem obp_maskBody : ObP P maskBody := by
  unfold maskBody mvK
  refine .seq (.seq (ObP.prim' (by decide)) (.loop _ (.seq (ObP.prim' (by decide))
    (ObP.prim' (by decide))))) (.seq (ObP.prim' (by decide)) (.seq (.ifBitX 17
      (ObP.prim' (by decide)) (ObP.prim' (by decide))
      (crossOK_of_obl (.prim _) (.prim _) rfl rfl rfl
        (by intro t ht; simp only [P, Finset.mem_sdiff] at ht; simp [Prog.Preserves, Prim.writes]
            ; intro h; subst h; simp at ht)
        (by intro t ht; simp only [P, Finset.mem_sdiff] at ht; simp [Prog.Preserves, Prim.writes]
            ; intro h; subst h; simp at ht)))
      (.seq (.seq (ObP.prim' (by decide)) (.loop _ (.seq (ObP.prim' (by decide))
        (ObP.prim' (by decide))))) (ObP.prim' (by decide)))))

theorem obp_partA : ObP P partA := by
  refine .seq ?_ (.seq (.seq (ObP.prim' (by decide)) (.loop _ (.seq (ObP.prim' (by decide))
    (.loop _ obp_maskBody)))) ?_)
  · unfold unary3 unaryB unaryBody
    obp_tac
  · unfold out eBody elem iBody jBody dropRow idle skip
    obp_tac

theorem obp_finB : ObP ∅ finB := obp_line _ _

/-! ### Stores -/

/-- The words of the twenty-three tapes. -/
structure Rc where
  (a0 a1 a2 x un uN uK t7 t8 t9 cA cB cC cD D S Wd R Y O z T U : List Bool)

def st (r : Rc) : Tape.Store 23 :=
  ofList [r.a0, r.a1, r.a2, r.x, r.un, r.uN, r.uK, r.t7, r.t8, r.t9, r.cA, r.cB, r.cC, r.cD, r.D,
    r.S, r.Wd, r.R, r.Y, r.O, r.z, r.T, r.U]

/-- The store with the parameter words and the input only. -/
def r0 (a0 a1 a2 x : List Bool) : Rc :=
  ⟨a0, a1, a2, x, [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], [], []⟩

theorem st_r0 (a0 a1 a2 x : List Bool) : st (r0 a0 a1 a2 x) = ofList [a0, a1, a2, x] := by
  funext t; fin_cases t <;> rfl

/-! ### Reading and writing the tapes of `st` -/

@[simp] theorem st_0 (r : Rc) : st r 0 = r.a0 := rfl
@[simp] theorem st_1 (r : Rc) : st r 1 = r.a1 := rfl
@[simp] theorem st_2 (r : Rc) : st r 2 = r.a2 := rfl
@[simp] theorem st_3 (r : Rc) : st r 3 = r.x := rfl
@[simp] theorem st_4 (r : Rc) : st r 4 = r.un := rfl
@[simp] theorem st_5 (r : Rc) : st r 5 = r.uN := rfl
@[simp] theorem st_6 (r : Rc) : st r 6 = r.uK := rfl
@[simp] theorem st_7 (r : Rc) : st r 7 = r.t7 := rfl
@[simp] theorem st_8 (r : Rc) : st r 8 = r.t8 := rfl
@[simp] theorem st_9 (r : Rc) : st r 9 = r.t9 := rfl
@[simp] theorem st_10 (r : Rc) : st r 10 = r.cA := rfl
@[simp] theorem st_11 (r : Rc) : st r 11 = r.cB := rfl
@[simp] theorem st_12 (r : Rc) : st r 12 = r.cC := rfl
@[simp] theorem st_13 (r : Rc) : st r 13 = r.cD := rfl
@[simp] theorem st_14 (r : Rc) : st r 14 = r.D := rfl
@[simp] theorem st_15 (r : Rc) : st r 15 = r.S := rfl
@[simp] theorem st_16 (r : Rc) : st r 16 = r.Wd := rfl
@[simp] theorem st_17 (r : Rc) : st r 17 = r.R := rfl
@[simp] theorem st_18 (r : Rc) : st r 18 = r.Y := rfl
@[simp] theorem st_19 (r : Rc) : st r 19 = r.O := rfl
@[simp] theorem st_20 (r : Rc) : st r 20 = r.z := rfl
@[simp] theorem st_21 (r : Rc) : st r 21 = r.T := rfl
@[simp] theorem st_22 (r : Rc) : st r 22 = r.U := rfl

@[simp] theorem upd_0 (r : Rc) (w : List Bool) :
    Function.update (st r) 0 w = st { r with a0 := w } := by
  funext t; fin_cases t <;> rfl
@[simp] theorem upd_1 (r : Rc) (w : List Bool) :
    Function.update (st r) 1 w = st { r with a1 := w } := by
  funext t; fin_cases t <;> rfl
@[simp] theorem upd_2 (r : Rc) (w : List Bool) :
    Function.update (st r) 2 w = st { r with a2 := w } := by
  funext t; fin_cases t <;> rfl
@[simp] theorem upd_3 (r : Rc) (w : List Bool) :
    Function.update (st r) 3 w = st { r with x := w } := by
  funext t; fin_cases t <;> rfl
@[simp] theorem upd_4 (r : Rc) (w : List Bool) :
    Function.update (st r) 4 w = st { r with un := w } := by
  funext t; fin_cases t <;> rfl
@[simp] theorem upd_5 (r : Rc) (w : List Bool) :
    Function.update (st r) 5 w = st { r with uN := w } := by
  funext t; fin_cases t <;> rfl
@[simp] theorem upd_6 (r : Rc) (w : List Bool) :
    Function.update (st r) 6 w = st { r with uK := w } := by
  funext t; fin_cases t <;> rfl
@[simp] theorem upd_7 (r : Rc) (w : List Bool) :
    Function.update (st r) 7 w = st { r with t7 := w } := by
  funext t; fin_cases t <;> rfl
@[simp] theorem upd_8 (r : Rc) (w : List Bool) :
    Function.update (st r) 8 w = st { r with t8 := w } := by
  funext t; fin_cases t <;> rfl
@[simp] theorem upd_9 (r : Rc) (w : List Bool) :
    Function.update (st r) 9 w = st { r with t9 := w } := by
  funext t; fin_cases t <;> rfl
@[simp] theorem upd_10 (r : Rc) (w : List Bool) :
    Function.update (st r) 10 w = st { r with cA := w } := by
  funext t; fin_cases t <;> rfl
@[simp] theorem upd_11 (r : Rc) (w : List Bool) :
    Function.update (st r) 11 w = st { r with cB := w } := by
  funext t; fin_cases t <;> rfl
@[simp] theorem upd_12 (r : Rc) (w : List Bool) :
    Function.update (st r) 12 w = st { r with cC := w } := by
  funext t; fin_cases t <;> rfl
@[simp] theorem upd_13 (r : Rc) (w : List Bool) :
    Function.update (st r) 13 w = st { r with cD := w } := by
  funext t; fin_cases t <;> rfl
@[simp] theorem upd_14 (r : Rc) (w : List Bool) :
    Function.update (st r) 14 w = st { r with D := w } := by
  funext t; fin_cases t <;> rfl
@[simp] theorem upd_15 (r : Rc) (w : List Bool) :
    Function.update (st r) 15 w = st { r with S := w } := by
  funext t; fin_cases t <;> rfl
@[simp] theorem upd_16 (r : Rc) (w : List Bool) :
    Function.update (st r) 16 w = st { r with Wd := w } := by
  funext t; fin_cases t <;> rfl
@[simp] theorem upd_17 (r : Rc) (w : List Bool) :
    Function.update (st r) 17 w = st { r with R := w } := by
  funext t; fin_cases t <;> rfl
@[simp] theorem upd_18 (r : Rc) (w : List Bool) :
    Function.update (st r) 18 w = st { r with Y := w } := by
  funext t; fin_cases t <;> rfl
@[simp] theorem upd_19 (r : Rc) (w : List Bool) :
    Function.update (st r) 19 w = st { r with O := w } := by
  funext t; fin_cases t <;> rfl
@[simp] theorem upd_20 (r : Rc) (w : List Bool) :
    Function.update (st r) 20 w = st { r with z := w } := by
  funext t; fin_cases t <;> rfl
@[simp] theorem upd_21 (r : Rc) (w : List Bool) :
    Function.update (st r) 21 w = st { r with T := w } := by
  funext t; fin_cases t <;> rfl
@[simp] theorem upd_22 (r : Rc) (w : List Bool) :
    Function.update (st r) 22 w = st { r with U := w } := by
  funext t; fin_cases t <;> rfl

/-- The loop of `iter_loop`, through stores `G j`. -/
theorem iter_loop {k : ℕ} (C : Fin k) (body : Prog k) (G : ℕ → Tape.Store k) (X : List Bool)
    (hstep : ∀ j < X.length, ∀ w, run body (Function.update (G j) C w) =
      Function.update (G (j + 1)) C w) :
    ∀ j ≤ X.length, (roundStep C body)^[j] (Function.update (G 0) C X) =
      Function.update (G j) C (X.drop j) := by
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega), roundStep, Tape.tailAt, Function.update_self,
      Function.update_idem, List.tail_drop]
    exact hstep j (by omega) _

theorem run_loopG {k : ℕ} (C : Fin k) (body : Prog k) (G : ℕ → Tape.Store k) (X : List Bool)
    (hstep : ∀ j < X.length, ∀ w, run body (Function.update (G j) C w) =
      Function.update (G (j + 1)) C w) :
    run (.loop C body) (Function.update (G 0) C X) = Function.update (G X.length) C [] := by
  have h := iter_loop C body G X hstep X.length le_rfl
  rw [List.drop_length] at h
  rw [run_loop]
  simp only [Function.update_self]
  exact h

theorem iterate_tail : ∀ (n : ℕ) (l : List Bool), (List.tail)^[n] l = l.drop n
  | 0, l => rfl
  | n + 1, l => by rw [Function.iterate_succ_apply, iterate_tail n, List.drop_tail]

/-- Move `|c|` bits from the front of `b` to the end of `a`. -/
theorem iterate_move : ∀ (n : ℕ) (A B : List Bool),
    (fun p : List Bool × List Bool => (p.1 ++ p.2.take 1, p.2.tail))^[n] (A, B) =
      (A ++ B.take n, B.drop n)
  | 0, A, B => by simp
  | n + 1, A, B => by
    rw [Function.iterate_succ_apply]
    cases B with
    | nil => simp [iterate_move n]
    | cons b B => simp [iterate_move n, List.take_succ_cons]

/-- The move loop on any store. -/
theorem run_mv {c a b : Fin 23} (hca : c ≠ a) (hcb : c ≠ b) (hab : a ≠ b) (s : Tape.Store 23) :
    run (.loop c (.seq (.prim (.snocHead a b)) (.prim (.tail b)))) s =
      Function.update (Function.update (Function.update s a (s a ++ (s b).take (s c).length)) b
        ((s b).drop (s c).length)) c [] := by
  have h := run_loop_iter c (.seq (.prim (.snocHead a b)) (.prim (.tail b)))
    (fun p : List Bool × List Bool => Function.update (Function.update s a p.1) b p.2)
    (fun p => (p.1 ++ p.2.take 1, p.2.tail)) (fun _ => True)
    (fun p w _ => by
      funext t
      simp only [run_seq, run_prim, Prim.apply, Function.update_apply]
      split_ifs <;> simp_all)
    (fun _ _ => trivial) (s c) (s a, s b) trivial
  rw [iterate_move] at h
  have e : Function.update (Function.update (Function.update s a (s a)) b (s b)) c (s c) = s := by
    simp
  rw [e] at h
  exact h

/-! ### Coefficient words -/

/-- The word of the canonical representative of `x` modulo `2^K − 1`. -/
def mkw (K x : ℕ) : List Bool := Component.bitsBE K (x % (2 ^ K - 1))

theorem length_mkw (K x : ℕ) : (mkw K x).length = K := Component.length_bitsBE _ _

theorem bitsBE_ones (K : ℕ) : Component.bitsBE K (2 ^ K - 1) = rep K := by
  unfold Component.bitsBE
  rw [List.map_congr_left (g := fun _ => true) fun i hi => by
    rw [List.mem_range] at hi; simp [Nat.testBit_two_pow_sub_one, hi]]
  simp [rep]

theorem bitsBE_zero' (K : ℕ) : Component.bitsBE K 0 = List.replicate K false := by
  have : (Nat.testBit 0) = fun _ => false := funext Nat.zero_testBit
  simp [Component.bitsBE, this, List.map_const']

theorem testBit_eq_of_bitsBE {K x y : ℕ} (h : Component.bitsBE K x = Component.bitsBE K y) (i : ℕ) (hi : i < K) :
    x.testBit i = y.testBit i := by
  have := congrArg (fun l => l.reverse[i]?) h
  simp only [Component.bitsBE, List.reverse_reverse, List.getElem?_map, List.getElem?_range hi,
    Option.map_some] at this
  exact Option.some.inj this

theorem bitsBE_inj' {K x y : ℕ} (hx : x < 2 ^ K) (hy : y < 2 ^ K)
    (h : Component.bitsBE K x = Component.bitsBE K y) : x = y := by
  refine Nat.eq_of_testBit_eq fun i => ?_
  rcases Nat.lt_or_ge i K with hi | hi
  · exact testBit_eq_of_bitsBE h i hi
  · rw [Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hx (Nat.pow_le_pow_right (by norm_num) hi)),
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hy (Nat.pow_le_pow_right (by norm_num) hi))]

theorem mask_word {K x : ℕ} (hx : x < 2 ^ K) :
    (if decide (Component.bitsBE K x = rep K) = true then List.replicate K false else Component.bitsBE K x) =
      mkw K x := by
  unfold mkw
  have hp : 1 ≤ 2 ^ K := Nat.one_le_two_pow
  by_cases h : x = 2 ^ K - 1
  · subst h
    rw [bitsBE_ones, Nat.mod_self, bitsBE_zero']
    simp
  · have hne : Component.bitsBE K x ≠ rep K := by
      rw [← bitsBE_ones]; intro e; exact h (bitsBE_inj' hx (by omega) e)
    rw [Nat.mod_eq_of_lt (by omega)]
    simp [hne]

/-! ### The mask phase -/

theorem run_mvK_16_3 (r : Rc) :
    run (mvK 16 3) (st r) =
      st { r with Wd := r.Wd ++ r.x.take r.uK.length, x := r.x.drop r.uK.length, cD := [] } := by
  rw [mvK, run_seq, run_prim, Prim.apply, st_6, upd_13, run_mv (by decide) (by decide) (by decide)]
  simp

theorem run_mvK_18_16 (r : Rc) :
    run (mvK 18 16) (st r) =
      st { r with Y := r.Y ++ r.Wd.take r.uK.length, Wd := r.Wd.drop r.uK.length, cD := [] } := by
  rw [mvK, run_seq, run_prim, Prim.apply, st_6, upd_13, run_mv (by decide) (by decide) (by decide)]
  simp

theorem run_maskBody (r : Rc) (K v : ℕ) (rest : List Bool) (hv : v < 2 ^ K)
    (hx : r.x = Component.bitsBE K v ++ rest) (huK : r.uK = rep K) (hWd : r.Wd = []) (hR : r.R = []) :
    run maskBody (st r) = st { r with x := rest, Y := r.Y ++ mkw K v, cD := [] } := by
  rw [maskBody, run_seq, run_mvK_16_3, run_seq, run_prim, Prim.apply, st_16, st_6, upd_17,
    run_seq, run_ifBit, st_17]
  simp only [hx, hWd, huK, List.nil_append, List.length_replicate,
    List.take_left' (Component.length_bitsBE K v),
    List.drop_left' (Component.length_bitsBE K v), hd, List.headD_cons]
  rw [← mask_word hv]
  split_ifs with hb <;>
  · rw [run_prim, Prim.apply, st_16, st_6, upd_16, run_seq, run_mvK_18_16, run_prim,
      Prim.apply, upd_17]
    simp [MaskTM.carryOp_zeroOp, MaskTM.carryOp_keepA, hR, hWd, List.take_of_length_le,
      List.drop_eq_nil_of_le, Component.length_bitsBE]

theorem run_maskRow (r : Rc) (K : ℕ) (ys : List ℕ) (rest : List Bool)
    (hys : ys.length = r.uN.length) (hv : ∀ v ∈ ys, v < 2 ^ K)
    (hx : r.x = ys.flatMap (Component.bitsBE K) ++ rest) (huK : r.uK = rep K) (hWd : r.Wd = [])
    (hR : r.R = []) (hcD : r.cD = []) :
    run maskRow (st r) = st { r with x := rest, Y := r.Y ++ ys.flatMap (mkw K), cC := [] } := by
  let G : ℕ → Tape.Store 23 := fun j =>
    st { r with x := (ys.drop j).flatMap (Component.bitsBE K) ++ rest,
                Y := r.Y ++ (ys.take j).flatMap (mkw K), cC := [] }
  have e0 : st { r with cC := r.uN } = Function.update (G 0) 12 r.uN := by
    simp only [G, upd_12, List.drop_zero, List.take_zero, List.flatMap_nil, List.append_nil, ← hx]
  rw [maskRow, run_seq, run_prim, Prim.apply, st_5, upd_12, e0, run_loopG 12 maskBody G r.uN]
  · simp only [G, upd_12, ← hys, List.drop_length, List.take_length, List.flatMap_nil,
      List.nil_append]
  · intro j hj w
    simp only [G, upd_12]
    rw [← hys] at hj
    rw [run_maskBody _ K ys[j] ((ys.drop (j + 1)).flatMap (Component.bitsBE K) ++ rest)
      (hv _ (List.getElem_mem hj)) ?_ ?_ ?_ ?_]
    · simp only [hcD, List.take_succ_eq_append_getElem hj, List.flatMap_append,
        List.flatMap_singleton, List.append_assoc]
    · simp only
      rw [List.drop_eq_getElem_cons hj, List.flatMap_cons, List.append_assoc]
    · simpa using huK
    · simpa using hWd
    · simpa using hR

theorem run_mask (r : Rc) (K N : ℕ) (xs : List ℕ) (rest : List Bool)
    (hxs : xs.length = r.un.length * N) (huN : r.uN = rep N) (hv : ∀ v ∈ xs, v < 2 ^ K)
    (hx : r.x = xs.flatMap (Component.bitsBE K) ++ rest) (huK : r.uK = rep K) (hWd : r.Wd = [])
    (hR : r.R = []) (hcD : r.cD = []) (hcC : r.cC = []) :
    run mask (st r) = st { r with x := rest, Y := r.Y ++ xs.flatMap (mkw K), cB := [] } := by
  let G : ℕ → Tape.Store 23 := fun e =>
    st { r with x := (xs.drop (e * N)).flatMap (Component.bitsBE K) ++ rest,
                Y := r.Y ++ (xs.take (e * N)).flatMap (mkw K), cB := [] }
  have e0 : st { r with cB := r.un } = Function.update (G 0) 11 r.un := by
    simp only [G, upd_11, Nat.zero_mul, List.drop_zero, List.take_zero, List.flatMap_nil,
      List.append_nil, ← hx]
  rw [mask, run_seq, run_prim, Prim.apply, st_4, upd_11, e0, run_loopG 11 maskRow G r.un]
  · simp only [G, upd_11, ← hxs, List.drop_length, List.take_length, List.flatMap_nil,
      List.nil_append]
  · intro e he w
    simp only [G, upd_11]
    have hl : ((xs.drop (e * N)).take N).length = N := by
      rw [List.length_take, List.length_drop, hxs]
      have := Nat.mul_le_mul_right N (show e + 1 ≤ r.un.length by omega)
      rw [Nat.succ_mul] at this
      omega
    rw [run_maskRow _ K ((xs.drop (e * N)).take N)
      ((xs.drop ((e + 1) * N)).flatMap (Component.bitsBE K) ++ rest)
      ?_ (fun v hv' => hv v (List.mem_of_mem_drop (List.mem_of_mem_take hv'))) ?_ ?_ ?_ ?_ ?_]
    · simp [Nat.succ_mul, List.take_add, hcC]
    · simp [hl, huN]
    · simp only
      rw [← List.append_assoc, ← List.flatMap_append, Nat.succ_mul, ← List.drop_drop,
        List.take_append_drop]
    · simpa using huK
    · simpa using hWd
    · simpa using hR
    · simpa using hcD

/-! ### The bit planes -/

/-- The words `0^{K−1} b` for the bits `b` of `S0` at `0, K, …, (N − 1) K`. -/
def plane (K N : ℕ) (S0 : List Bool) : List Bool :=
  (List.range N).flatMap fun j => List.replicate (K - 1) false ++ (S0.drop (j * K)).take 1

/-- The `K` planes of a ring element, plane `i` read from `Y` shifted by `K − 1 − i` bits. -/
def planes (K N : ℕ) (Y : List Bool) : List Bool :=
  (List.range K).flatMap fun i => plane K N (Y.drop (K - 1 - i))

/-- The planes of `n` ring elements. -/
def allPlanes (n N K : ℕ) (Y : List Bool) : List Bool :=
  (List.range n).flatMap fun e => planes K N (Y.drop (e * (N * K)))

theorem run_jBody (r : Rc) :
    run jBody (st r) = st { r with O := r.O ++ List.replicate (r.uK.length - 1) false ++ r.S.take 1,
                                   S := r.S.drop r.uK.length, cD := [] } := by
  rw [jBody, run_seq, run_prim, Prim.apply, st_6, upd_13, run_seq, run_prim, Prim.apply, st_13,
    upd_13, run_seq, run_loop_one 13 19 _ (fun l => l ++ [false]) (by decide) (fun s => rfl)]
  simp only [st_13, st_19, upd_13, upd_19, iterate_snoc]
  rw [run_seq, run_prim, Prim.apply, st_19, st_15, upd_19, run_seq, run_prim, Prim.apply, st_6,
    upd_13, run_loop_one 13 15 _ List.tail (by decide) (fun s => rfl)]
  simp only [st_13, st_15, upd_13, upd_15, iterate_tail]
  simp

theorem plane_succ (K N : ℕ) (S0 : List Bool) :
    plane K (N + 1) S0 = plane K N S0 ++ (List.replicate (K - 1) false ++ (S0.drop (N * K)).take 1) := by
  simp [plane, List.range_succ, List.flatMap_append]

theorem run_jLoop (r : Rc) (K : ℕ) (huK : r.uK = rep K) (hcD : r.cD = []) :
    run (.loop 12 jBody) (st r) =
      st { r with O := r.O ++ plane K r.cC.length r.S, S := r.S.drop (r.cC.length * K),
                  cC := [] } := by
  let G : ℕ → Tape.Store 23 := fun j =>
    st { r with O := r.O ++ plane K j r.S, S := r.S.drop (j * K), cC := [] }
  have e0 : st r = Function.update (G 0) 12 r.cC := by
    simp only [G, upd_12, plane, List.range_zero, List.flatMap_nil, List.append_nil, Nat.zero_mul,
      List.drop_zero]
  rw [e0, run_loopG 12 jBody G r.cC]
  · simp only [G, upd_12]
  · intro j _ w
    simp only [G, upd_12]
    rw [run_jBody]
    simp only [plane_succ, huK, hcD, List.length_replicate, List.drop_drop, List.append_assoc,
      Nat.succ_mul, Nat.add_comm K (j * K)]

theorem run_iBody (r : Rc) (K N : ℕ) (huK : r.uK = rep K) (huN : r.uN = rep N) :
    run iBody (st r) = st { r with O := r.O ++ plane K N (r.Y.drop r.D.length), S := [], cD := [],
                                   cC := [], D := r.D.tail } := by
  rw [iBody, run_seq, run_prim, Prim.apply, st_18, upd_15, run_seq, run_prim, Prim.apply, st_14,
    upd_13, run_seq, run_loop_one 13 15 _ List.tail (by decide) (fun s => rfl)]
  simp only [st_13, st_15, upd_13, upd_15, iterate_tail]
  rw [run_seq, run_prim, Prim.apply, st_5, upd_12, run_seq, run_jLoop _ K ?_ ?_]
  · rw [run_seq, run_prim (.clear 15), Prim.apply, upd_15, run_prim, Prim.apply, st_14, upd_14]
    simp [huN]
  · simpa using huK
  · rfl

theorem run_elem (r : Rc) (K N : ℕ) (huK : r.uK = rep K) (huN : r.uN = rep N) (hS : r.S = [])
    (hcD : r.cD = []) (hcC : r.cC = []) :
    run elem (st r) = st { r with O := r.O ++ planes K N r.Y, cB := [], D := [] } := by
  rw [elem, run_seq, run_prim, Prim.apply, st_6, upd_14, run_seq, run_prim, Prim.apply, st_14,
    upd_14, run_seq, run_prim, Prim.apply, st_6, upd_11, run_seq]
  let G : ℕ → Tape.Store 23 := fun i =>
    st { r with D := rep (K - 1 - i),
                O := r.O ++ (List.range i).flatMap (fun i' => plane K N (r.Y.drop (K - 1 - i'))),
                cB := [] }
  have e0 : st { { { r with D := r.uK } with D := { r with D := r.uK }.uK.tail } with
      cB := { { r with D := r.uK } with D := { r with D := r.uK }.uK.tail }.uK } =
      Function.update (G 0) 11 r.uK := by
    simp only [G, upd_11, huK, List.range_zero, List.flatMap_nil, List.append_nil, Nat.sub_zero,
      rep, List.tail_replicate]
  rw [e0, run_loopG 11 iBody G r.uK]
  · simp only [G, upd_11, huK, List.length_replicate, Nat.sub_self, Nat.zero_sub, rep,
      List.replicate_zero, run_prim, Prim.apply, upd_14, planes]
  · intro i hi w
    rw [huK, List.length_replicate] at hi
    simp only [G, upd_11]
    rw [run_iBody _ K N ?_ ?_]
    · simp only [rep, List.length_replicate, List.tail_replicate, List.range_succ,
        List.flatMap_append, List.flatMap_singleton, List.append_assoc, hS, hcD, hcC, Nat.sub_sub,
        Nat.add_assoc]
    · simpa using huK
    · simpa using huN

theorem run_dropBody (r : Rc) :
    run (.seq (.prim (.copy 13 6)) (.loop 13 (.prim (.tail 18)))) (st r) =
      st { r with Y := r.Y.drop r.uK.length, cD := [] } := by
  rw [run_seq, run_prim, Prim.apply, st_6, upd_13, run_loop_one 13 18 _ List.tail (by decide)
    (fun s => rfl)]
  simp only [st_13, st_18, upd_13, upd_18, iterate_tail]

theorem run_dropRow (r : Rc) (K : ℕ) (huK : r.uK = rep K) (hcD : r.cD = []) :
    run dropRow (st r) = st { r with Y := r.Y.drop (r.uN.length * K), cC := [] } := by
  let G : ℕ → Tape.Store 23 := fun j => st { r with Y := r.Y.drop (j * K), cC := [] }
  have e0 : st { r with cC := r.uN } = Function.update (G 0) 12 r.uN := by
    simp only [G, upd_12, Nat.zero_mul, List.drop_zero]
  rw [dropRow, run_seq, run_prim, Prim.apply, st_5, upd_12, e0, run_loopG 12 _ G r.uN]
  · simp only [G, upd_12]
  · intro j _ w
    simp only [G, upd_12]
    rw [run_dropBody]
    simp only [huK, hcD, rep, List.length_replicate, List.drop_drop, Nat.succ_mul]

theorem run_out (r : Rc) (K N : ℕ) (huK : r.uK = rep K) (huN : r.uN = rep N) (hS : r.S = [])
    (hcD : r.cD = []) (hcC : r.cC = []) (hcB : r.cB = []) (hD : r.D = []) :
    run out (st r) = st { r with Y := r.Y.drop (r.un.length * (N * K)),
                                 O := r.O ++ allPlanes r.un.length N K r.Y, cA := [] } := by
  let G : ℕ → Tape.Store 23 := fun e =>
    st { r with Y := r.Y.drop (e * (N * K)), O := r.O ++ allPlanes e N K r.Y, cA := [] }
  have e0 : st { r with cA := r.un } = Function.update (G 0) 10 r.un := by
    simp only [G, upd_10, Nat.zero_mul, List.drop_zero, allPlanes, List.range_zero,
      List.flatMap_nil, List.append_nil]
  rw [out, run_seq, run_prim, Prim.apply, st_4, upd_10, e0, run_loopG 10 eBody G r.un]
  · simp only [G, upd_10]
  · intro e _ w
    simp only [G, upd_10]
    rw [eBody, run_seq, run_elem _ K N ?_ ?_ ?_ ?_ ?_, run_dropRow _ K ?_ ?_]
    · simp only [huN, rep, List.length_replicate, List.drop_drop, allPlanes, List.range_succ,
        List.flatMap_append, List.flatMap_singleton, List.append_assoc, hcB, hD, hcC, Nat.succ_mul,
        Nat.add_comm (N * K) (e * (N * K))]
    all_goals simp [huK, huN, hS, hcD, hcC]

theorem run_idle (r : Rc) (hz : r.z = []) : run idle (st r) = st { r with cA := [] } := by
  rw [idle, run_seq, run_prim, Prim.apply, st_19, upd_10,
    run_loop_one 10 20 skip (fun _ => []) (by decide) (fun s => rfl)]
  simp only [st_20, upd_10, upd_20, hz, Function.iterate_fixed (f := fun _ : List Bool => [])
    (x := []) rfl]

/-- The store after the unary words. -/
def r1 (a0 a1 a2 x : List Bool) : Rc :=
  { r0 a0 a1 a2 x with un := rep (bitsVal a0), uN := rep (bitsVal a1), uK := rep (bitsVal a2) }

theorem run_unary3 (a0 a1 a2 x : List Bool) :
    run unary3 (st (r0 a0 a1 a2 x)) = st (r1 a0 a1 a2 x) := by
  rw [unary3, run_seq]
  rw [run_unaryB (src := 0) (rem := 7) (cnt := 8) (dst := 4) (tmp := 9) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    _ rfl rfl rfl rfl, st_0, upd_4, run_seq]
  rw [run_unaryB (src := 1) (rem := 7) (cnt := 8) (dst := 5) (tmp := 9) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    _ rfl rfl rfl rfl, st_1, upd_5]
  rw [run_unaryB (src := 2) (rem := 7) (cnt := 8) (dst := 6) (tmp := 9) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    _ rfl rfl rfl rfl, st_2, upd_6]
  rfl

theorem run_finB (r : Rc) (hx : r.x = []) (h7 : r.t7 = []) (h8 : r.t8 = []) (h9 : r.t9 = [])
    (hA : r.cA = []) (hB : r.cB = []) (hC : r.cC = []) (hD' : r.cD = []) (hD : r.D = [])
    (hS : r.S = []) (hW : r.Wd = []) (hR : r.R = []) (hY : r.Y = []) (hz : r.z = [])
    (hT : r.T = []) (hU : r.U = []) :
    run finB (st r) = ofList [r.O] := by
  funext t
  fin_cases t <;> simp [finB, line, run_prim, Prim.apply, st, hx, h7, h8, h9, hA, hB, hC, hD', hD,
    hS, hW, hR, hY, hz, hT, hU]

theorem run_prog (a0 a1 a2 : List Bool) (xs : List ℕ) (hxs : xs.length = bitsVal a0 * bitsVal a1)
    (hv : ∀ v ∈ xs, v < 2 ^ bitsVal a2) :
    run prog (st (r0 a0 a1 a2 (xs.flatMap (Component.bitsBE (bitsVal a2))))) =
      ofList [allPlanes (bitsVal a0) (bitsVal a1) (bitsVal a2)
        (xs.flatMap (mkw (bitsVal a2)))] := by
  have hY : (xs.flatMap (mkw (bitsVal a2))).length = bitsVal a0 * (bitsVal a1 * bitsVal a2) := by
    simp [List.length_flatMap, length_mkw, hxs, List.sum_replicate, Nat.mul_assoc]
  rw [prog, run_seq, partA, run_seq, run_unary3, run_seq,
    run_mask _ (bitsVal a2) (bitsVal a1) xs [] ?_ ?_ hv ?_ ?_ ?_ ?_ ?_ ?_, run_seq,
    run_out _ (bitsVal a2) (bitsVal a1) ?_ ?_ ?_ ?_ ?_ ?_ ?_, run_idle _ ?_, run_finB]
  all_goals simp [r1, r0, hxs, hY]

/-! ### Reading the bits -/

theorem drop_flatMap_const (f : ℕ → List Bool) (K : ℕ) (hf : ∀ x, (f x).length = K) :
    ∀ (xs : List ℕ) (c : ℕ), (xs.flatMap f).drop (c * K) = (xs.drop c).flatMap f
  | [], c => by simp
  | a :: xs, 0 => by simp
  | a :: xs, c + 1 => by
    rw [List.drop_succ_cons, ← drop_flatMap_const f K hf xs c, List.flatMap_cons, List.drop_append,
      List.drop_eq_nil_of_le (by rw [hf]; nlinarith), List.nil_append, hf,
      show (c + 1) * K - K = c * K by rw [Nat.add_mul, Nat.one_mul, Nat.add_sub_cancel]]

theorem take1_bitsBE (K v i : ℕ) (hi : i < K) :
    ((Component.bitsBE K v).drop (K - 1 - i)).take 1 = [v.testBit i] := by
  rw [List.drop_eq_getElem_cons (by rw [Component.length_bitsBE]; omega)]
  simp only [List.take_succ_cons, List.take_zero, List.cons.injEq, and_true]
  simp only [Component.bitsBE, List.getElem_reverse, List.getElem_map, List.getElem_range,
    List.length_map, List.length_range]
  congr 1
  omega

theorem read_bit (K : ℕ) (xs : List ℕ) (c i : ℕ) (hc : c < xs.length) (hi : i < K) :
    ((xs.flatMap (mkw K)).drop (c * K + (K - 1 - i))).take 1 = [(xs[c] % (2 ^ K - 1)).testBit i] := by
  rw [← List.drop_drop, drop_flatMap_const _ K (length_mkw K) xs c, List.drop_eq_getElem_cons hc,
    List.flatMap_cons, List.drop_append_of_le_length (by rw [length_mkw]; omega),
    List.take_append_of_le_length (by rw [List.length_drop, length_mkw]; omega)]
  exact take1_bitsBE K _ i hi

/-- The bit words of the digits: for `e < n`, `i < K`, `j < N`, `0^{K−1} b` with `b` bit `i` of
coefficient `e N + j` modulo `2^K − 1`. -/
def digitsW (n N K : ℕ) (xs : List ℕ) : List Bool :=
  (List.range n).flatMap fun e => (List.range K).flatMap fun i => (List.range N).flatMap fun j =>
    List.replicate (K - 1) false ++ [((xs.getD (e * N + j) 0) % (2 ^ K - 1)).testBit i]

theorem allPlanes_eq (n N K : ℕ) (xs : List ℕ) (hxs : xs.length = n * N) :
    allPlanes n N K (xs.flatMap (mkw K)) = digitsW n N K xs := by
  unfold allPlanes digitsW planes plane
  refine List.flatMap_congr fun e he => List.flatMap_congr fun i hi => List.flatMap_congr
    fun j hj => ?_
  rw [List.mem_range] at he hi hj
  have hc : e * N + j < xs.length := by
    rw [hxs]
    have := Nat.mul_le_mul_right N (show e + 1 ≤ n by omega)
    rw [Nat.succ_mul] at this
    omega
  rw [List.drop_drop, List.drop_drop,
    show e * (N * K) + (K - 1 - i + j * K) = (e * N + j) * K + (K - 1 - i) by
      rw [Nat.add_mul, Nat.mul_assoc]; omega,
    read_bit K xs _ i hc hi, List.getD_eq_getElem _ _ hc]

end GDecTM

end SigabaNeo.Circuit.RingOps

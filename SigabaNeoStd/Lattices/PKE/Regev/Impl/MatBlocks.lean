import SigabaNeoStd.Lattices.PKE.Regev.Component
import SigabaNeoStd.Circuit.Ops.Basic
import SigabaNeoStd.Machines.ComponentMachine.Unary

/-!
# Blocks for the matrix machines

Tape programs shared by the machines of `MatVec` and `TMatVec`, parametric in their tapes:

* `swapB C W q a f`: for `w = |W|`, exchange the register `a` (`w` bits) with the first `w` bits of
  the queue `q`: `a := q.take w`, `q := q.drop w ++ a` (`run_swapB`).
* `loadB C W S x`: `S := x.take w` and rotate `x` by `w` bits (`run_loadB`).
* `hornerB C W P S x`: `P := (x.take w) · S mod 2^w` by Horner's rule over the first `w` bits of
  `x`, and rotate `x` by `w` bits (`run_hornerB`).

Every loop runs over a copy of the unary word `W` on the blank counter `C`; `f` is a blank scratch
tape. All blocks are oblivious: bit branches choose between primitives with the same skeleton.
-/

namespace SigabaNeo.Lattices.PKE.Regev.MatTM

open SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

variable {k : ℕ}

/-! ### Lists -/

/-- Rotation by `j` bits. -/
def rot (j : ℕ) (l : List Bool) : List Bool := l.drop j ++ l.take j

theorem rot_zero (l : List Bool) : rot 0 l = l := by simp [rot]

theorem rot_length (l : List Bool) : rot l.length l = l := by simp [rot]

theorem length_rot (j : ℕ) (l : List Bool) (hj : j ≤ l.length) : (rot j l).length = l.length := by
  simp [rot]; omega

theorem rot_rot {j w : ℕ} {l : List Bool} (h : j + w ≤ l.length) :
    rot w (rot j l) = rot (j + w) l := by
  have hw : w ≤ (l.drop j).length := by simp; omega
  simp only [rot, List.drop_append_of_le_length hw, List.take_append_of_le_length hw,
    List.drop_drop, List.append_assoc, List.take_add]

theorem take_rot {j w : ℕ} {l : List Bool} (h : j + w ≤ l.length) :
    (rot j l).take w = (l.drop j).take w := by
  have hw : w ≤ (l.drop j).length := by simp; omega
  rw [rot, List.take_append_of_le_length hw]

theorem take_drop_rot {J d w : ℕ} {l : List Bool} (h : J + d + w ≤ l.length) :
    ((rot J l).drop d).take w = (l.drop (J + d)).take w := by
  have hd : d ≤ (l.drop J).length := by simp; omega
  have hw : w ≤ ((l.drop J).drop d).length := by simp; omega
  rw [rot, List.drop_append_of_le_length hd, List.take_append_of_le_length hw, List.drop_drop]

/-- The words of a list of `w`-bit numbers. -/
theorem chunk_flatMap {w : ℕ} : ∀ (V : List ℕ), (∀ x ∈ V, x < 2 ^ w) → ∀ q < V.length,
    bitsVal (((V.flatMap (Component.bitsBE w)).drop (q * w)).take w) = V.getD q 0
  | [], _, q, hq => absurd hq (by simp)
  | v :: V, hV, q, hq => by
    rw [List.flatMap_cons]
    cases q with
    | zero =>
      simp only [zero_mul, List.drop_zero]
      rw [List.take_append_of_le_length (by simp), List.take_of_length_le (by simp),
        bitsVal_bitsBE, Nat.mod_eq_of_lt (hV v (by simp))]
      rfl
    | succ q =>
      rw [Nat.succ_mul, Nat.add_comm, ← List.drop_drop, List.drop_left' (by simp), chunk_flatMap V (fun x hx => hV x (by simp [hx])) q (by simpa using hq)]
      rfl

theorem length_flatMap_bitsBE (w : ℕ) (V : List ℕ) :
    (V.flatMap (Component.bitsBE w)).length = V.length * w := by
  induction V with
  | nil => simp
  | cons v V ih => simp [ih]; ring

theorem sumRange_eq (n : ℕ) (f : ℕ → ℕ) : sumRange n f = ∑ j ∈ Finset.range n, f j := by
  induction n with
  | zero => rfl
  | succ n ih => rw [sumRange, List.range_succ, List.map_append, List.sum_append, ← sumRange, ih,
      Finset.sum_range_succ]; simp

theorem take_succ_hd {l : List Bool} {j : ℕ} (hj : j < l.length) :
    l.take (j + 1) = l.take j ++ [hd (l.drop j)] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some, List.drop_eq_getElem_cons hj]
  rfl

theorem tail_drop_append {l t : List Bool} {j : ℕ} (hj : j < l.length) (b : Bool) :
    (l.drop j ++ t ++ [b]).tail = l.drop (j + 1) ++ (t ++ [b]) := by
  have e : l.drop j = l[j] :: l.drop (j + 1) := List.drop_eq_getElem_cons hj
  rw [e, List.cons_append, List.cons_append, List.tail_cons, List.append_assoc]

theorem hd_drop_append {l t : List Bool} {j : ℕ} (hj : j < l.length) :
    hd (l.drop j ++ t) = hd (l.drop j) := by
  rw [List.drop_eq_getElem_cons hj]
  rfl

/-! ### Loops over stage stores -/

/-- **A loop over stage stores**: if the body maps stage `j` to stage `j + 1` (with any word on the
counter), the loop runs through the stages. -/
theorem iter_loop (C : Fin k) (body : Prog k) (G : ℕ → Tape.Store k) (X : List Bool)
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

theorem run_loop_G (C : Fin k) (body : Prog k) (G : ℕ → Tape.Store k) (X : List Bool)
    (hstep : ∀ j < X.length, ∀ w, run body (Function.update (G j) C w) =
      Function.update (G (j + 1)) C w) :
    run (.loop C body) (Function.update (G 0) C X) = Function.update (G X.length) C [] := by
  rw [run_loop_roundStep, Function.update_self, iter_loop C body G X hstep _ le_rfl,
    List.drop_length]

/-- `C := W`, then loop over `C`. -/
def cloop (C W : Fin k) (body : Prog k) : Prog k := .seq (.prim (.copy C W)) (.loop C body)

/-- **A loop over a copy of `W`.** -/
theorem run_cloop (C W : Fin k) (body : Prog k) (G : ℕ → Tape.Store k) (s : Tape.Store k)
    (hG0 : G 0 = s)
    (hCG : (G (s W).length) C = [])
    (hstep : ∀ j < (s W).length, ∀ w, run body (Function.update (G j) C w) =
      Function.update (G (j + 1)) C w) :
    run (cloop C W body) s = G (s W).length := by
  have := run_loop_G C body G (s W) hstep
  rw [hG0] at this
  simp only [cloop, run_seq, run_copy]
  rw [this, ← hCG, Function.update_eq_self]

theorem hd_take_one (l : List Bool) : hd (l.take 1) = hd l := by cases l <;> rfl

/-! ### Swapping a register with the head of a queue -/

/-- One round: `q := q.tail ++ [hd a]`, `a := a.tail ++ [hd q]`. -/
def swapStep (q a f : Fin k) : Prog k :=
  .seq (takeHead f q) (.seq (push q a) (.seq (push a f) (.prim (.clear f))))

theorem run_swapStep {q a f : Fin k} (hqa : q ≠ a) (hqf : q ≠ f) (haf : a ≠ f)
    (s : Tape.Store k) :
    run (swapStep q a f) s = Function.update (Function.update (Function.update s
      q ((s q ++ [hd (s a)]).tail)) a ((s a ++ [hd (s q)]).tail)) f [] := by
  simp only [swapStep, run_seq, run_takeHead, run_push, run_clear]
  funext t
  simp only [Function.update_apply]
  split_ifs <;> simp_all

/-- `a := q.take w`, `q := q.drop w ++ a`, for `w = |W|`. -/
def swapB (C W q a f : Fin k) : Prog k := cloop C W (swapStep q a f)

theorem run_swapB {C W q a f : Fin k} (hCq : C ≠ q) (hCa : C ≠ a) (hCf : C ≠ f)
    (hqa : q ≠ a) (hqf : q ≠ f) (haf : a ≠ f)
    (s : Tape.Store k) (hC : s C = []) (hf : s f = []) (ha : (s a).length = (s W).length)
    (hq : (s W).length ≤ (s q).length) :
    run (swapB C W q a f) s = Function.update (Function.update s
      q ((s q).drop (s W).length ++ s a)) a ((s q).take (s W).length) := by
  let G : ℕ → Tape.Store k := fun j => Function.update (Function.update s
    q ((s q).drop j ++ (s a).take j)) a ((s a).drop j ++ (s q).take j)
  have hGw : G (s W).length = Function.update (Function.update s
      q ((s q).drop (s W).length ++ s a)) a ((s q).take (s W).length) := by
    simp only [G, ← ha, List.take_length, List.drop_length, List.nil_append]
  rw [← hGw]
  refine run_cloop C W _ G s (by simp [G]) (by simp [G, hCq, hCa, hC]) fun j hj w => ?_
  rw [run_swapStep hqa hqf haf]
  have e1 : (Function.update (G j) C w) q = (s q).drop j ++ (s a).take j := by
    simp [G, hCq.symm, hqa]
  have e2 : (Function.update (G j) C w) a = (s a).drop j ++ (s q).take j := by
    simp [G, hCa.symm]
  rw [e1, e2, hd_drop_append (by omega), hd_drop_append (by omega), tail_drop_append (by omega),
    tail_drop_append (by omega), ← take_succ_hd (by omega), ← take_succ_hd (by omega)]
  funext t
  simp only [G, Function.update_apply]
  split_ifs <;> simp_all

/-! ### Loading a word from a rotating queue -/

/-- One round: `S := S.tail ++ [hd x]`, rotate `x` by one bit. -/
def loadStep (S x : Fin k) : Prog k := .seq (push S x) (push x x)

/-- `S := x.take w` and rotate `x` by `w = |W|` bits. -/
def loadB (C W S x : Fin k) : Prog k := cloop C W (loadStep S x)

theorem run_loadB {C W S x : Fin k} (hCS : C ≠ S) (hCx : C ≠ x) (hSx : S ≠ x)
    (s : Tape.Store k) (hC : s C = []) (hS : (s S).length = (s W).length)
    (hx : (s W).length ≤ (s x).length) :
    run (loadB C W S x) s = Function.update (Function.update s
      S ((s x).take (s W).length)) x (rot (s W).length (s x)) := by
  let G : ℕ → Tape.Store k := fun j => Function.update (Function.update s
    S ((s S).drop j ++ (s x).take j)) x (rot j (s x))
  have hGw : G (s W).length = Function.update (Function.update s
      S ((s x).take (s W).length)) x (rot (s W).length (s x)) := by
    simp only [G, ← hS, List.drop_length, List.nil_append]
  rw [← hGw]
  refine run_cloop C W _ G s (by simp [G, rot_zero]) (by simp [G, hCS, hCx, hC]) fun j hj w => ?_
  simp only [loadStep, run_seq, run_push]
  have e1 : (Function.update (G j) C w) S = (s S).drop j ++ (s x).take j := by
    simp [G, hCS.symm, hSx]
  have e2 : (Function.update (G j) C w) x = rot j (s x) := by
    simp [G, hCx.symm]
  have e3 : hd (rot j (s x)) = hd ((s x).drop j) := hd_drop_append (by omega)
  rw [Function.update_of_ne hSx.symm, e1, e2, e3, tail_drop_append (by omega),
    ← take_succ_hd (by omega), rot, tail_drop_append (by omega), ← take_succ_hd (by omega)]
  funext t
  simp only [G, rot, Function.update_apply]
  split_ifs <;> simp_all

/-! ### Products by Horner's rule -/

/-- One round: `P := 2 P + hd x · S mod 2^|P|`, rotate `x` by one bit. -/
def hornerStep (P S x : Fin k) : Prog k :=
  .seq (add P P) (.seq (.ifBit x (add P S) (.prim (.carry keepOp P S))) (push x x))

theorem run_hornerStep {P S x : Fin k} (hPS : P ≠ S) (hPx : P ≠ x) {w : ℕ}
    (s : Tape.Store k) (hP : (s P).length = w) (hS : (s S).length = w) :
    run (hornerStep P S x) s = Function.update (Function.update s
      P (Component.bitsBE w ((2 * bitsVal (s P) + (hd (s x)).toNat * bitsVal (s S)) % 2 ^ w)))
      x ((s x ++ [hd (s x)]).tail) := by
  have hl1 : (carryOp addBit (s P) (s P)).2.length = w := by simp [hP]
  have hv1 : bitsVal (carryOp addBit (s P) (s P)).2 = (2 * bitsVal (s P)) % 2 ^ w := by
    rw [bitsVal_add _ _ rfl, hP, two_mul]
  simp only [hornerStep, run_seq, run_ifBit, run_push, run_prim, Prim.apply]
  have hx1 : Function.update s P (carryOp addBit (s P) (s P)).2 x = s x := by simp [hPx.symm]
  rw [hx1]
  split_ifs with hb
  · have hl2 : (carryOp addBit (carryOp addBit (s P) (s P)).2 (s S)).2.length = w := by simp [hl1]
    have hv2 : bitsVal (carryOp addBit (carryOp addBit (s P) (s P)).2 (s S)).2 =
        (2 * bitsVal (s P) + (hd (s x)).toNat * bitsVal (s S)) % 2 ^ w := by
      rw [bitsVal_add _ _ (by rw [hl1, hS]), hl1, hv1, hb, Bool.toNat_true, one_mul,
        Nat.mod_add_mod]
    funext t
    simp only [Function.update_apply]
    split_ifs <;> simp_all [eq_bitsBE hl2 hv2]
  · have hv2 : bitsVal (carryOp keepOp (carryOp addBit (s P) (s P)).2 (s S)).2 =
        (2 * bitsVal (s P) + (hd (s x)).toNat * bitsVal (s S)) % 2 ^ w := by
      rw [carryOp_keepOp, hv1, Bool.eq_false_iff.mpr hb, Bool.toNat_false, zero_mul, add_zero]
    have hl2 : (carryOp keepOp (carryOp addBit (s P) (s P)).2 (s S)).2.length = w := by
      simp [hl1]
    funext t
    simp only [Function.update_apply]
    split_ifs <;> simp_all [eq_bitsBE hl2 hv2]

/-- `P := (x.take w) · S mod 2^w` and rotate `x` by `w = |W|` bits, from `P = 0`. -/
def hornerB (C W P S x : Fin k) : Prog k := cloop C W (hornerStep P S x)

theorem run_hornerB {C W P S x : Fin k} (hCP : C ≠ P) (hCS : C ≠ S) (hCx : C ≠ x) (hPS : P ≠ S)
    (hPx : P ≠ x) (hSx : S ≠ x)
    (s : Tape.Store k) (hC : s C = []) (hP : s P = Component.bitsBE (s W).length 0)
    (hS : (s S).length = (s W).length) (hx : (s W).length ≤ (s x).length) :
    run (hornerB C W P S x) s = Function.update (Function.update s
      P (Component.bitsBE (s W).length (bitsVal (s S) * bitsVal ((s x).take (s W).length) %
        2 ^ (s W).length))) x (rot (s W).length (s x)) := by
  set w := (s W).length with hw
  let G : ℕ → Tape.Store k := fun j => Function.update (Function.update s
    P (Component.bitsBE w (bitsVal (s S) * bitsVal ((s x).take j) % 2 ^ w))) x (rot j (s x))
  change run (cloop C W (hornerStep P S x)) s = G w
  refine run_cloop C W _ G s (by simp [G, rot_zero, ← hP]) (by simp [G, hCP, hCx, hC])
    fun j hj v => ?_
  rw [run_hornerStep hPS hPx (w := w) _ (by simp [G, hCP.symm, hPx])
    (by simp [G, hCS.symm, hPS.symm, hSx, hS])]
  have e1 : (Function.update (G j) C v) P =
      Component.bitsBE w (bitsVal (s S) * bitsVal ((s x).take j) % 2 ^ w) := by simp [G, hCP.symm, hPx]
  have e2 : (Function.update (G j) C v) x = rot j (s x) := by simp [G, hCx.symm]
  have e3 : (Function.update (G j) C v) S = s S := by simp [G, hCS.symm, hPS.symm, hSx]
  have e4 : hd (rot j (s x)) = hd ((s x).drop j) := hd_drop_append (by omega)
  rw [e1, e2, e3, e4, bitsVal_bitsBE, Nat.mod_mod, horner_step, ← bitsVal_take_succ (by omega),
    rot, tail_drop_append (by omega), ← take_succ_hd (by omega)]
  funext t
  simp only [G, rot, Function.update_apply]
  split_ifs <;> simp_all

/-! ### Counting steps -/

/-- A loop whose rounds all cost `R` on the stores of an invariant `Q`. -/
theorem cnt_loop_eq (M : ℕ) (i : Fin k) (body : Prog k) (Q : Tape.Store k → Prop) (R : ℕ)
    (hQ : ∀ t, Q t → Q (roundStep i body t)) (hR : ∀ t, Q t → cnt M body (tailAt i t) = R)
    (s : Tape.Store k) (hs : Q s) :
    cnt M (.loop i body) s = 1 + if s i = [] then 1 else (s i).length * (2 * M + 4 + R) := by
  have hit : ∀ j, Q ((roundStep i body)^[j] s) := by
    intro j
    induction j with
    | zero => exact hs
    | succ j ih => rw [Function.iterate_succ_apply']; exact hQ _ ih
  exact cnt_loop_const M i body s fun j _ => hR _ (hit j)

theorem cnt_cloop_eq (M : ℕ) (C W : Fin k) (body : Prog k) (Q : Tape.Store k → Prop) (R : ℕ)
    (hQ : ∀ t, Q t → Q (roundStep C body t)) (hR : ∀ t, Q t → cnt M body (tailAt C t) = R)
    (s : Tape.Store k) (hs : Q (Function.update s C (s W))) :
    cnt M (cloop C W body) s =
      2 * M + 3 + (1 + if s W = [] then 1 else (s W).length * (2 * M + 4 + R)) := by
  have e : cnt M (cloop C W body) s =
      2 * M + 3 + cnt M (.loop C body) (Function.update s C (s W)) := rfl
  rw [e, cnt_loop_eq M C body Q R hQ hR _ hs, Function.update_self]

/-- A loop over a nonblank copy of `W` whose rounds all cost `R` on the stores of `Q`. -/
theorem cnt_cloop_pos (M : ℕ) (C W : Fin k) (body : Prog k) (Q : Tape.Store k → Prop) (R : ℕ)
    (hQ : ∀ t, Q t → Q (roundStep C body t)) (hR : ∀ t, Q t → cnt M body (tailAt C t) = R)
    (s : Tape.Store k) (hs : Q (Function.update s C (s W))) (hw : 0 < (s W).length) :
    cnt M (cloop C W body) s = 2 * M + 4 + (s W).length * (2 * M + 4 + R) := by
  rw [cnt_cloop_eq M C W body Q R hQ hR s hs,
    ite_eq_right_of_eq_false _ _ (eq_false fun h => by simp [h] at hw)]
  ring

/-- A loop over a nonblank copy of `W` whose rounds all cost `R`. -/
theorem cnt_cloop_const (M : ℕ) (C W : Fin k) (body : Prog k) (R : ℕ)
    (hR : ∀ t, cnt M body t = R) (s : Tape.Store k) (hw : 0 < (s W).length) :
    cnt M (cloop C W body) s = 2 * M + 4 + (s W).length * (2 * M + 4 + R) :=
  cnt_cloop_pos M C W body (fun _ => True) R (fun _ _ => trivial) (fun _ _ => hR _) s trivial hw

theorem cnt_swapStep (M : ℕ) (q a f : Fin k) (t : Tape.Store k) :
    cnt M (swapStep q a f) t = 10 * M + 17 := by
  simp only [swapStep, takeHead, push, sin, cnt, Prim.pad, ite_self]
  ring

theorem cnt_loadStep (M : ℕ) (S x : Fin k) (t : Tape.Store k) :
    cnt M (loadStep S x) t = 4 * M + 8 := by
  simp only [loadStep, push, sin, cnt, Prim.pad, ite_self]
  ring

theorem cnt_hornerStep (M : ℕ) (P S x : Fin k) (t : Tape.Store k) :
    cnt M (hornerStep P S x) t = 6 * M + 11 := by
  simp only [hornerStep, push, sin, add, cnt, Prim.pad, ite_self]
  ring

/-! ### Lower bounds from several tapes -/

theorem MaxGe.max {a b : ℕ} : ∀ {p : Prog k} {s : Tape.Store k}, MaxGe a p s → MaxGe b p s →
    MaxGe (Nat.max a b) p s
  | .prim _, _, ha, hb => Nat.max_le.mpr ⟨ha, hb⟩
  | .coin _, _, ha, hb => Nat.max_le.mpr ⟨ha, hb⟩
  | .seq _ _, _, ha, hb => ⟨MaxGe.max ha.1 hb.1, MaxGe.max ha.2 hb.2⟩
  | .ifBlank i _ _, s, ha, hb => by
    simp only [MaxGe] at ha hb ⊢; split_ifs at ha hb ⊢ <;> exact MaxGe.max ha hb
  | .ifBit i _ _, s, ha, hb => by
    simp only [MaxGe] at ha hb ⊢; split_ifs at ha hb ⊢ <;> exact MaxGe.max ha hb
  | .loop _ _, _, ha, hb => fun j hj =>
    ⟨Nat.max_le.mpr ⟨(ha j hj).1, (hb j hj).1⟩, MaxGe.max (ha j hj).2 (hb j hj).2⟩

/-! ### Templates -/

/-- `U := U ++ 0^(|X| |Y|)`. -/
def tmplB (C₁ C₂ X Y U : Fin k) : Prog k := cloop C₁ X (cloop C₂ Y (.prim (.snoc U false)))

section Tmpl

variable {C₁ C₂ X Y U : Fin k}

theorem snoc_step (hC₂U : C₂ ≠ U) (t : Tape.Store k) (l : ℕ) (v : List Bool) :
    run (.prim (.snoc U false)) (Function.update (Function.update t U
      (t U ++ List.replicate l false)) C₂ v) = Function.update (Function.update t U
      (t U ++ List.replicate (l + 1) false)) C₂ v := by
  funext u
  simp only [run_prim, Prim.apply, Function.update_apply]
  split_ifs <;> simp_all [List.replicate_succ']

theorem run_snocs (hC₂U : C₂ ≠ U) (t : Tape.Store k) (hC : t C₂ = []) :
    run (cloop C₂ Y (.prim (.snoc U false))) t =
      Function.update t U (t U ++ List.replicate (t Y).length false) :=
  run_cloop C₂ Y _ (fun j => Function.update t U (t U ++ List.replicate j false)) t
    (by simp) (by simp [hC₂U, hC]) fun j _ v => snoc_step hC₂U t j v

theorem run_tmplB (h1 : C₁ ≠ C₂) (h2 : C₁ ≠ Y) (h3 : C₁ ≠ U) (h4 : C₂ ≠ U) (h5 : Y ≠ U)
    (s : Tape.Store k) (hC₁ : s C₁ = []) (hC₂ : s C₂ = []) :
    run (tmplB C₁ C₂ X Y U) s =
      Function.update s U (s U ++ List.replicate ((s X).length * (s Y).length) false) := by
  refine run_cloop C₁ X _ (fun j => Function.update s U (s U ++ List.replicate
    (j * (s Y).length) false)) s (by simp) (by simp [h3, hC₁]) fun j _ v => ?_
  rw [run_snocs h4 _ (by simp [h1.symm, h4, hC₂])]
  have eY : (Function.update (Function.update s U (s U ++ List.replicate (j * (s Y).length) false))
      C₁ v) Y = s Y := by simp [h2.symm, h5]
  have eU : (Function.update (Function.update s U (s U ++ List.replicate (j * (s Y).length) false))
      C₁ v) U = s U ++ List.replicate (j * (s Y).length) false := by simp [h3.symm]
  rw [eY, eU, List.append_assoc, ← List.replicate_add, ← Nat.succ_mul]
  funext u
  simp only [Function.update_apply]
  split_ifs <;> simp_all

theorem maxLe_tmplB (h1 : C₁ ≠ C₂) (h2 : C₁ ≠ Y) (h3 : C₁ ≠ U) (h4 : C₂ ≠ U) (h5 : Y ≠ U)
    (s : Tape.Store k) (hC₂ : s C₂ = []) {M : ℕ}
    (hs : maxLen s ≤ M) (hU : (s U).length + (s X).length * (s Y).length ≤ M) :
    MaxLe M (tmplB C₁ C₂ X Y U) s := by
  have hX := length_le_maxLen s X
  have hY := length_le_maxLen s Y
  let G : ℕ → Tape.Store k := fun j => Function.update s U (s U ++ List.replicate
    (j * (s Y).length) false)
  have hstep : ∀ j < (s X).length, ∀ v, run (cloop C₂ Y (.prim (.snoc U false)))
      (Function.update (G j) C₁ v) = Function.update (G (j + 1)) C₁ v := by
    intro j _ v
    rw [run_snocs h4 _ (by simp [G, h1.symm, h4, hC₂])]
    have eY : (Function.update (G j) C₁ v) Y = s Y := by simp [G, h2.symm, h5]
    have eU : (Function.update (G j) C₁ v) U = s U ++ List.replicate (j * (s Y).length) false := by
      simp [G, h3.symm]
    rw [eY, eU, List.append_assoc, ← List.replicate_add, ← Nat.succ_mul]
    funext u
    simp only [G, Function.update_apply]
    split_ifs <;> simp_all
  refine ⟨hs, fun j hj => ?_⟩
  have hj' : j < (s X).length := by simpa using hj
  have hit := iter_loop C₁ _ G (s X) hstep j hj'.le
  have hG0 : G 0 = s := by simp [G]
  rw [hG0] at hit
  simp only [run_copy] at hit ⊢
  rw [hit]
  have hjY : (j + 1) * (s Y).length ≤ (s X).length * (s Y).length :=
    Nat.mul_le_mul_right _ (by omega)
  have hlen : (s U).length + j * (s Y).length + (s Y).length ≤ M := by
    have : (j + 1) * (s Y).length = j * (s Y).length + (s Y).length := by ring
    omega
  have hGj : maxLen (G j) ≤ M := maxLen_update_le _ _ _ hs (by simp; omega)
  refine ⟨maxLen_update_le _ _ _ hGj (by simp; omega), ?_⟩
  -- the inner loop
  rw [Tape.tailAt, Function.update_self, Function.update_idem]
  set t := Function.update (G j) C₁ ((s X).drop j).tail with ht
  have htY : t Y = s Y := by simp [t, G, h2.symm, h5]
  have htU : t U = s U ++ List.replicate (j * (s Y).length) false := by simp [t, G, h3.symm]
  have htL : maxLen t ≤ M := maxLen_update_le _ _ _ hGj (by simp; omega)
  let H : ℕ → Tape.Store k := fun l => Function.update t U (t U ++ List.replicate l false)
  have hstep' : ∀ l < (t Y).length, ∀ v, run (.prim (.snoc U false))
      (Function.update (H l) C₂ v) = Function.update (H (l + 1)) C₂ v :=
    fun l _ v => snoc_step h4 t l v
  refine ⟨htL, fun l hl => ?_⟩
  have hl' : l < (t Y).length := by simpa using hl
  have hit' := iter_loop C₂ _ H (t Y) hstep' l hl'.le
  have hH0 : H 0 = t := by simp [H]
  rw [hH0] at hit'
  simp only [run_copy] at hit' ⊢
  rw [hit']
  rw [htY] at hl'
  have hHl : maxLen (H l) ≤ M := maxLen_update_le _ _ _ htL (by simp [htU]; omega)
  refine ⟨maxLen_update_le _ _ _ hHl (by simp [htY]; omega), ?_⟩
  show maxLen (Tape.tailAt C₂ (Function.update (H l) C₂ ((t Y).drop l))) ≤ M
  exact (maxLen_tailAt _ _).trans (maxLen_update_le _ _ _ hHl (by simp [htY]; omega))

theorem cnt_tmplB_le (h2 : C₁ ≠ Y) (h5 : Y ≠ U) (h6 : C₂ ≠ Y) (M : ℕ) (s : Tape.Store k) :
    cnt M (tmplB C₁ C₂ X Y U) s ≤
      (4 * M + 9) * (1 + 2 * (s X).length + (s X).length * (s Y).length) := by
  have hin : ∀ t : Tape.Store k, t Y = s Y → cnt M (cloop C₂ Y (.prim (.snoc U false))) t =
      2 * M + 3 + (1 + if s Y = [] then 1 else (s Y).length * (2 * M + 4 + (2 * M + 5))) := by
    intro t ht
    rw [cnt_cloop_eq M C₂ Y _ (fun _ => True) (2 * M + 5) (fun _ _ => trivial)
      (fun _ _ => by simp [cnt, Prim.pad]; ring) t trivial, ht]
  rw [tmplB, cnt_cloop_eq M C₁ X _ (fun t => t Y = s Y) _
    (fun t ht => by
      rw [roundStep, run_eq_of_preserves (cloop C₂ Y (.prim (.snoc U false))) rfl
        (by simp [cloop, Prog.Preserves, Prim.writes, h5, h6, h6.symm])]
      simp [Tape.tailAt, h2.symm, ht])
    (fun t ht => hin _ (by simp [Tape.tailAt, h2.symm, ht])) s (by simp [h2.symm])]
  by_cases hX : s X = []
  · simp [hX]; omega
  by_cases hY : s Y = []
  · simp [hX, hY]; nlinarith
  simp only [hX, hY, ite_false]
  nlinarith

end Tmpl

/-! ### Implementations with an oblivious tail -/

/-- **A program implementing a deterministic Component**, as `implements_prog`, for a program `p₁` whose
time depends on public words, followed by an oblivious program `p₂` that may write the public
tapes (e.g. moving the output to tape `0`). -/
theorem implements_prog_seq (component : Component) (p₁ p₂ : Prog k) (hp : (Prog.seq p₁ p₂).WF)
    (hc : (Prog.seq p₁ p₂).CoinFree) {P : Finset (Fin k)} (hP : ∀ i ∈ P, ParamOrBlank component i.val)
    (ho : ObP P p₁) (ho₂ : Obl p₂) (hrand : ∀ ps, component.randAt ps = 0)
    (hk : component.params.length + component.outputs.length ≤ k)
    (hrun : ∀ ps xs, component.Admissible ps xs →
      run (Prog.seq p₁ p₂) (component.inputStore k ps xs) = component.outputStore0 k ps (component.meaning ps xs [])) :
    (toComponent (progM (relay component (Prog.seq p₁ p₂)))).Implements component
      fun ps => exactTime (relay component (Prog.seq p₁ p₂)) (canon component k ps) := by
  refine implements_toComponent _ component _ fun ps xs hx =>
    ⟨PMF.pure (run (relay component (Prog.seq p₁ p₂)) (component.inputStore k ps xs)), ?_, ?_⟩
  · have ha := ho.agree (agree_canon component hP hx (k := k))
    have e : exactTime (Prog.seq p₁ p₂) (component.inputStore k ps xs) =
        exactTime (Prog.seq p₁ p₂) (canon component k ps) := by
      rw [exactTime_seq, exactTime_seq, ha.1, ho₂.exactTime_eq ha.2.1]
    have hl : SameLens (run (Prog.seq p₁ p₂) (component.inputStore k ps xs))
        (run (Prog.seq p₁ p₂) (canon component k ps)) := ho₂.run_sameLens ha.2.1
    rw [← exactTime_relay_congr component _ e hl]
    exact exact_progM _ (wf_relay component hp) (coinFree_relay component hc) _
  · rw [ComponentMachines.law_of_randAt_eq_zero component (hrand ps), PMF.pure_map, PMF.pure_map]
    congr 1
    funext i
    simp only [cut, Function.comp]
    split_ifs with hi
    · exact run_relay_agree component hk _ hx.1 _ _ (hrun ps xs hx) i hi
    · rfl

end SigabaNeo.Lattices.PKE.Regev.MatTM

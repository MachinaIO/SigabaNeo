import SigabaNeoStd.Machines.ComponentMachine.RingArithmetic.Mersenne

/-!
# Counted loops, queues and rotating sources

Loops over a copy of a template word (`cloop C W body`, `|W|` rounds on the blank counter `C`),
and two blocks on registers of any length `L ≥ w = |W|`:

* `swapG C W q a f`: `a := a.drop w ++ q.take w`, `q := q.drop w ++ a.take w` (`run_swapG`): the
  register gives its first `w` bits to the end of the queue `q` and takes the first `w` bits of
  `q`;
* `loadG C W S x`: `S := S.drop w ++ x.take w` and rotate `x` by `w` bits (`run_loadG`).

`cnt_cloop_pos` counts the steps of a loop whose rounds all cost the same.
-/

namespace SigabaNeo.ComponentMachines.RingArithmetic

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog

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

theorem take_succ_hd {l : List Bool} {j : ℕ} (hj : j < l.length) :
    l.take (j + 1) = l.take j ++ [hd (l.drop j)] := by
  rw [List.take_add_one, List.getElem?_eq_getElem hj, Option.toList_some,
    List.drop_eq_getElem_cons hj]
  rfl

theorem tail_drop_append {l t : List Bool} {j : ℕ} (hj : j < l.length) (b : Bool) :
    (l.drop j ++ t ++ [b]).tail = l.drop (j + 1) ++ (t ++ [b]) := by
  have e : l.drop j = l[j] :: l.drop (j + 1) := List.drop_eq_getElem_cons hj
  rw [e, List.cons_append, List.cons_append, List.tail_cons, List.append_assoc]

theorem hd_drop_append {l t : List Bool} {j : ℕ} (hj : j < l.length) :
    hd (l.drop j ++ t) = hd (l.drop j) := by
  rw [List.drop_eq_getElem_cons hj]
  rfl

theorem hd_rot {l : List Bool} {j : ℕ} (hj : j < l.length) : hd (rot j l) = hd (l.drop j) :=
  hd_drop_append hj

theorem rot_succ {l : List Bool} {j : ℕ} (hj : j < l.length) :
    (rot j l ++ [hd (rot j l)]).tail = rot (j + 1) l := by
  rw [hd_rot hj, rot, tail_drop_append hj, ← take_succ_hd hj]; rfl

/-! ### Loops over a template -/

theorem iter_loop (C : Fin k) (body : Prog k) (G : ℕ → Store k) (X : List Bool)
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

/-- `C := W`, then loop over `C`. -/
def cloop (C W : Fin k) (body : Prog k) : Prog k := .seq (.prim (.copy C W)) (.loop C body)

/-- **A loop over a copy of `W`** through stage stores `G j`. -/
theorem run_cloop (C W : Fin k) (body : Prog k) (G : ℕ → Store k) (s : Store k)
    (hG0 : G 0 = s) (hCG : (G (s W).length) C = [])
    (hstep : ∀ j < (s W).length, ∀ w, run body (Function.update (G j) C w) =
      Function.update (G (j + 1)) C w) :
    run (cloop C W body) s = G (s W).length := by
  have h := iter_loop C body G (s W) hstep _ le_rfl
  rw [hG0] at h
  simp only [cloop, run_seq, run_copy]
  rw [run_loop_roundStep, Function.update_self, h, List.drop_length, ← hCG,
    Function.update_eq_self]

/-- A loop over a nonblank copy of `W` whose rounds all cost `R` on the stores of `Q`. -/
theorem cnt_cloop_pos (M : ℕ) (C W : Fin k) (body : Prog k) (Q : Store k → Prop) (R : ℕ)
    (hQ : ∀ t, Q t → Q (roundStep C body t)) (hR : ∀ t, Q t → cnt M body (tailAt C t) = R)
    (s : Store k) (hs : Q (Function.update s C (s W))) (hw : 0 < (s W).length) :
    cnt M (cloop C W body) s = 2 * M + 4 + (s W).length * (2 * M + 4 + R) := by
  have hit : ∀ j, Q ((roundStep C body)^[j] (Function.update s C (s W))) := by
    intro j
    induction j with
    | zero => exact hs
    | succ j ih => rw [Function.iterate_succ_apply']; exact hQ _ ih
  have e : cnt M (cloop C W body) s =
      2 * M + 3 + cnt M (.loop C body) (Function.update s C (s W)) := rfl
  rw [e, cnt_loop_const M C body _ fun j _ => hR _ (hit j), Function.update_self,
    if_neg (fun h => by simp [h] at hw)]
  ring

/-- A loop over a copy of `W` whose rounds all cost `R`. -/
theorem cnt_cloop_const (M : ℕ) (C W : Fin k) (body : Prog k) (R : ℕ)
    (hR : ∀ t, cnt M body t = R) (s : Store k) (hw : 0 < (s W).length) :
    cnt M (cloop C W body) s = 2 * M + 4 + (s W).length * (2 * M + 4 + R) :=
  cnt_cloop_pos M C W body (fun _ => True) R (fun _ _ => trivial) (fun _ _ => hR _) s trivial hw

theorem noGrow_cloop {C W : Fin k} {body : Prog k} (h : body.NoGrow) : (cloop C W body).NoGrow := by
  simpa [cloop, NoGrow, noGrowB, Prim.noGrowB] using h

/-! ### Swapping a register with the head of a queue -/

/-- One round: `q := q.tail ++ [hd a]`, `a := a.tail ++ [hd q]`. -/
def swapStep (q a f : Fin k) : Prog k :=
  .seq (takeHead f q) (.seq (push q a) (.seq (push a f) (.prim (.clear f))))

theorem run_swapStep {q a f : Fin k} (hqa : q ≠ a) (hqf : q ≠ f) (haf : a ≠ f)
    (s : Store k) :
    run (swapStep q a f) s = Function.update (Function.update (Function.update s
      q ((s q ++ [hd (s a)]).tail)) a ((s a ++ [hd (s q)]).tail)) f [] := by
  simp only [swapStep, run_seq, run_takeHead, run_push, run_clear]
  funext t
  simp only [Function.update_apply]
  split_ifs <;> simp_all

/-- Exchange the first `|W|` bits of the register `a` and of the queue `q`. -/
def swapG (C W q a f : Fin k) : Prog k := cloop C W (swapStep q a f)

theorem run_swapG {C W q a f : Fin k} (hCq : C ≠ q) (hCa : C ≠ a) (hCf : C ≠ f)
    (hqa : q ≠ a) (hqf : q ≠ f) (haf : a ≠ f)
    (s : Store k) (hC : s C = []) (hf : s f = []) (ha : (s W).length ≤ (s a).length)
    (hq : (s W).length ≤ (s q).length) :
    run (swapG C W q a f) s = Function.update (Function.update s
      q ((s q).drop (s W).length ++ (s a).take (s W).length))
      a ((s a).drop (s W).length ++ (s q).take (s W).length) := by
  let G : ℕ → Store k := fun j => Function.update (Function.update s
    q ((s q).drop j ++ (s a).take j)) a ((s a).drop j ++ (s q).take j)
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

theorem noGrow_swapG {C W q a f : Fin k} : (swapG C W q a f).NoGrow := rfl

/-! ### Loading from a rotating source -/

/-- One round: `S := S.tail ++ [hd x]`, rotate `x` by one bit. -/
def loadStep (S x : Fin k) : Prog k := .seq (push S x) (push x x)

/-- `S := S.drop w ++ x.take w` and rotate `x` by `w = |W|` bits. -/
def loadG (C W S x : Fin k) : Prog k := cloop C W (loadStep S x)

theorem run_loadG {C W S x : Fin k} (hCS : C ≠ S) (hCx : C ≠ x) (hSx : S ≠ x)
    (s : Store k) (hC : s C = []) (hS : (s W).length ≤ (s S).length)
    (hx : (s W).length ≤ (s x).length) :
    run (loadG C W S x) s = Function.update (Function.update s
      S ((s S).drop (s W).length ++ (s x).take (s W).length)) x (rot (s W).length (s x)) := by
  let G : ℕ → Store k := fun j => Function.update (Function.update s
    S ((s S).drop j ++ (s x).take j)) x (rot j (s x))
  refine run_cloop C W _ G s (by simp [G, rot_zero]) (by simp [G, hCS, hCx, hC]) fun j hj w => ?_
  simp only [loadStep, run_seq, run_push]
  have e1 : (Function.update (G j) C w) S = (s S).drop j ++ (s x).take j := by
    simp [G, hCS.symm, hSx]
  have e2 : (Function.update (G j) C w) x = rot j (s x) := by
    simp [G, hCx.symm]
  rw [Function.update_of_ne hSx.symm, e1, e2, hd_rot (by omega), tail_drop_append (by omega),
    ← take_succ_hd (by omega)]
  rw [← hd_rot (by omega), rot_succ (by omega)]
  funext t
  simp only [G, Function.update_apply]
  split_ifs <;> simp_all

theorem noGrow_loadG {C W S x : Fin k} : (loadG C W S x).NoGrow := rfl

/-! ### Steps of the blocks -/

theorem cnt_swapStep (M : ℕ) (q a f : Fin k) (t : Store k) :
    cnt M (swapStep q a f) t = 10 * M + 17 := by
  simp only [swapStep, takeHead, push, sin, cnt, Prim.pad, ite_self]
  ring

theorem cnt_loadStep (M : ℕ) (S x : Fin k) (t : Store k) :
    cnt M (loadStep S x) t = 4 * M + 8 := by
  simp only [loadStep, push, sin, cnt, Prim.pad, ite_self]
  ring

theorem cnt_swapG (M : ℕ) (C W q a f : Fin k) (s : Store k) (hw : 0 < (s W).length) :
    cnt M (swapG C W q a f) s = 2 * M + 4 + (s W).length * (12 * M + 21) := by
  rw [swapG, cnt_cloop_const M C W _ _ (cnt_swapStep M q a f) s hw]; ring

theorem cnt_loadG (M : ℕ) (C W S x : Fin k) (s : Store k) (hw : 0 < (s W).length) :
    cnt M (loadG C W S x) s = 2 * M + 4 + (s W).length * (6 * M + 12) := by
  rw [loadG, cnt_cloop_const M C W _ _ (cnt_loadStep M S x) s hw]; ring

end SigabaNeo.ComponentMachines.RingArithmetic

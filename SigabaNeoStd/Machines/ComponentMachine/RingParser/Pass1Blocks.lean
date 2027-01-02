import SigabaNeoStd.Machines.ComponentMachine.Basic
import SigabaNeoStd.Machines.ComponentMachine.Words.Cond
import SigabaNeoStd.Machines.ComponentMachine.RingParser.Spec

/-!
# Generic tools for the read pass of the `ParseInst` machine

* Output queues: `qd v X = (v ++ X).drop |X|` is the word a tape `v` becomes after the bits `X`
  are shifted in at its end, one at a time (`qd_qd`, `qd_replicate`).
* `gstep p q r`: one bit slot of the read pass with offsets `p`, `q` and shift `r`; `rd3` and
  `rd1` are instances (`rd3_eq`, `rd1_eq`). Its iterates on any register `v` (`gstep_iter`).
* Stores as lists: primitives (`lapply`), `tailAt`, `push`, `condCarry` and repetitions on
  `ofList` stores.
* `rep p n`: `p` run `n + 1` times; `n + 1` tails are a `drop` (`run_rep_tail`), `n + 1` pushes of
  a tape into itself a rotation (`run_rep_rot`).
* Loops on abstract state families `G a w` (`w` the counter): result (`run_loopS`), charged time
  (`cnt_loopS`) and length bound (`maxLe_loopS`).
-/

namespace SigabaNeo.ComponentMachines.RingParser

open SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

namespace Pass1

/-! ### Output queues -/

/-- The word a tape holding `v` becomes after the bits `X` are shifted in at its end. -/
def qd (v X : List Bool) : List Bool := (v ++ X).drop X.length

theorem qd_qd (v X Y : List Bool) : qd (qd v X) Y = qd v (X ++ Y) := by
  unfold qd
  rw [← List.drop_append_of_le_length (by simp), List.drop_drop, List.append_assoc,
    List.length_append, Nat.add_comm]

theorem qd_replicate (X : List Bool) {L : ℕ} (h : X.length = L) :
    qd (List.replicate L false) X = X := by
  unfold qd; rw [h, List.drop_append_of_le_length (by simp)]; simp

theorem qd_nil_left (X : List Bool) : qd [] X = [] := by simp [qd]

theorem qd_nil_right (v : List Bool) : qd v [] = v := by simp [qd]

theorem shiftIn_eq_qd (v : List Bool) (b : Bool) : shiftIn v b = qd v [b] := by
  simp [shiftIn, qd, List.drop_one]

theorem length_qd (v X : List Bool) : (qd v X).length = v.length := by simp [qd]

/-! ### Slots -/

/-- One bit slot of the read pass: alive if bit `p` is set, then shift by `r` and shift in bit
`q`. -/
def gstep (p q r : ℕ) (s : RS) : RS :=
  ⟨s.alive && bitAt p s.c, if s.alive && bitAt p s.c then rotL r s.c else s.c,
    shiftIn s.v (s.alive && bitAt p s.c && bitAt q s.c)⟩

theorem rd3_eq : rd3 = gstep 7 15 16 := rfl
theorem rd1_eq : rd1 = gstep 1 3 4 := rfl

/-- The bits shifted in by `n` slots. -/
def gbits (p q r : ℕ) : ℕ → Bool → List Bool → List Bool
  | 0, _, _ => []
  | n + 1, a, c => (a && bitAt p c && bitAt q c) ::
      gbits p q r n (a && bitAt p c) (if a && bitAt p c then rotL r c else c)

theorem length_gbits (p q r : ℕ) : ∀ n a c, (gbits p q r n a c).length = n
  | 0, _, _ => rfl
  | n + 1, a, c => by simp [gbits, length_gbits p q r n]

/-- **Slots on any register**: the flag and the cells do not depend on the register, and the
register receives the bits `gbits`. -/
theorem gstep_iter (p q r : ℕ) : ∀ n a c v, (gstep p q r)^[n] ⟨a, c, v⟩ =
    ⟨((gstep p q r)^[n] ⟨a, c, []⟩).alive, ((gstep p q r)^[n] ⟨a, c, []⟩).c,
      qd v (gbits p q r n a c)⟩
  | 0, a, c, v => by simp [gbits, qd_nil_right]
  | n + 1, a, c, v => by
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply]
    simp only [gstep]
    rw [gstep_iter p q r n _ _ (shiftIn v _), gstep_iter p q r n _ _ (shiftIn [] _)]
    simp only [gbits, shiftIn_eq_qd, qd_qd, List.singleton_append]

theorem gstep_iter_v (p q r n : ℕ) (a : Bool) (c : List Bool) :
    ((gstep p q r)^[n] ⟨a, c, List.replicate n false⟩).v = gbits p q r n a c := by
  rw [gstep_iter, qd_replicate _ (length_gbits p q r n a c)]

/-! ### Small word lemmas -/

theorem headD_drop (n : ℕ) (l : List Bool) : (l.drop n).headD false = bitAt n l := by
  unfold bitAt
  induction l generalizing n with
  | nil => simp
  | cons x l ih => cases n <;> simp

theorem hd_drop (n : ℕ) (l : List Bool) : hd (l.drop n) = bitAt n l := headD_drop n l

theorem tail_append_hd (l : List Bool) : (l ++ [hd l]).tail = l.rotate 1 := by
  cases l <;> simp [hd]

/-! ### Repetition -/

variable {k : ℕ}

/-- `p` run `n + 1` times. -/
def rep (p : Prog k) : ℕ → Prog k
  | 0 => p
  | n + 1 => .seq p (rep p n)

theorem run_rep_tail (i : Fin k) : ∀ (n : ℕ) (s : Store k),
    run (rep (.prim (.tail i)) n) s = Function.update s i ((s i).drop (n + 1))
  | 0, s => by simp [rep]
  | n + 1, s => by
    rw [rep, run_seq, run_rep_tail i n, run_tail]
    simp [Nat.add_comm]

theorem run_rep_rot (i : Fin k) : ∀ (n : ℕ) (s : Store k),
    run (rep (push i i) n) s = Function.update s i ((s i).rotate (n + 1))
  | 0, s => by simp [rep, tail_append_hd]
  | n + 1, s => by
    rw [rep, run_seq, run_rep_rot i n, run_push]
    simp [tail_append_hd, List.rotate_rotate, Nat.add_comm]

theorem cnt_rep (M : ℕ) (p : Prog k) {c : ℕ} (hc : ∀ s, cnt M p s = c) :
    ∀ (n : ℕ) (s : Store k), cnt M (rep p n) s = (n + 1) * c
  | 0, s => by simp [rep, hc]
  | n + 1, s => by
    rw [rep, cnt, hc, cnt_rep M p hc n]; ring

theorem cnt_push (M : ℕ) (i f : Fin k) (s : Store k) : cnt M (push i f) s = 2 * M + 4 := by
  simp only [push, sin, cnt, Prim.pad]; split_ifs <;> ring

theorem cnt_condCarry (M : ℕ) (f i j : Fin k) (op₁ op₂ : DigitOp) (s : Store k) :
    cnt M (Words.condCarry f i j op₁ op₂) s = 2 * M + 4 := by
  simp only [Words.condCarry, cnt, Prim.pad]; split_ifs <;> ring

theorem noGrow_rep {p : Prog k} (hp : p.NoGrow) : ∀ n, (rep p n).NoGrow
  | 0 => hp
  | n + 1 => by
    show (p.noGrowB && (rep p n).noGrowB) = true
    rw [show p.noGrowB = true from hp, show (rep p n).noGrowB = true from noGrow_rep hp n]; rfl

theorem obl_rep {p : Prog k} (hp : p.Obl) : ∀ n, (rep p n).Obl
  | 0 => hp
  | n + 1 => .seq hp (obl_rep hp n)

theorem obl_push (i f : Fin k) : (push i f).Obl := .ifBit _ (.prim _) (.prim _) rfl

/-! ### Stores as lists -/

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

theorem run_prim_ofList (p : Prim k) (l : List (List Bool)) (hl : l.length = k) :
    run (.prim p) (ofList l) = ofList (lapply p l) := by
  have h : ∀ i : Fin k, i.val < l.length := fun i => hl ▸ i.isLt
  cases p <;> simp only [run_prim, Prim.apply, lapply, ofList_apply, update_ofList _ _ _ (h _)]
  all_goals first | rfl | rw [update_ofList _ _ _ (by simp [h])]

theorem tailAt_ofList (i : Fin k) (l : List (List Bool)) (hl : l.length = k) :
    tailAt i (ofList l) = ofList (l.set i (l.getD i []).tail) := by
  rw [tailAt, ofList_apply, update_ofList _ _ _ (hl ▸ i.isLt)]

theorem run_push_ofList (i f : Fin k) (l : List (List Bool)) (hl : l.length = k) :
    run (push i f) (ofList l) =
      ofList (l.set i ((l.getD i [] ++ [hd (l.getD f [])]).tail)) := by
  rw [run_push, ofList_apply, ofList_apply, update_ofList _ _ _ (hl ▸ i.isLt)]

theorem run_condCarry_ofList (f i j : Fin k) (op₁ op₂ : DigitOp) (l : List (List Bool))
    (hl : l.length = k) :
    run (Words.condCarry f i j op₁ op₂) (ofList l) =
      ofList (l.set i (if hd (l.getD f []) = true then (carryOp op₁ (l.getD i []) (l.getD j [])).2
        else (carryOp op₂ (l.getD i []) (l.getD j [])).2)) := by
  rw [Words.run_condCarry, ofList_apply, ofList_apply, ofList_apply,
    update_ofList _ _ _ (hl ▸ i.isLt)]

theorem run_rep_tail_ofList (i : Fin k) (n : ℕ) (l : List (List Bool)) (hl : l.length = k) :
    run (rep (.prim (.tail i)) n) (ofList l) = ofList (l.set i ((l.getD i []).drop (n + 1))) := by
  rw [run_rep_tail, ofList_apply, update_ofList _ _ _ (hl ▸ i.isLt)]

theorem run_rep_rot_ofList (i : Fin k) (n : ℕ) (l : List (List Bool)) (hl : l.length = k) :
    run (rep (push i i) n) (ofList l) = ofList (l.set i ((l.getD i []).rotate (n + 1))) := by
  rw [run_rep_rot, ofList_apply, update_ofList _ _ _ (hl ▸ i.isLt)]

/-! ### Loops on state families -/

section Loop

variable {σ : Type} (i : Fin k) (body : Prog k) (G : σ → List Bool → Store k) (f : σ → σ)

theorem iter_loopS (hG : ∀ a w, tailAt i (G a w) = G a w.tail)
    (hb : ∀ a w, run body (G a w) = G (f a) w) :
    ∀ (j : ℕ) (a : σ) (w : List Bool), (roundStep i body)^[j] (G a w) = G (f^[j] a) (w.drop j)
  | 0, a, w => rfl
  | j + 1, a, w => by
    rw [Function.iterate_succ_apply', iter_loopS hG hb j, roundStep, hG, hb,
      Function.iterate_succ_apply', List.tail_drop]

theorem run_loopS (hG : ∀ a w, tailAt i (G a w) = G a w.tail)
    (hb : ∀ a w, run body (G a w) = G (f a) w) (hc : ∀ a w, G a w i = w) (a : σ)
    (w : List Bool) : run (.loop i body) (G a w) = G (f^[w.length] a) [] := by
  rw [run_loop_roundStep, hc, iter_loopS i body G f hG hb, List.drop_length]

theorem cnt_loopS (hG : ∀ a w, tailAt i (G a w) = G a w.tail)
    (hb : ∀ a w, run body (G a w) = G (f a) w) (hc : ∀ a w, G a w i = w) (M R : ℕ)
    (hR : ∀ a w, cnt M body (G a w) = R) (a : σ) (w : List Bool) :
    cnt M (.loop i body) (G a w) = 1 + if w = [] then 1 else w.length * (2 * M + 4 + R) := by
  rw [cnt_loop_const M i body (G a w) (R := R) fun j _ => by
    rw [iter_loopS i body G f hG hb, hG, hR], hc]

theorem maxLe_loopS (hG : ∀ a w, tailAt i (G a w) = G a w.tail)
    (hb : ∀ a w, run body (G a w) = G (f a) w) (hc : ∀ a w, G a w i = w) {M : ℕ} (a : σ)
    (w : List Bool)
    (h : ∀ j < w.length, maxLen (G (f^[j] a) (w.drop j)) ≤ M ∧
      MaxLe M body (G (f^[j] a) (w.drop (j + 1)))) :
    MaxLe M (.loop i body) (G a w) := by
  intro j hj
  rw [hc] at hj
  rw [iter_loopS i body G f hG hb, hG, List.tail_drop]
  exact h j hj

end Loop

end Pass1

end SigabaNeo.ComponentMachines.RingParser

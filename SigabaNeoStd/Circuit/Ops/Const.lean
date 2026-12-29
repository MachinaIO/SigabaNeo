import SigabaNeoStd.Circuit.Ops.Shapes
import SigabaNeoStd.Machines.ComponentMachine.Unary
import SigabaNeoStd.Circuit.Ops.Basic

/-!
# `Const` on column primitives

`Const⟨w, c⟩` writes `c mod 2^w` in `w` bits. On seven tapes (`0` `w`, `1` `c`, then scratch) the
program writes `1^w` from the binary `w` (`unaryB`), turns it into the word `0^w` of `w` zeros,
then shifts the bits of `c` in, most significant first: `y := (y ++ [b]).tail` for each bit `b`.
After the `⌈log₂ c⌉` (or so) shifts the word holds the last `w` bits of `0^w ++ c`, the encoding of
`c mod 2^w`. Every primitive sweeps all the tapes, so the time is `Θ((w + log c)²)`.

The section `Generic` holds lemmas on loops and public tapes that the other implementations of
this directory may use too.
-/

namespace SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines

namespace ConstTM

section Generic

variable {k : ℕ}

theorem tailAt_update (i : Fin k) (X : Tape.Store k) (v : List Bool) :
    tailAt i (Function.update X i v) = Function.update X i v.tail := by
  simp [tailAt]

/-- The stores of the rounds of a loop, from a step lemma of its body. -/
theorem iter_loop {σ : Type} (i : Fin k) (body : Prog k) (G : σ → Tape.Store k) (step : σ → σ)
    (I : σ → Prop)
    (hstep : ∀ a w, I a → run body (Function.update (G a) i w) = Function.update (G (step a)) i w)
    (hI : ∀ a, I a → I (step a)) (w : List Bool) (a : σ) (ha : I a) :
    ∀ j, I (step^[j] a) ∧ (roundStep i body)^[j] (Function.update (G a) i w) =
      Function.update (G (step^[j] a)) i (w.drop j) := by
  intro j
  induction j with
  | zero => exact ⟨ha, by simp⟩
  | succ j ih =>
    obtain ⟨h1, h2⟩ := ih
    refine ⟨by rw [Function.iterate_succ_apply']; exact hI _ h1, ?_⟩
    rw [Function.iterate_succ_apply', h2, roundStep, tailAt_update, hstep _ _ h1,
      Function.iterate_succ_apply', List.tail_drop]

/-- A loop stays below `M'` when its rounds start below `M` and its body stays below `M'` from
any store below `M`. -/
theorem maxLe_loop {M M' : ℕ} (i : Fin k) (body : Prog k) (s : Tape.Store k)
    (hbody : ∀ X : Tape.Store k, maxLen X ≤ M → MaxLe M' body X) (hMM : M ≤ M')
    (hiter : ∀ j < (s i).length, maxLen ((roundStep i body)^[j] s) ≤ M) :
    MaxLe M' (loop i body) s :=
  fun j hj => ⟨(hiter j hj).trans hMM, hbody _ ((maxLen_tailAt i _).trans (hiter j hj))⟩

theorem maxLe_prim {M : ℕ} (p : Prim k) (X : Tape.Store k) (h : maxLen X ≤ M) :
    MaxLe M (.prim p) X := h

/-- `MaxLe` is monotone in the bound. -/
theorem maxLe_mono {M M' : ℕ} (hm : M ≤ M') : ∀ {p : Prog k} {s : Tape.Store k}, MaxLe M p s →
    MaxLe M' p s
  | .prim _, _, h => le_trans h hm
  | .coin _, _, h => le_trans h hm
  | .seq _ _, _, h => ⟨maxLe_mono hm h.1, maxLe_mono hm h.2⟩
  | .ifBlank i _ _, s, h => by
    simp only [MaxLe] at h ⊢; split_ifs at h ⊢ <;> exact maxLe_mono hm h
  | .ifBit i _ _, s, h => by
    simp only [MaxLe] at h ⊢; split_ifs at h ⊢ <;> exact maxLe_mono hm h
  | .loop _ _, _, h => fun j hj => ⟨(h j hj).1.trans hm, maxLe_mono hm (h j hj).2⟩

theorem snoc_step {i z : Fin k} (hiz : i ≠ z) (b : Bool) (X : Tape.Store k) (d : ℕ)
    (w : List Bool) :
    run (.prim (.snoc z b)) (Function.update (Function.update X z (List.replicate d b)) i w) =
      Function.update (Function.update X z (List.replicate (d + 1) b)) i w := by
  funext t
  by_cases h : t = z
  · subst h
    simp [run_prim, Prim.apply, Function.update_of_ne hiz.symm, List.replicate_succ']
  · by_cases h' : t = i
    · subst h'; simp [run_prim, Prim.apply, h]
    · simp [run_prim, Prim.apply, h, h']

/-- Filling: `z := z ++ b^|w|` while the counter `i` runs down. -/
theorem run_fill {i z : Fin k} (hiz : i ≠ z) (b : Bool) (X : Tape.Store k) (w : List Bool)
    (d : ℕ) :
    run (.loop i (.prim (.snoc z b)))
        (Function.update (Function.update X z (List.replicate d b)) i w) =
      Function.update (Function.update X z (List.replicate (d + w.length) b)) i [] := by
  have := run_loop_iter (σ := ℕ) i (.prim (.snoc z b))
    (fun d => Function.update X z (List.replicate d b)) (· + 1) (fun _ => True)
    (fun a w _ => by
      funext t
      by_cases h : t = z
      · subst h
        simp [run_prim, Prim.apply, Function.update_of_ne hiz.symm, List.replicate_succ']
      · by_cases h' : t = i
        · subst h'; simp [run_prim, Prim.apply, h]
        · simp [run_prim, Prim.apply, h, h'])
    (fun _ _ => trivial) w d trivial
  rw [this, iterate_succ_eq]
where
  iterate_succ_eq : ∀ n d, (fun x => x + 1)^[n] d = d + n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih => intro d; rw [Function.iterate_succ_apply', ih]; ring

theorem iterate_add_one (n d : ℕ) : (fun x => x + 1)^[n] d = d + n := run_fill.iterate_succ_eq n d

/-- Every coin-free program is oblivious with every tape public. -/
theorem obP_univ : ∀ p : Prog k, p.CoinFree → ObP Finset.univ p
  | .prim p, _ => .prim p fun s s' h => by
    have : s = s' := funext fun i => h.2 i (Finset.mem_univ i)
    subst this; exact Agree.refl _ _
  | .coin _, h => absurd h (by simp [CoinFree, coinFreeB])
  | .seq p q, h => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at h
    exact .seq (obP_univ p h.1) (obP_univ q h.2)
  | .ifBlank i p q, h => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at h
    exact .ifBlank i (obP_univ p h.1) (obP_univ q h.2)
  | .ifBit i p q, h => by
    simp only [CoinFree, coinFreeB, Bool.and_eq_true] at h
    exact .ifBitP i (Finset.mem_univ i) (obP_univ p h.1) (obP_univ q h.2)
  | .loop i body, h => .loop i (obP_univ body h)

/-- `if l = [] then 1 else |l| R` lies between `|l| R` and `|l| R + 1`. -/
theorem ite_nil_bounds (l : List Bool) (R : ℕ) :
    l.length * R ≤ (if l = [] then 1 else l.length * R) ∧
      (if l = [] then 1 else l.length * R) ≤ l.length * R + 1 := by
  split_ifs with h
  · subst h; simp
  · omega

/-- The value of a suffix of a word. -/
theorem bitsVal_drop_mod (d : ℕ) (l : List Bool) :
    bitsVal (l.drop d) = bitsVal l % 2 ^ (l.length - d) := by
  induction l generalizing d with
  | nil => simp
  | cons x l ih =>
    cases d with
    | zero =>
      simp only [List.drop_zero, List.length_cons, Nat.sub_zero]
      exact (Nat.mod_eq_of_lt (bitsVal_lt _)).symm
    | succ d =>
      rw [List.drop_succ_cons, ih, bitsVal, List.length_cons, Nat.add_sub_add_right]
      have hdvd : 2 ^ (l.length - d) ∣ x.toNat * 2 ^ l.length :=
        Dvd.dvd.mul_left (pow_dvd_pow 2 (by omega)) _
      rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd hdvd, Nat.zero_add, Nat.mod_mod]

end Generic

/-! ### The program -/

/-- `5 := 1^w` from the binary `w` on tape `0`. -/
def phase1 : Prog 7 := unaryB 0 2 3 5 4

/-- `6 := 0^w`, counting down a copy of tape `5` on tape `3`. -/
def phase2 : Prog 7 := .seq (.prim (.copy 3 5)) (.loop 3 (.prim (.snoc 6 false)))

/-- One shift: append the next bit of `c` (the head of tape `2`) to `6`, drop the first bit. -/
def shiftBody : Prog 7 :=
  .seq (.ifBit 2 (.prim (.snoc 6 true)) (.prim (.snoc 6 false)))
    (.seq (.prim (.tail 6)) (.prim (.tail 2)))

/-- Shift in every bit of `c`. -/
def phase3 : Prog 7 := .seq (.prim (.copy 2 1)) (.seq (.prim (.copy 3 1)) (.loop 3 shiftBody))

/-- Move the result to tape `0`, clear the others. -/
def phase4 : Prog 7 :=
  .seq (.prim (.copy 0 6)) (.seq (.prim (.clear 1)) (.seq (.prim (.clear 2))
    (.seq (.prim (.clear 3)) (.seq (.prim (.clear 4)) (.seq (.prim (.clear 5))
      (.prim (.clear 6)))))))

def prog : Prog 7 := .seq phase1 (.seq phase2 (.seq phase3 phase4))

theorem wf : prog.WF := by
  simp [prog, phase1, phase2, phase3, phase4, shiftBody, unaryB, unaryBody, Prog.WF,
    Prog.Preserves, Prim.writes]

theorem coinFree : prog.CoinFree := rfl

/-! ### Stores -/

/-- The binary words of the parameters. -/
def Wb (w : ℕ) : List Bool := Component.bitsBE (Nat.size w) w

/-- The result: the last `w` bits of `0^w ++ c`. -/
def Yf (w c : ℕ) : List Bool := (List.replicate w false ++ Wb c).drop (Wb c).length

def S0 (w c : ℕ) : Tape.Store 7 := ofList [Wb w, Wb c]
def S1 (w c : ℕ) : Tape.Store 7 := ofList [Wb w, Wb c, [], [], [], List.replicate w true]
def S2 (w c : ℕ) : Tape.Store 7 :=
  ofList [Wb w, Wb c, [], [], [], List.replicate w true, List.replicate w false]
def S3 (w c : ℕ) : Tape.Store 7 :=
  ofList [Wb w, Wb c, [], [], [], List.replicate w true, Yf w c]

theorem run1 (w c : ℕ) : run phase1 (S0 w c) = S1 w c := by
  rw [phase1, run_unaryB (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) _ rfl rfl rfl rfl]
  funext i
  fin_cases i <;> simp [S0, S1, Wb, bitsVal_bitsBE_size]

theorem run2 (w c : ℕ) : run phase2 (S1 w c) = S2 w c := by
  have e : Prim.apply (.copy 3 5) (S1 w c) = Function.update (Function.update (S1 w c) 6
      (List.replicate 0 false)) 3 (List.replicate w true) := by
    funext i
    fin_cases i <;> simp [S1, Prim.apply]
  rw [phase2, run_seq, run_prim, e, run_fill (by decide)]
  funext i
  fin_cases i <;> simp [S1, S2]

/-- The stores of the shift loop: remaining bits of `c` on `2`, the word on `6`. -/
def G3 (w c : ℕ) (a : List Bool × List Bool) : Tape.Store 7 :=
  Function.update (Function.update (S1 w c) 2 a.1) 6 a.2

def step3 (a : List Bool × List Bool) : List Bool × List Bool := (a.1.tail, (a.2 ++ [hd a.1]).tail)

theorem hstep3 (w c : ℕ) (a : List Bool × List Bool) (v : List Bool) :
    run shiftBody (Function.update (G3 w c a) 3 v) = Function.update (G3 w c (step3 a)) 3 v := by
  obtain ⟨R, Y⟩ := a
  simp only [shiftBody, run_seq, run_ifBit, run_prim]
  have h2 : Function.update (G3 w c (R, Y)) 3 v 2 = R := by simp [G3]
  rw [h2]
  cases hb : hd R <;> (funext i; fin_cases i <;> simp [G3, step3, Prim.apply, hb, S1])

theorem iter3 : ∀ (l Y : List Bool), step3^[l.length] (l, Y) = ([], (Y ++ l).drop l.length)
  | [], Y => by simp
  | b :: l, Y => by
    rw [List.length_cons, Function.iterate_succ_apply]
    simp only [step3, List.tail_cons, hd_cons]
    rw [iter3 l, ← List.tail_append_of_ne_nil (by simp : Y ++ [b] ≠ []), ← List.drop_one,
      List.drop_drop]
    simp [Nat.add_comm]

theorem run3 (w c : ℕ) : run phase3 (S2 w c) = S3 w c := by
  have e : Prim.apply (.copy 3 1) (Prim.apply (.copy 2 1) (S2 w c)) =
      Function.update (G3 w c (Wb c, List.replicate w false)) 3 (Wb c) := by
    funext i
    fin_cases i <;> simp [S2, G3, S1, Prim.apply]
  rw [phase3, run_seq, run_seq, run_prim, run_prim, e,
    run_loop_iter 3 shiftBody (G3 w c) step3 (fun _ => True) (fun a v _ => hstep3 w c a v)
      (fun _ _ => trivial) _ _ trivial, iter3]
  funext i
  fin_cases i <;> simp [S3, G3, S1, Yf]

theorem run4 (w c : ℕ) : run phase4 (S3 w c) = ofList [Yf w c] := by
  funext i
  fin_cases i <;> simp [phase4, S3, run_prim, Prim.apply]

theorem bitsVal_replicate_false_append (n : ℕ) (l : List Bool) :
    bitsVal (List.replicate n false ++ l) = bitsVal l := by
  induction n with
  | zero => rfl
  | succ n ih => rw [List.replicate_succ, List.cons_append, bitsVal_cons_false, ih]

theorem Yf_eq (w c : ℕ) : Yf w c = Component.bitsBE w (c % 2 ^ w) := by
  refine eq_bitsBE (by simp [Yf]) ?_
  rw [Yf, bitsVal_drop_mod, bitsVal_replicate_false_append, Wb, bitsVal_bitsBE_size]
  simp

theorem run_prog (w c : ℕ) : run prog (S0 w c) = ofList [Component.bitsBE w (c % 2 ^ w)] := by
  rw [prog, run_seq, run1, run_seq, run2, run_seq, run3, run4, Yf_eq]

theorem inputStore_eq (w c : ℕ) : Const.inputStore 7 [w, c] [] = S0 w c := by
  funext i
  fin_cases i <;> simp [Component.inputStore, Component.words, Const, S0, Wb]

theorem outputStore_eq (w c : ℕ) :
    Const.outputStore0 7 [w, c] (Const.meaning [w, c] [] []) = ofList [Component.bitsBE w (c % 2 ^ w)] := by
  funext i
  fin_cases i <;> simp [Component.outputStore0, Component.words, Const, pt, Component.env, Size.eval, par]

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : Const.Admissible ps xs) :
    ∃ w c, ps = [w, c] ∧ xs = [] := by
  obtain ⟨hps, ⟨hxl, -⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [w, c], [], _, _ => exact ⟨w, c, rfl, rfl⟩

theorem implements :
    (toComponent (progM (relay Const prog))).Implements Const
      fun ps => exactTime (relay Const prog) (canon Const 7 ps) :=
  implements_prog Const prog wf coinFree (P := Finset.univ)
    (fun i _ => by simp only [ParamOrBlank, Const, List.length_cons, List.length_nil]; omega) (obP_univ prog coinFree) (fun _ => rfl) (by decide)
    fun ps xs h => by
      obtain ⟨w, c, rfl, rfl⟩ := admissible h
      rw [inputStore_eq, run_prog, outputStore_eq]

/-! ### Running time -/

theorem e2 (w c : ℕ) : Prim.apply (.copy 3 5) (S1 w c) = Function.update (Function.update (S1 w c) 6
    (List.replicate 0 false)) 3 (List.replicate w true) := by
  funext i
  fin_cases i <;> simp [S1, Prim.apply]

theorem e3 (w c : ℕ) : Prim.apply (.copy 3 1) (Prim.apply (.copy 2 1) (S2 w c)) =
    Function.update (G3 w c (Wb c, List.replicate w false)) 3 (Wb c) := by
  funext i
  fin_cases i <;> simp [S2, G3, S1, Prim.apply]

theorem steps_eq (w c : ℕ) : exactTime prog (S0 w c) = exactTime phase1 (S0 w c) +
    (exactTime phase2 (S1 w c) + (exactTime phase3 (S2 w c) + exactTime phase4 (S3 w c))) := by
  rw [prog, exactTime_seq, run1, exactTime_seq, run2, exactTime_seq, run3]

/-- A bound on every word along the run. -/
def L (w c : ℕ) : ℕ := Nat.size w + Nat.size c + w

theorem length_Wb (x : ℕ) : (Wb x).length = Nat.size x := Component.length_bitsBE _ _

theorem maxLen_S0 (w c : ℕ) : maxLen (S0 w c) ≤ L w c := by
  rw [maxLen_le_iff]; intro i; fin_cases i <;> simp [S0, length_Wb, L] <;> omega

theorem maxLen_S1 (w c : ℕ) : maxLen (S1 w c) ≤ L w c := by
  rw [maxLen_le_iff]; intro i; fin_cases i <;> simp [S1, length_Wb, L] <;> omega

theorem maxLen_S2 (w c : ℕ) : maxLen (S2 w c) ≤ L w c := by
  rw [maxLen_le_iff]; intro i; fin_cases i <;> simp [S2, length_Wb, L] <;> omega

theorem maxLen_S3 (w c : ℕ) : maxLen (S3 w c) ≤ L w c := by
  rw [maxLen_le_iff]; intro i; fin_cases i <;> simp [S3, Yf, length_Wb, L] <;> omega

theorem time1 (w c : ℕ) :
    exactTime phase1 (S0 w c) ≤ 20 * (Nat.size w + w + 1) * (L w c + 2) := by
  have h := exactTime_le_cnt _ _ (maxLe_unaryB (src := 0) (rem := 2) (cnt := 3) (dst := 5)
    (tmp := 4) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (S0 w c) rfl rfl rfl rfl (M := L w c + 1)
    ((maxLen_S0 w c).trans (by omega))
    (by simp [S0, Wb, bitsVal_bitsBE_size, L]; omega))
  have h' := cnt_unaryB_le (src := 0) (rem := 2) (cnt := 3) (dst := 5) (tmp := 4) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (S0 w c) rfl rfl rfl rfl (L w c + 1)
  simp only [S0, ofList_apply, Fin.val_zero, List.getD_cons_zero, Wb, Component.length_bitsBE,
    bitsVal_bitsBE_size] at h'
  exact h.trans (h'.trans (le_of_eq (by ring)))

theorem cnt2 (M w c : ℕ) : ComponentMachines.cnt M phase2 (S1 w c) =
    2 * M + 3 + (1 + if List.replicate w true = [] then 1 else w * (2 * M + 4 + (2 * (M + 1) + 3))) := by
  show ComponentMachines.cnt M (.prim _) _ + ComponentMachines.cnt M (.loop 3 _) (run (.prim _) _) = _
  rw [cnt_loop_const M 3 _ _ (R := 2 * (M + 1) + 3) (fun _ _ => rfl)]
  simp [run_prim, e2, ComponentMachines.cnt, Prim.pad]

theorem maxLe2 (w c : ℕ) : MaxLe (L w c + 1) phase2 (S1 w c) := by
  refine ⟨(maxLen_S1 w c).trans (by omega), ?_⟩
  rw [run_prim, e2]
  refine maxLe_loop (M := L w c) 3 _ _ (fun X h => maxLe_prim _ X (h.trans (by omega)))
    (by omega) fun j hj => ?_
  simp only [Function.update_self, List.length_replicate] at hj
  obtain ⟨-, he⟩ := iter_loop 3 (.prim (.snoc 6 false))
    (fun d => Function.update (S1 w c) 6 (List.replicate d false)) (· + 1) (fun _ => True)
    (fun a v _ => snoc_step (by decide) false (S1 w c) a v) (fun _ _ => trivial)
    (List.replicate w true) 0 trivial j
  rw [he, iterate_add_one]
  refine maxLen_update_le _ _ _ (maxLen_update_le _ _ _ (maxLen_S1 w c) ?_) ?_
  · simp [L]; omega
  · simp [L]; omega

theorem time2 (w c : ℕ) : w * (2 * w + 4) ≤ exactTime phase2 (S1 w c) ∧
    exactTime phase2 (S1 w c) ≤ 2 * L w c + 7 + w * (4 * L w c + 13) := by
  constructor
  · have hg := maxGe_of_preserves (c := 5) phase2 rfl (by simp [phase2, Prog.Preserves, Prim.writes])
      (S1 w c)
    rw [show (S1 w c 5).length = w by simp [S1]] at hg
    have := cnt_le_exactTime _ _ hg
    rw [cnt2] at this
    have hb := (ite_nil_bounds (List.replicate w true) (2 * w + 4 + (2 * (w + 1) + 3))).1
    simp only [List.length_replicate] at hb
    nlinarith
  · have := exactTime_le_cnt _ _ (maxLe2 w c)
    rw [cnt2] at this
    have hb := (ite_nil_bounds (List.replicate w true) (2 * (L w c + 1) + 4 +
      (2 * (L w c + 1 + 1) + 3))).2
    simp only [List.length_replicate] at hb
    nlinarith

theorem cnt_shiftBody (M : ℕ) (X : Tape.Store 7) :
    ComponentMachines.cnt M shiftBody X = 1 + (2 * (M + 1) + 3) + ((2 * M + 3) + (2 * M + 3)) := by
  simp [shiftBody, ComponentMachines.cnt, Prim.pad]

theorem cnt3 (M w c : ℕ) : ComponentMachines.cnt M phase3 (S2 w c) =
    (2 * M + 3) + ((2 * M + 3) + (1 + if Wb c = [] then 1 else (Wb c).length *
      (2 * M + 4 + (1 + (2 * (M + 1) + 3) + ((2 * M + 3) + (2 * M + 3)))))) := by
  show ComponentMachines.cnt M (.prim _) _ + (ComponentMachines.cnt M (.prim _) _ +
    ComponentMachines.cnt M (.loop 3 _) (run (.prim _) (run (.prim _) _))) = _
  rw [cnt_loop_const M 3 _ _ (fun _ _ => cnt_shiftBody M _)]
  simp [run_prim, e3, ComponentMachines.cnt, Prim.pad]

theorem maxLe_shiftBody (M : ℕ) (X : Tape.Store 7) (h : maxLen X ≤ M) :
    MaxLe (M + 1) shiftBody X := by
  have hr : maxLen (run (.ifBit 2 (.prim (.snoc 6 true)) (.prim (.snoc 6 false))) X) ≤ M + 1 := by
    rw [run_ifBit]
    split_ifs
    · exact Prim.maxLen_apply (.snoc 6 true) X h
    · exact Prim.maxLen_apply (.snoc 6 false) X h
  refine ⟨?_, hr, Prim.maxLen_apply (.tail 6) _ hr⟩
  simp only [MaxLe]
  split_ifs
  · exact h.trans (by omega)
  · exact h.trans (by omega)

theorem maxLe3 (w c : ℕ) : MaxLe (L w c + 1) phase3 (S2 w c) := by
  have h2 := (maxLen_S2 w c).trans (Nat.le_succ _)
  have h2' := Prim.maxLen_apply (.copy 2 1) (S2 w c) (maxLen_S2 w c)
  refine ⟨h2, ?_, ?_⟩
  · rw [run_prim]; exact h2'.trans (Nat.le_succ _)
  · rw [run_prim, run_prim, e3]
    refine maxLe_loop (M := L w c) 3 _ _ (fun X h => maxLe_shiftBody _ X h) (Nat.le_succ _)
      fun j hj => ?_
    obtain ⟨⟨hI1, hI2⟩, he⟩ := iter_loop 3 shiftBody (G3 w c) step3
      (fun a => a.2.length = w ∧ a.1.length ≤ Nat.size c)
      (fun a v _ => hstep3 w c a v)
      (fun a ha => ⟨by simp [step3, ha.1], by simp [step3]; omega⟩)
      (Wb c) (Wb c, List.replicate w false) ⟨by simp, by simp [length_Wb]⟩ j
    rw [he, G3]
    refine maxLen_update_le _ _ _ (maxLen_update_le _ _ _ (maxLen_update_le _ _ _ (maxLen_S1 w c)
      ?_) ?_) ?_
    · simp only [L]; omega
    · simp only [L]; omega
    · simp [length_Wb, L]; omega

theorem time3 (w c : ℕ) : Nat.size c * (2 * Nat.size c + 4) ≤ exactTime phase3 (S2 w c) ∧
    exactTime phase3 (S2 w c) ≤ 4 * L w c + 12 + Nat.size c * (8 * L w c + 26) := by
  constructor
  · have hg := maxGe_of_preserves (c := 1) phase3 rfl
      (by simp [phase3, shiftBody, Prog.Preserves, Prim.writes]) (S2 w c)
    rw [show (S2 w c 1).length = Nat.size c by simp [S2, length_Wb]] at hg
    have := cnt_le_exactTime _ _ hg
    rw [cnt3] at this
    have hb := (ite_nil_bounds (Wb c) (2 * Nat.size c + 4 + (1 + (2 * (Nat.size c + 1) + 3) +
      ((2 * Nat.size c + 3) + (2 * Nat.size c + 3))))).1
    simp only [length_Wb] at hb this
    nlinarith
  · have := exactTime_le_cnt _ _ (maxLe3 w c)
    rw [cnt3] at this
    have hb := (ite_nil_bounds (Wb c) (2 * (L w c + 1) + 4 + (1 + (2 * (L w c + 1 + 1) + 3) +
      ((2 * (L w c + 1) + 3) + (2 * (L w c + 1) + 3))))).2
    simp only [length_Wb] at hb this
    nlinarith

theorem time4 (w c : ℕ) : exactTime phase4 (S3 w c) ≤ 7 * (2 * L w c + 5) := by
  have := exactTime_le_cnt (M := L w c + 1) _ _ (maxLe_of_noGrow phase4 rfl (S3 w c)
    ((maxLen_S3 w c).trans (Nat.le_succ _)))
  have hc : ComponentMachines.cnt (L w c + 1) phase4 (S3 w c) = 7 * (2 * (L w c + 1) + 3) := by
    simp only [phase4, ComponentMachines.cnt, Prim.pad]; ring
  omega

theorem steps_bounds (w c : ℕ) :
    w * w + Nat.size c * Nat.size c ≤ exactTime prog (S0 w c) ∧
      exactTime prog (S0 w c) ≤ 60 * (L w c + 2) * (L w c + 2) := by
  rw [steps_eq]
  have h1 := time1 w c
  have h2 := time2 w c
  have h3 := time3 w c
  have h4 := time4 w c
  have hw : w ≤ L w c := by simp only [L]; omega
  have hsw : Nat.size w ≤ L w c := by simp only [L]; omega
  have hsc : Nat.size c ≤ L w c := by simp only [L]; omega
  constructor
  · nlinarith
  · have a1 : 20 * (Nat.size w + w + 1) * (L w c + 2) ≤ 20 * (L w c + 2) * (L w c + 2) := by
      have : Nat.size w + w + 1 ≤ L w c + 2 := by simp only [L]; omega
      exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
    have a2 : w * (4 * L w c + 13) ≤ (L w c + 2) * (4 * L w c + 13) :=
      Nat.mul_le_mul_right _ (by omega)
    have a3 : Nat.size c * (8 * L w c + 26) ≤ (L w c + 2) * (8 * L w c + 26) :=
      Nat.mul_le_mul_right _ (by omega)
    nlinarith

end ConstTM

/-- **`Const` on column primitives**, `Θ((w + log c)²)` steps. -/
def Const.tm : Impl Const :=
  progImpl Const Const.shaped ConstTM.prog
    (.mul (.add "w" (.clog2 "c")) (.add "w" (.clog2 "c")))
    ConstTM.implements (by decide)
    ⟨1000, by norm_num, fun ps hps => by
    match ps, hps with
    | [w, c], _ =>
      have hc : canon Const 7 [w, c] = ConstTM.S0 w c := ConstTM.inputStore_eq w c
      have h := ConstTM.steps_bounds w c
      have e1 : Const.env [w, c] "w" = w := rfl
      have e2 : Const.env [w, c] "c" = c := rfl
      simp only [Size.eval, e1, e2, hc]
      simp only [ConstTM.L] at h
      have hs1 := clog_le_size c
      have hs2 := size_le_clog c
      have hs3 := size_le_self w
      set X := w + Nat.clog 2 c
      constructor
      · have : Nat.size w + Nat.size c + w + 2 ≤ 2 * X + 3 := by omega
        have := Nat.mul_le_mul this this
        nlinarith
      · have : X ≤ w + Nat.size c := by omega
        have := Nat.mul_le_mul this this
        nlinarith⟩

end SigabaNeo.Circuit.Ops

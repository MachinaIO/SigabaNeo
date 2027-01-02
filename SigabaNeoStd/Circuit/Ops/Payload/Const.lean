import SigabaNeoStd.Circuit.Ops.Shapes
import SigabaNeoStd.Circuit.Ops.Const
import SigabaNeoStd.Circuit.Ops.Logic
import SigabaNeoStd.Machines.Prog.RegMacros
import SigabaNeoStd.Machines.ComponentMachine.BranchGate

/-!
# `Const` on column primitives

`Const⟨w, c⟩` writes `c mod 2^w` in one word of `w` bits. Seven tapes: `0` `w`, `1` `c`, then
scratch. When `w = 0` (a blank parameter tape) there is nothing to write. Otherwise the program
writes `1^w` from the binary `w` (`unaryB`), the word `X = 0^w ++ c` (`w` prepends) and the marker
`1^{|X|}`, then reads the last `w` bits of `X` in `w` rounds: each round shortens the marker by one
bit and moves the bit of `X` at the marker's length to the front in one carry sweep (`propOp`
passes the bit right after the marker leftwards), then prepends it to the result.

Every primitive sweeps every tape, so each of the `Θ(w)` primitives costs `Θ(w + log c)`: the
machine takes `Θ(w (w + log c))` steps, and a constant number when `w = 0`. The factor `w` on
`log c` comes from reading the bits from the far end of `c` in one sweep each; the `w²` from
writing `w` bits (a word grows by at most one bit per primitive).
-/

namespace SigabaNeo.Circuit.Ops

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.Circuit.Ops.ConstTM SigabaNeo.Circuit.Ops.LogicTM
open SigabaNeo.ComponentMachines.BranchGate Cslib Turing

namespace ConstLowBitsTM

/-! ### Digit operations -/

/-- All ones. -/
def oneOp : DigitOp := fun _ _ _ => (true, false)

/-- Where the second word has a `1`, pass the carry on; elsewhere emit the first word's digit. -/
def propOp : DigitOp := fun x y c => if y then (c, c) else (x, x)

theorem carryOp_oneOp_snd (xs ys : List Bool) :
    (carryOp oneOp xs ys).2 = List.replicate xs.length true := by
  induction xs generalizing ys with
  | nil => rfl
  | cons x xs ih => simp [carryOp, oneOp, ih, List.replicate_succ]

theorem carryOp_propOp_fst : ∀ (xs : List Bool) (p : ℕ),
    (carryOp propOp xs (List.replicate p true)).1 = xs.getD p false
  | [], _ => rfl
  | x :: xs, 0 => by simp [carryOp, propOp]
  | x :: xs, p + 1 => by
    simp [carryOp, propOp, List.replicate_succ, carryOp_propOp_fst xs p]

theorem carryOp_propOp_take (x : Bool) (xs : List Bool) (p : ℕ) :
    (carryOp propOp (x :: xs) (List.replicate p true)).2.take 1 = [(x :: xs).getD p false] := by
  rw [← carryOp_propOp_fst]
  simp only [carryOp, List.take_succ_cons, List.take_zero]
  unfold propOp
  split_ifs <;> rfl

/-! ### The program -/

/-- `2 := 0^w ++ c`. -/
def padP : Prog 7 :=
  .seq (.prim (.copy 2 1)) (.seq (.prim (.copy 3 5)) (.loop 3 (.prim (.cons 2 false))))

/-- `3 := 1^{|X|}`. -/
def mk : Prog 7 := .seq (.prim (.copy 3 2)) (.prim (.carry oneOp 3 3))

/-- One round: shorten the marker, move the bit of `X` after it to the front of tape `6`. -/
def rnd : Prog 7 :=
  .seq (.prim (.tail 3)) (.seq (.prim (.copy 4 2)) (.seq (.prim (.carry propOp 4 3))
    (.seq (.prim (.consHead 6 4)) (.prim (.clear 4)))))

def ext : Prog 7 := .loop 5 rnd

def prog : Prog 7 := .seq phase1 (.seq padP (.seq mk (.seq ext phase4)))

theorem wf : prog.WF := by
  simp [prog, phase1, padP, mk, rnd, ext, phase4, unaryB, unaryBody, Prog.WF, Prog.Preserves,
    Prim.writes]

theorem coinFree : prog.CoinFree := rfl

/-! ### Correctness -/

section Run

variable (w c : ℕ)

/-- The padded word. -/
def X : List Bool := List.replicate w false ++ Wb c

theorem length_X : (X w c).length = w + Nat.size c := by simp [X, length_Wb]

def T2 : Tape.Store 7 := ofList [Wb w, Wb c, X w c, [], [], List.replicate w true]
def T3 : Tape.Store 7 :=
  ofList [Wb w, Wb c, X w c, List.replicate (w + Nat.size c) true, [], List.replicate w true]
def T4 : Tape.Store 7 :=
  ofList [Wb w, Wb c, X w c, List.replicate (Nat.size c) true, [], [], Yf w c]

theorem iterate_cons (b : Bool) : ∀ (n : ℕ) (l : List Bool),
    (fun l => b :: l)^[n] l = List.replicate n b ++ l
  | 0, l => by simp
  | n + 1, l => by
    rw [Function.iterate_succ_apply', iterate_cons b n l, List.replicate_succ, List.cons_append]

theorem run_padP : run padP (S1 w c) = T2 w c := by
  rw [padP, run_seq, run_seq, run_prim, run_prim,
    run_loop_one 3 2 _ (fun l => false :: l) (by decide) (fun s => rfl), iterate_cons]
  funext i; fin_cases i <;> simp [S1, T2, X, Prim.apply]

theorem run_mk : run mk (T2 w c) = T3 w c := by
  funext i; fin_cases i <;> simp [mk, T2, T3, run_prim, Prim.apply, carryOp_oneOp_snd, length_X]

/-- The stores of the reading loop: the marker length and the result so far. -/
def G (a : ℕ × List Bool) : Tape.Store 7 :=
  ofList [Wb w, Wb c, X w c, List.replicate a.1 true, [], [], a.2]

def step (a : ℕ × List Bool) : ℕ × List Bool := (a.1 - 1, (X w c).getD (a.1 - 1) false :: a.2)

theorem hstep (hw : 0 < w) (a : ℕ × List Bool) (v : List Bool) :
    run rnd (Function.update (G w c a) 5 v) = Function.update (G w c (step w c a)) 5 v := by
  obtain ⟨x, xs, hx⟩ : ∃ x xs, X w c = x :: xs := by
    obtain ⟨n, rfl⟩ : ∃ n, w = n + 1 := ⟨w - 1, by omega⟩
    exact ⟨false, _, rfl⟩
  have e : (List.replicate a.1 true).tail = List.replicate (a.1 - 1) true := by
    cases a.1 <;> simp [List.replicate_succ]
  funext i
  fin_cases i <;> simp [rnd, G, step, run_prim, Prim.apply, e, hx, carryOp_propOp_take]

theorem iter_step : ∀ j n, j ≤ n → n ≤ (X w c).length →
    (step w c)^[j] (n, (X w c).drop n) = (n - j, (X w c).drop (n - j))
  | 0, n, _, _ => by simp
  | j + 1, n, hj, hn => by
    rw [Function.iterate_succ_apply', iter_step j n (by omega) hn]
    simp only [step, Prod.mk.injEq]
    refine ⟨by omega, ?_⟩
    rw [show n - (j + 1) = n - j - 1 by omega,
      List.drop_eq_getElem_cons (show n - j - 1 < (X w c).length by omega),
      show n - j - 1 + 1 = n - j by omega, List.getD_eq_getElem]

theorem T3_eq : T3 w c = Function.update (G w c (w + Nat.size c, [])) 5 (List.replicate w true) := by
  funext i; fin_cases i <;> simp [T3, G]

theorem run_ext (hw : 0 < w) : run ext (T3 w c) = T4 w c := by
  rw [T3_eq, ext, run_loop_iter 5 rnd (G w c) (step w c) (fun _ => True)
    (fun a v _ => hstep w c hw a v) (fun _ _ => trivial) _ _ trivial, List.length_replicate]
  have h := iter_step w c w (w + Nat.size c) (by omega) (by rw [length_X])
  rw [show (X w c).drop (w + Nat.size c) = [] by simp [length_X]] at h
  rw [h]
  funext i; fin_cases i <;> simp [T4, G, Yf, X, length_Wb]

theorem run_fin : run phase4 (T4 w c) = ofList [Yf w c] := by
  funext i; fin_cases i <;> simp [phase4, T4, run_prim, Prim.apply]

theorem run_prog (hw : 0 < w) : run prog (S0 w c) = ofList [Component.bitsBE w (c % 2 ^ w)] := by
  rw [prog, run_seq, run1, run_seq, run_padP, run_seq, run_mk, run_seq, run_ext w c hw, run_fin,
    Yf_eq]

end Run

/-! ### Running time -/

/-- A loop of one primitive lengthens the words by at most one bit per round. -/
theorem maxLe_loop_prim {k : ℕ} (i : Fin k) (p : Prim k) (s : Tape.Store k) :
    MaxLe (maxLen s + (s i).length) (.loop i (.prim p)) s := by
  have hit : ∀ j, maxLen ((roundStep i (.prim p))^[j] s) ≤ maxLen s + j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', roundStep, run_prim]
      have h1 := Prim.maxLen_apply p _ ((maxLen_tailAt i _).trans ih)
      have h2 := grow_le p
      omega
  intro j hj
  exact ⟨(hit j).trans (by omega), ((maxLen_tailAt i _).trans (hit j)).trans (by omega)⟩

section Time

variable (w c : ℕ)

/-- The bound used for every sweep. -/
def Mb : ℕ := 2 * L w c + 2

theorem maxLen_T2 : maxLen (T2 w c) ≤ L w c := by
  rw [maxLen_le_iff]; intro i; fin_cases i <;> simp [T2, X, length_Wb, L] <;> omega

theorem maxLen_T3 : maxLen (T3 w c) ≤ L w c := by
  rw [maxLen_le_iff]; intro i; fin_cases i <;> simp [T3, X, length_Wb, L] <;> omega

theorem maxLen_T4 : maxLen (T4 w c) ≤ L w c := by
  rw [maxLen_le_iff]; intro i; fin_cases i <;> simp [T4, X, Yf, length_Wb, L] <;> omega

theorem maxLen_G (n : ℕ) (y : List Bool) (hn : n ≤ w + Nat.size c) (hy : y.length ≤ w) :
    maxLen (G w c (n, y)) ≤ L w c := by
  rw [maxLen_le_iff]; intro i; fin_cases i <;> simp [G, X, length_Wb, L] <;> omega

theorem cnt_padP (M : ℕ) : ComponentMachines.cnt M padP (S1 w c) =
    (2 * M + 3) + ((2 * M + 3) + (1 + if w = 0 then 1 else w * (2 * M + 4 + (2 * (M + 1) + 3)))) := by
  show (2 * (M + 0) + 3) + ((2 * (M + 0) + 3) +
    ComponentMachines.cnt M (.loop 3 _) (run (.prim _) (run (.prim _) (S1 w c)))) = _
  rw [cnt_loop_const M 3 _ _ (R := 2 * (M + 1) + 3) (fun _ _ => rfl)]
  simp [run_prim, Prim.apply, S1]

theorem maxLe_padP : MaxLe (Mb w c) padP (S1 w c) := by
  have h0 := maxLen_S1 w c
  have h1 := Prim.maxLen_apply (.copy 2 1) (S1 w c) h0
  have h2 := Prim.maxLen_apply (.copy 3 5) _ h1
  simp only [Prim.grow, Nat.add_zero] at h1 h2
  refine ⟨h0.trans (by simp only [Mb]; omega), ?_, ?_⟩
  · rw [run_prim]; exact h1.trans (by simp only [Mb]; omega)
  · rw [run_prim, run_prim]
    refine maxLe_mono ?_ (maxLe_loop_prim 3 (.cons 2 false) _)
    have : (Prim.apply (.copy 3 5) (Prim.apply (.copy 2 1) (S1 w c)) 3).length = w := by
      simp [Prim.apply, S1]
    have hw : w ≤ L w c := by simp only [L]; omega
    simp only [Mb]; omega

theorem cnt_rnd (M : ℕ) (Y : Tape.Store 7) : ComponentMachines.cnt M rnd Y = 10 * M + 17 := by
  simp only [rnd, ComponentMachines.cnt, Prim.pad]; ring

theorem maxLe_rnd (M : ℕ) (Y : Tape.Store 7) (h : maxLen Y ≤ M) : MaxLe (M + 1) rnd Y := by
  have h1 := Prim.maxLen_apply (.tail 3) Y h
  have h2 := Prim.maxLen_apply (.copy 4 2) _ h1
  have h3 := Prim.maxLen_apply (.carry propOp 4 3) _ h2
  have h4 := Prim.maxLen_apply (.consHead 6 4) _ h3
  simp only [Prim.grow, Nat.add_zero] at h1 h2 h3 h4
  simp only [rnd, MaxLe, run_prim]
  exact ⟨by omega, by omega, by omega, by omega, by omega⟩

theorem iter_ext (hw : 0 < w) (j : ℕ) (hj : j ≤ w) :
    (roundStep 5 rnd)^[j] (T3 w c) = Function.update
      (G w c (w + Nat.size c - j, (X w c).drop (w + Nat.size c - j)))
      5 ((List.replicate w true).drop j) := by
  rw [T3_eq]
  obtain ⟨-, h⟩ := iter_loop 5 rnd (G w c) (step w c) (fun _ => True)
    (fun a v _ => hstep w c hw a v) (fun _ _ => trivial) (List.replicate w true)
    (w + Nat.size c, []) trivial j
  rw [h]
  have e := iter_step w c j (w + Nat.size c) (by omega) (by rw [length_X])
  rw [show (X w c).drop (w + Nat.size c) = [] by simp [length_X]] at e
  rw [e]

theorem maxLe_ext (hw : 0 < w) : MaxLe (Mb w c) ext (T3 w c) := by
  refine maxLe_mono (show L w c + 1 ≤ Mb w c by simp only [Mb]; omega)
    (maxLe_loop (M := L w c) 5 rnd _ (fun Y hY => maxLe_rnd _ Y hY) (by omega) fun j hj => ?_)
  have hj' : j < w := by simpa [T3] using hj
  rw [iter_ext w c hw j hj'.le]
  refine maxLen_update_le _ _ _ (maxLen_G w c _ _ (by omega) ?_) ?_
  · simp [length_X]; omega
  · simp [L]; omega

theorem cnt_ext (M : ℕ) : ComponentMachines.cnt M ext (T3 w c) =
    1 + if w = 0 then 1 else w * (2 * M + 4 + (10 * M + 17)) := by
  rw [ext, cnt_loop_const M 5 _ _ (fun _ _ => cnt_rnd M _)]
  simp [T3]

theorem ext_lower : w * (w + Nat.size c) ≤ exactTime ext (T3 w c) := by
  have hg := maxGe_of_preserves (c := 2) ext rfl
    (by simp [ext, rnd, Prog.Preserves, Prim.writes]) (T3 w c)
  rw [show (T3 w c 2).length = w + Nat.size c by simp [T3, length_X]] at hg
  have := cnt_le_exactTime _ _ hg
  rw [cnt_ext] at this
  split_ifs at this with h
  · simp [h]
  · nlinarith

theorem prog_bounds (hw : 0 < w) :
    w * (w + Nat.size c) ≤ exactTime prog (S0 w c) ∧
      exactTime prog (S0 w c) ≤ 300 * (w * (L w c + 2)) := by
  have eT : exactTime prog (S0 w c) = exactTime phase1 (S0 w c) + (exactTime padP (S1 w c) +
      (exactTime mk (T2 w c) + (exactTime ext (T3 w c) + exactTime phase4 (T4 w c)))) := by
    rw [prog, exactTime_seq, run1, exactTime_seq, run_padP, exactTime_seq, run_mk, exactTime_seq,
      run_ext w c hw]
  have hl := ext_lower w c
  refine ⟨by omega, ?_⟩
  have hL : L w c ≤ Mb w c := by simp only [Mb]; omega
  have t1 := time1 w c
  have t2 := exactTime_le_cnt _ _ (maxLe_padP w c)
  rw [cnt_padP, if_neg (by omega)] at t2
  have t3 : exactTime mk (T2 w c) ≤ 2 * (2 * Mb w c + 3) := by
    have := exactTime_le_cnt _ _ (maxLe_of_noGrow mk rfl _ ((maxLen_T2 w c).trans hL))
    have hc : ComponentMachines.cnt (Mb w c) mk (T2 w c) = 2 * (2 * Mb w c + 3) := by
      simp only [mk, ComponentMachines.cnt, Prim.pad]; ring
    omega
  have t4 := exactTime_le_cnt _ _ (maxLe_ext w c hw)
  rw [cnt_ext, if_neg (by omega)] at t4
  have t5 : exactTime phase4 (T4 w c) ≤ 7 * (2 * Mb w c + 3) := by
    have := exactTime_le_cnt _ _ (maxLe_of_noGrow phase4 rfl _ ((maxLen_T4 w c).trans hL))
    have hc : ComponentMachines.cnt (Mb w c) phase4 (T4 w c) = 7 * (2 * Mb w c + 3) := by
      simp only [phase4, ComponentMachines.cnt, Prim.pad]; ring
    omega
  have hsw : Nat.size w ≤ w := size_le_self w
  have e1 : 20 * (Nat.size w + w + 1) * (L w c + 2) ≤ 60 * (w * (L w c + 2)) := by
    have : Nat.size w + w + 1 ≤ 3 * w := by omega
    calc 20 * (Nat.size w + w + 1) * (L w c + 2) ≤ 20 * (3 * w) * (L w c + 2) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ this)
      _ = 60 * (w * (L w c + 2)) := by ring
  have e2 : w * (2 * Mb w c + 4 + (2 * (Mb w c + 1) + 3)) = 4 * (w * Mb w c) + 9 * w := by ring
  have e4 : w * (2 * Mb w c + 4 + (10 * Mb w c + 17)) = 12 * (w * Mb w c) + 21 * w := by ring
  have e5 : w * Mb w c = 2 * (w * (L w c + 2)) - 2 * w := by
    simp only [Mb]
    have : w * (2 * L w c + 2) + 2 * w = 2 * (w * (L w c + 2)) := by ring
    omega
  have hQ : w + Mb w c ≤ 3 * (w * (L w c + 2)) := by
    have : 1 * (L w c + 2) ≤ w * (L w c + 2) := Nat.mul_le_mul_right _ hw
    have : w * 1 ≤ w * (L w c + 2) := Nat.mul_le_mul_left _ (by omega)
    have : w ≤ L w c := by simp only [L]; omega
    simp only [Mb]; omega
  rw [e2] at t2
  rw [e4] at t4
  omega

end Time

/-! ### The gated machine -/

/-- A primitive on a blank scratch tape. -/
def triv : Prog 1 := .prim (.clear 0)

def e2 : Fin 1 ↪ Fin 7 := ⟨fun _ => 2, fun _ _ _ => Subsingleton.elim _ _⟩

theorem e2_0 : e2 0 = 2 := rfl

noncomputable def tm : MultiTapeTM 7 Bool (Option ((relay Const prog).State ⊕ triv.State)) :=
  MultiTapeTM.branch 0 (detP (relay Const prog)) ((detP triv).extendTapes e2)

noncomputable def steps (ps : List ℕ) : ℕ :=
  if par ps 0 = 0 then 3 + 1 else exactTime (relay Const prog) (canon Const 7 ps) + 1

theorem exactTime_triv (s : Tape.Store 7) (h : s 2 = []) :
    exactTime triv (fun j => s (e2 j)) = 3 := by
  have hm : maxLen (fun j => s (e2 j)) = 0 :=
    le_antisymm ((maxLen_le_iff _ _).mpr fun j => by show (s 2).length ≤ 0; simp [h]) (Nat.zero_le _)
  simp [triv, exactTime, hm, Prim.pad]

theorem outputStore_eq' (w c : ℕ) :
    Const.outputStore 7 [w, c] (Const.meaning [w, c] [] []) =
      ofList [[], [], Component.bitsBE w (c % 2 ^ w)] := by
  funext i
  fin_cases i <;> simp [Component.outputStore, Component.words, Const, pt, Component.env, Size.eval, par]

theorem implements : (toComponent (MultiTapePTM.ofDeterministic tm : PM 7 _)).Implements Const steps := by
  refine implements_det tm Const steps (fun _ => rfl) fun ps xs hx => ?_
  obtain ⟨w, c, rfl, rfl⟩ := admissible hx
  have hs : Const.inputStore 7 [w, c] [] = S0 w c := SigabaNeo.Circuit.Ops.ConstTM.inputStore_eq w c
  rcases Nat.eq_zero_or_pos w with hw | hw
  · subst hw
    have h0 : Const.inputStore 7 [0, c] [] 0 = [] := by rw [hs]; rfl
    have h2 : Const.inputStore 7 [0, c] [] 2 = [] := by rw [hs]; rfl
    refine ⟨place e2 (Const.inputStore 7 [0, c] [])
      (run triv (fun j => Const.inputStore 7 [0, c] [] (e2 j))), ?_, fun i hi => ?_⟩
    · rw [show steps [0, c] = 3 + 1 by simp [steps, par], ← exactTime_triv _ h2]
      exact detRun_branch_eq h0 (detRun_progE e2 triv trivial rfl _)
    · rw [outputStore_eq']
      by_cases hi2 : i = 2
      · subst hi2
        rw [← e2_0, place_apply_embed]
        simp [triv, run_prim, Prim.apply, ofList, e2_0, Component.bitsBE]
      · have hn : i ∉ Set.range e2 := by rintro ⟨j, rfl⟩; exact hi2 rfl
        rw [place_apply_of_not_mem _ _ _ hn, hs]
        rcases i with ⟨i, hi7⟩
        simp only [List.length_cons, List.length_nil] at hi
        have : i ≠ 2 := fun h => hi2 (Fin.ext h)
        interval_cases i <;> simp_all [S0, ofList]
  have h0 : Const.inputStore 7 [w, c] [] 0 ≠ [] := by
    rw [hs]
    show Wb w ≠ []
    intro h
    have h1 := congrArg List.length h
    rw [length_Wb] at h1
    have h2 := Nat.size_pos.mpr hw
    simp_all
  refine ⟨run (relay Const prog) (Const.inputStore 7 [w, c] []), ?_, fun i hi => ?_⟩
  · rw [show steps [w, c] = exactTime (relay Const prog) (canon Const 7 [w, c]) + 1 by
      simp [steps, par, show w ≠ 0 by omega]]
    exact detRun_branch_ne h0 (detRun_relay Const prog wf coinFree (P := Finset.univ)
      (fun i _ => by simp only [ParamOrBlank, Const, List.length_cons, List.length_nil]; omega)
      (obP_univ prog coinFree) hx)
  · refine run_relay_agree Const (by decide) prog rfl _ _ ?_ i hi
    rw [hs, run_prog w c hw]
    exact (SigabaNeo.Circuit.Ops.ConstTM.outputStore_eq w c).symm

/-- The cost: `w (w + ⌈log₂ c⌉)`. -/
def cost : Size := .mul "w" (.add "w" (.clog2 "c"))

theorem tight : ∃ C, 0 < C ∧ ∀ ps, ps.length = Const.params.length →
    steps ps ≤ C * (cost.eval 0 (Const.env ps) + 1) ∧ cost.eval 0 (Const.env ps) ≤ C * steps ps := by
  refine tight_split Const _ steps (fun ps => par ps 0 = 0) 4 (fun ps hps h0 => ?_)
    ⟨10000, by norm_num, fun ps hps h0 => ?_⟩
  · match ps, hps with
    | [w, c], _ =>
      simp only [par, List.getD_cons_zero] at h0
      subst h0
      simp only [steps, par, List.getD_cons_zero, if_pos, cost, Size.eval]
      exact ⟨by omega, by rw [show Const.env [0, c] "w" = 0 from rfl, Nat.zero_mul]⟩
  · match ps, hps with
    | [w, c], _ =>
      have e1 : Const.env [w, c] "w" = w := rfl
      have e2 : Const.env [w, c] "c" = c := rfl
      simp only [par, List.getD_cons_zero] at h0
      have hw : 0 < w := Nat.pos_of_ne_zero h0
      have hst : steps [w, c] = exactTime (relay Const prog) (canon Const 7 [w, c]) + 1 := by
        simp [steps, par, h0]
      simp only [cost, Size.eval, e1, e2, hst]
      have hr := relay_bounds Const (p := prog) rfl (canon Const 7 [w, c])
      rw [show Const.outputs.length = 1 from rfl,
        show canon Const 7 [w, c] = S0 w c from SigabaNeo.Circuit.Ops.ConstTM.inputStore_eq w c]
        at hr
      rw [show canon Const 7 [w, c] = S0 w c from SigabaNeo.Circuit.Ops.ConstTM.inputStore_eq w c]
      obtain ⟨hl, hu⟩ := prog_bounds w c hw
      have hs1 := clog_le_size c
      have hs2 := size_le_clog c
      have hs3 := size_le_self w
      have hQ : L w c + 2 ≤ 5 * (w + Nat.clog 2 c) := by simp only [L]; omega
      have hm1 := Nat.mul_le_mul_left w hQ
      have hm2 := Nat.mul_le_mul_left w (show w + Nat.clog 2 c ≤ w + Nat.size c by omega)
      have e5 : w * (5 * (w + Nat.clog 2 c)) = 5 * (w * (w + Nat.clog 2 c)) := by ring
      rw [e5] at hm1
      set Z := w * (w + Nat.clog 2 c)
      set Y := w * (L w c + 2)
      constructor <;> omega

end ConstLowBitsTM

/-- **`Const` on column primitives**: `Θ(w (w + ⌈log₂ c⌉))` steps, `4` when `w = 0`. -/
noncomputable def Const.lowBitsTM : Impl Const where
  label := "tm"
  cost := ConstLowBitsTM.cost
  steps := ConstLowBitsTM.steps
  size := 6 * Fintype.card (Option ((relay Const ConstLowBitsTM.prog).State ⊕
      ConstLowBitsTM.triv.State)) * 3 ^ 7 *
    ComponentMachine.entryBits 7 (Fintype.card (Option ((relay Const ConstLowBitsTM.prog).State ⊕
      ConstLowBitsTM.triv.State)))
  shaped := Const.shaped
  machine := ⟨_, ConstLowBitsTM.implements, by decide, le_of_eq (descLen_toComponent _)⟩
  tight := ConstLowBitsTM.tight

end SigabaNeo.Circuit.Ops

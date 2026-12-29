import SigabaNeoStd.Circuit.Ops.Const
import SigabaNeoStd.Circuit.Ops.PortWrite
import SigabaNeoStd.Machines.Prog.Stream

/-!
# Writing a length into a word region

Reuse the unary dimensions and output template of `PortWrite`. Shift the input length into
a register of width `w`, then stream that register and zeros into the `c w` output bits.
If either dimension is zero the machine hides both parameter tapes, so it sees an empty
region without traversing the other dimension.
-/

namespace SigabaNeo.Circuit.Ops

open SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.Circuit.Ops.PortTM

namespace LenRegionTM

open PortWriteTM (S0 tmpl fin eF eD)
open ConstTM (Wb step3)

def shift : Prog 24 :=
  seq (ifBit 12 (prim (.snoc 21 true)) (prim (.snoc 21 false)))
    (seq (prim (.tail 21)) (prim (.tail 12)))

def pass (i : Fin 24) : Prog 24 := seq (prim (.copy 17 i)) (loop 17 shift)

def template : Prog 24 := seq (unaryB 0 7 8 10 9) (seq (unaryB 1 7 8 11 9) tmpl)

def loadLength : Prog 24 := seqs (prim (.copy 12 3)) [prim (.copy 21 11), setZero 21]
def loadRegion : Prog 24 := seq (prim (.copy 12 21)) (prim (.copy 21 23))

def pre : Prog 24 :=
  seqs template [loadLength, pass 3, loadRegion, pass 23]

def prog : Prog 24 := seq pre fin

/-- State after producing the zero template. The two registers hold the source and destination
of the next shift. -/
def regs (c w W : ℕ) (K : List Bool) (a : List Bool × List Bool) : Tape.Store 24 :=
  ofList [Wb c, Wb w, Wb W, K, [], [], [], [], [], [], List.replicate c true,
    List.replicate w true, a.1, [], [], [], [], [], [], [], [], a.2, [], List.replicate (c * w) false]

abbrev start (c w W : ℕ) (K : List Bool) : Tape.Store 24 := S0 (Wb c) (Wb w) (Wb W) K [] []

section Run

variable (c w W : ℕ) (K : List Bool)

theorem run_template : run template (start c w W K) = regs c w W K ([], []) := by
  rw [template, start, run_seq, PortWriteTM.run_uC, run_seq, PortWriteTM.run_uw,
    PortWriteTM.run_tmpl']
  simp only [Wb, bitsVal_bitsBE_size]
  rfl

theorem run_loadLength : run loadLength (regs c w W K ([], [])) =
    regs c w W K (K, List.replicate w false) := by
  funext i
  fin_cases i <;> simp [loadLength, seqs, run_prim, regs, Prim.apply]

theorem run_loadRegion (a : List Bool × List Bool) :
    run loadRegion (regs c w W K a) = regs c w W K (a.2, List.replicate (c * w) false) := by
  funext i
  fin_cases i <;> simp [loadRegion, run_prim, regs, Prim.apply]

theorem run_shift (a : List Bool × List Bool) (v : List Bool) :
    run shift (Function.update (regs c w W K a) 17 v) =
      Function.update (regs c w W K (step3 a)) 17 v := by
  obtain ⟨R, Y⟩ := a
  simp only [shift, run_seq, run_ifBit, run_prim]
  have h : Function.update (regs c w W K (R, Y)) 17 v 12 = R := by simp [regs]
  rw [h]
  cases hb : hd R <;> (funext i; fin_cases i <;> simp [regs, step3, Prim.apply, hb])

theorem run_pass (i : Fin 24) (a : List Bool × List Bool) :
    run (pass i) (regs c w W K a) =
      regs c w W K (step3^[(regs c w W K a i).length] a) := by
  rw [pass, run_seq, run_prim, Prim.apply,
    run_loop_iter 17 shift (regs c w W K) step3 (fun _ => True)
      (fun a v _ => run_shift c w W K a v) (fun _ _ => trivial) _ _ trivial]
  exact Function.update_eq_self 17 _

theorem shift_result (n : ℕ) (x y : List Bool) :
    (step3^[n] (x, y)).2 = (y ++ takeD n x).drop n := by
  induction n generalizing x y with
  | zero => simp [takeD]
  | succ n ih =>
    rw [Function.iterate_succ_apply]
    simp only [step3]
    rw [ih, ← List.tail_append_of_ne_nil (by simp : y ++ [hd x] ≠ []), ← List.drop_one,
      List.drop_drop]
    simp [takeD, Nat.add_comm]

def field (w : ℕ) (K : List Bool) := (List.replicate w false ++ K).drop K.length

theorem run_pass1 : run (pass 3) (regs c w W K (K, List.replicate w false)) =
    regs c w W K ([], field w K) := by
  rw [run_pass, show regs c w W K (K, List.replicate w false) 3 = K from rfl, ConstTM.iter3]
  rfl

theorem run_end (a : List Bool × List Bool) :
    run fin (regs c w W K a) = ofList [a.2] := by
  funext i
  fin_cases i <;> simp [fin, seqs, run_prim, regs, Prim.apply]

theorem run_prog : run prog (start c w W K) = ofList [takeD (c * w) (field w K)] := by
  simp only [prog, pre, seqs, run_seq, run_template, run_loadLength, run_pass1, run_loadRegion,
    run_pass c w W K 23, run_end]
  change ofList [(step3^[(List.replicate (c * w) false).length]
    (field w K, List.replicate (c * w) false)).2] = _
  rw [shift_result, List.drop_left, List.length_replicate]

theorem field_eq (k : ℕ) (hk : k < 2 ^ W) :
    field w (Component.bitsBE W k) = Component.bitsBE w (k % 2 ^ w) := by
  refine eq_bitsBE (by simp [field]) ?_
  rw [field, ConstTM.bitsVal_drop_mod, ConstTM.bitsVal_replicate_false_append,
    bitsVal_bitsBE, Nat.mod_eq_of_lt hk]
  simp

/-- A truncated length word followed by zero words, including the empty region. -/
theorem encode (k : ℕ) :
    ((List.range c).map fun i => if i = 0 then k % 2 ^ w else 0).flatMap (Component.bitsBE w) =
      takeD (c * w) (Component.bitsBE w (k % 2 ^ w)) := by
  induction c with
  | zero => simp [takeD]
  | succ c ih =>
    cases c with
    | zero => simp [takeD_of_length' (Component.length_bitsBE w (k % 2 ^ w))]
    | succ c =>
      rw [List.range_succ, List.map_append, List.flatMap_append, ih,
        Nat.succ_mul (c + 1) w, takeD_add ((c + 1) * w) w]
      rw [List.drop_eq_nil_of_le (by rw [Component.length_bitsBE]; exact Nat.le_mul_of_pos_left _ (Nat.succ_pos c))]
      simp [takeD_nil, PortWriteTM.bitsBE_zero]

theorem inputs (k : ℕ) : LenRegion.inputStore 24 [c, w, W] [[k]] = start c w W (Component.bitsBE W k) := by
  funext i
  fin_cases i <;> simp [Component.inputStore, Component.words, LenRegion, pt, Component.env, Size.eval, List.lookup,
    start, S0, Wb]

theorem outputs (k : ℕ) :
    LenRegion.outputStore0 24 [c, w, W] (LenRegion.meaning [c, w, W] [[k]] []) =
      ofList [takeD (c * w) (Component.bitsBE w (k % 2 ^ w))] := by
  rw [← encode]
  funext i
  fin_cases i <;> simp [Component.outputStore0, Component.words, LenRegion, pt, Component.env, Size.eval, List.lookup,
    par, port, elem]

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : LenRegion.Admissible ps xs) :
    ∃ c w W k, ps = [c, w, W] ∧ xs = [[k]] ∧ k < 2 ^ W := by
  obtain ⟨hl, ⟨hxl, hs⟩, _⟩ := h
  match ps, xs, hl, hxl with
  | [c, w, W], [x], _, _ =>
    simp [LenRegion, Component.env, pt, Size.eval, List.lookup] at hs
    obtain ⟨k, rfl⟩ := List.length_eq_one_iff.mp hs.1
    have hk := hs.2
    exact ⟨c, w, W, k, rfl, rfl, by simpa using hk⟩

end Run

theorem wf : prog.WF := wf_of_wfB rfl
theorem coinFree : prog.CoinFree := rfl

theorem obp : ObP PortWriteTM.P pre := by
  simp only [pre, template, seqs]
  refine .seq (.seq (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide))
    (.seq (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide)) ?_)) ?_
  · simp only [tmpl, PortWriteTM.ob]
    obp_tac
  · refine ObP.of_obl ?_ rfl fun t ht => ?_
    · simp only [loadLength, loadRegion, seqs, pass, shift, setZero]
      repeat' first
        | apply Obl.prim
        | apply Obl.seq
        | apply Obl.loop
        | (apply Obl.ifBit <;> [skip; skip; rfl])
    · simp only [PortWriteTM.P, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl | rfl <;> exact preserves_of_preservesB rfl

theorem public_params : ∀ i ∈ PortWriteTM.P, ParamOrBlank LenRegion i.val := by
  intro i hi
  simp only [PortWriteTM.P, Finset.mem_insert, Finset.mem_singleton] at hi
  rcases hi with rfl | rfl | rfl <;> simp [ParamOrBlank, LenRegion]

/-! ### Physical tapes and the empty-region branch -/

def lifted := relayC LenRegion prog

noncomputable def tm :
    Turing.MultiTapeTM 26 Bool (Option (Option (lifted.State ⊕ lifted.State) ⊕ lifted.State)) :=
  Turing.MultiTapeTM.branch 0
    (Turing.MultiTapeTM.branch 1 ((Exact.detOf (compile lifted)).extendTapes eF)
      ((Exact.detOf (compile lifted)).extendTapes eD))
    ((Exact.detOf (compile lifted)).extendTapes eD)

def time (c w W : ℕ) : ℕ := exactTime lifted (start c w W (Component.bitsBE W 0))

def steps : List ℕ → ℕ
  | [c, w, W] =>
    if c = 0 then time 0 0 W + 1
    else if w = 0 then time 0 0 W + 2
    else time c w W + 2
  | _ => 0

theorem time_value (c w W k : ℕ) (hk : k < 2 ^ W) :
    exactTime lifted (start c w W (Component.bitsBE W k)) = time c w W := by
  have ha : LenRegion.Admissible [c, w, W] [[k]] := by
    refine ⟨rfl, ⟨rfl, ?_⟩, rfl⟩
    simp [LenRegion, pt, Component.env, Size.eval, List.lookup, hk]
  have hz : canon LenRegion 24 [c, w, W] = start c w W (Component.bitsBE W 0) := inputs _ _ _ 0
  rw [time, ← inputs, ← hz]
  exact exactTime_relayC_congr LenRegion prog
    (exactTime_seq_canon _ public_params obp PortWriteTM.obp_fin _ _ ha)
    (sameLens_seq_canon _ public_params obp PortWriteTM.obp_fin _ _ ha)

theorem implements :
    (toComponent (Turing.MultiTapePTM.ofDeterministic tm :
      PM 26 (Option (Option (lifted.State ⊕ lifted.State) ⊕ lifted.State)))).Implements
        LenRegion steps := by
  refine implements_det tm LenRegion steps (fun _ => rfl) fun ps xs hx => ?_
  obtain ⟨c, w, W, k, rfl, rfl, hk⟩ := admissible hx
  let s := LenRegion.inputStore 26 [c, w, W] [[k]]
  have blank (i : Fin 26) (hi : 24 ≤ i.val) : s i = [] := by
    simp only [s, Component.inputStore, List.getD_eq_getElem?_getD]
    rw [List.getElem?_eq_none (by simp [Component.words, LenRegion]; omega)]
    rfl
  have heF : (fun j => s (eF j)) = start c w W (Component.bitsBE W k) := by
    rw [← inputs]
    funext j
    simp [s, Component.inputStore, PortWriteTM.eF_val]
  have heD : (fun j => s (eD j)) = start 0 0 W (Component.bitsBE W k) := by
    funext j
    fin_cases j <;> simp [s, Component.inputStore, Component.words, LenRegion, pt, Component.env, Size.eval,
      List.lookup, PortWriteTM.eD_val, start, S0, Wb] <;> rfl
  have runD := detRun_progE eD lifted (wf_relayC _ wf) (coinFree_relayC _ coinFree) s
  rw [heD, time_value _ _ _ _ hk] at runD
  have outD (h : c * w = 0) (i : Fin 26) (hi : [c, w, W].length ≤ i.val) :
      place eD s (run lifted (start 0 0 W (Component.bitsBE W k))) i =
        LenRegion.outputStore 26 [c, w, W] (LenRegion.meaning [c, w, W] [[k]] []) i := by
    refine place_hideLow_relayC LenRegion (k := 24) (m := 2) (d := 2) le_rfl
      (by decide) (by decide) (by decide) prog rfl _ _ blank _ ?_ i hi
    rw [run_prog, outputs, h]
    rfl
  have hc0 : s 0 = Wb c := rfl
  have hw0 : s 1 = Wb w := rfl
  by_cases hc : c = 0
  · refine ⟨_, ?_, outD (by rw [hc, Nat.zero_mul])⟩
    rw [steps, ite_eq_left hc]
    exact detRun_branch_eq (hc0.trans (by rw [hc]; rfl)) runD
  have hne : s 0 ≠ [] := by rw [hc0, Wb, Ne, PortWriteTM.bitsBE_size_eq_nil]; exact hc
  by_cases hw : w = 0
  · refine ⟨_, ?_, outD (by rw [hw, Nat.mul_zero])⟩
    rw [steps, ite_eq_right hc, ite_eq_left hw]
    exact detRun_branch_ne hne (detRun_branch_eq (hw0.trans (by rw [hw]; rfl)) runD)
  · have runF := detRun_progE eF lifted (wf_relayC _ wf) (coinFree_relayC _ coinFree) s
    rw [heF, time_value _ _ _ _ hk] at runF
    have hnw : s 1 ≠ [] := by rw [hw0, Wb, Ne, PortWriteTM.bitsBE_size_eq_nil]; exact hw
    refine ⟨_, ?_, fun i hi => place_hideLow_relayC LenRegion (k := 24) (m := 0) (d := 2)
      (by decide) (by decide) (by decide) (by decide) prog rfl _ _ blank
      (start c w W (Component.bitsBE W k)) (by rw [run_prog, field_eq _ _ _ hk, outputs]) i hi⟩
    rw [steps, ite_eq_right hc, ite_eq_right hw]
    exact detRun_branch_ne hne (detRun_branch_ne hnw runF)

/-! ### Running time -/

theorem pass_bounds (i : Fin 24) (s : Tape.Store 24) {B : ℕ} (hs : maxLen s ≤ B)
    (hp : (pass i).Preserves i) :
    (s i).length ^ 2 ≤ exactTime (pass i) s ∧
      exactTime (pass i) s ≤ 100 * (B + 1) ^ 2 := by
  constructor
  · have h := cnt_le_exactTime _ _ (maxGe_of_preserves (pass i) rfl hp s)
    have cntS (M : ℕ) (t : Tape.Store 24) :
        ComponentMachines.cnt M shift t = 1 + (2 * (M + 1) + 3) + (2 * M + 3 + (2 * M + 3)) := by
      simp [shift, ComponentMachines.cnt, Prim.pad]
    refine le_trans ?_ h
    rw [pass, ComponentMachines.cnt, cnt_loop_const _ _ _ _ (fun _ _ => cntS _ _)]
    simp only [run_prim, Prim.apply, Function.update_self]
    split
    · rename_i h0
      simp [h0]
    · nlinarith
  · refine (exactTime_le_timeBound (pass i) rfl B s hs).trans ?_
    have hg : lenBound shift = (· + 1) := by
      funext L
      simp [shift, lenBound, Prim.grow]
    have he : (Finset.range B).sup (fun j => roundTime (timeBound shift)
        ((lenBound shift)^[j] B)) ≤ 30 * (B + 1) := by
      refine Finset.sup_le fun j hj => ?_
      have hj' := Finset.mem_range.mp hj
      rw [hg, ConstTM.iterate_add_one]
      simp [roundTime, shift, timeBound, lenBound, Prim.pad, Prim.grow]
      omega
    simp only [pass, timeBound, lenBound, Prim.grow, Nat.add_zero, Prim.pad]
    nlinarith [Nat.mul_le_mul_left B he]

section Bounds

variable (c w W : ℕ) (K : List Bool)

theorem run_pass2 (hw : w ≤ c * w) :
    run (pass 23) (regs c w W K (field w K, List.replicate (c * w) false)) =
      regs c w W K ([], takeD (c * w) (field w K)) := by
  have fst (n : ℕ) (x y : List Bool) : (step3^[n] (x, y)).1 = x.drop n := by
    induction n generalizing x y with
    | zero => simp
    | succ n ih =>
      rw [Function.iterate_succ_apply', step3, ih, List.tail_drop]
  rw [run_pass]
  congr 1
  apply Prod.ext
  · rw [fst]
    apply List.drop_eq_nil_of_le
    change (field w K).length ≤ (List.replicate (c * w) false).length
    simpa [field] using hw
  · change (step3^[(List.replicate (c * w) false).length] (_, List.replicate (c * w) false)).2 = _
    rw [shift_result, List.drop_left, List.length_replicate]

theorem template_upper (hc : c ≤ c * w) (hw : w ≤ c * w) (hk : K.length = W) :
    exactTime template (start c w W K) ≤ 20000 * (c * w + W + 1) ^ 2 := by
  have h := PortWriteTM.time_upper (Wb c) (Wb w) (Wb W) K [] []
    (by simp [Wb, bitsVal_bitsBE_size, size_le_self])
    (by simp [Wb, bitsVal_bitsBE_size, size_le_self])
  rw [PortWriteTM.exactTime_prog_eq] at h
  simp only [Wb, Component.length_bitsBE, bitsVal_bitsBE_size, hk, List.length_nil, Nat.add_zero] at h
  apply le_trans _ (h.trans ?_)
  · simp only [template, exactTime_seq', run_seq, start, Wb]
    omega
  · have h1 := size_le_self c
    have h2 := size_le_self w
    have h3 := size_le_self W
    have a : c + w + c * w + 1 ≤ 3 * (c * w + W + 1) := by omega
    have b : Nat.size c + Nat.size w + Nat.size W + W + c + w + c * w + 1 ≤
        5 * (c * w + W + 1) := by omega
    nlinarith [Nat.mul_le_mul a b]

private theorem add_sq_bound (x y : ℕ) : (x + y) ^ 2 ≤ 2 * (x ^ 2 + y ^ 2) := by
  rcases le_total x y with h | h
  · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith
  · obtain ⟨z, rfl⟩ := Nat.exists_eq_add_of_le h
    nlinarith

set_option maxHeartbeats 1200000 in
theorem prog_bounds (hc : c ≤ c * w) (hw : w ≤ c * w) (hk : K.length = W) :
    let T := exactTime prog (start c w W K)
    T ≤ 30000 * (c * w + W + 1) ^ 2 ∧ (c * w + W + 1) ^ 2 ≤ 4 * T := by
  let B := c * w + W
  have leR (x y : List Bool) (hx : x.length ≤ B) (hy : y.length ≤ B) :
      maxLen (regs c w W K (x, y)) ≤ B := by
    have := size_le_self c
    have := size_le_self w
    have := size_le_self W
    apply maxLen_ofList_le
    simp [Wb, hk]
    unfold B at *
    omega
  have H := template_upper c w W K hc hw hk
  have ylen : (field w K).length = w := by simp [field]
  have h1 := exactTime_le_timeBound loadLength rfl B _
    (leR [] [] (Nat.zero_le _) (Nat.zero_le _))
  have h2 := pass_bounds 3 _ (leR K (List.replicate w false)
    (by simp [hk, B]) (by simp [B]; omega)) (preserves_of_preservesB rfl)
  have h3 := exactTime_le_timeBound loadRegion rfl B _
    (leR [] (field w K) (Nat.zero_le _) (by rw [ylen]; unfold B; omega))
  have h4 := pass_bounds 23 _ (leR (field w K) (List.replicate (c * w) false)
    (by rw [ylen]; unfold B; omega) (by simp [B])) (preserves_of_preservesB rfl)
  have h5 := exactTime_le_timeBound fin rfl B _
    (leR [] (takeD (c * w) (field w K)) (Nat.zero_le _) (by simp [B]))
  have lo := le_exactTime_seq_left (prim (.copy 12 3))
    (seq (prim (.copy 21 11)) (setZero 21)) (regs c w W K ([], []))
  change _ ≤ exactTime loadLength _ at lo
  rw [exactTime_prim] at lo
  conv_rhs at h1 => dsimp only [timeBound, loadLength, seqs, setZero, lenBound, Prim.pad, Prim.grow]
  conv_rhs at h3 => dsimp only [timeBound, loadRegion, lenBound, Prim.pad, Prim.grow]
  conv_rhs at h5 => dsimp only [timeBound, fin, seqs, lenBound, Prim.pad, Prim.grow]
  rw [show regs c w W K (K, List.replicate w false) 3 = K from rfl, hk] at h2
  rw [show regs c w W K (field w K, List.replicate (c * w) false) 23 =
    List.replicate (c * w) false from rfl, List.length_replicate] at h4
  simp only [prog, pre, seqs, exactTime_seq', run_seq, run_template, run_loadLength, run_pass1,
    run_loadRegion, run_pass2 c w W K hw]
  dsimp only [B] at h1 h2 h3 h4 h5
  have hsq := add_sq_bound (c * w + W) 1
  have hsq' := add_sq_bound (c * w) W
  have hi : c * w + W + 1 ≤ (c * w + W + 1) ^ 2 := Nat.le_self_pow (by decide) _
  constructor <;> omega

end Bounds

def cost : Size := .mul (.add (.mul "c" "w") "W") (.add (.mul "c" "w") "W")

theorem time_bounds (c w W : ℕ) (hc : c ≤ c * w) (hw : w ≤ c * w) :
    time c w W ≤ 3600000 * (c * w + W + 1) ^ 2 ∧
      (c * w + W + 1) ^ 2 ≤ 4 * time c w W := by
  have h := prog_bounds c w W (Component.bitsBE W 0) hc hw (Component.length_bitsBE _ _)
  have hi := exactTime_relayC_le LenRegion (p := prog) rfl (start c w W (Component.bitsBE W 0))
  have lo := le_exactTime_relayC LenRegion prog (start c w W (Component.bitsBE W 0))
  rw [show LenRegion.outputs.length = 1 from rfl] at hi
  unfold time lifted
  dsimp only at h
  constructor <;> omega

theorem tight : ∃ C, 0 < C ∧ ∀ ps, ps.length = LenRegion.params.length →
    steps ps ≤ C * (cost.eval 0 (LenRegion.env ps) + 1) ∧
      cost.eval 0 (LenRegion.env ps) ≤ C * steps ps := by
  refine ⟨10000000, by decide, fun ps hp => ?_⟩
  match ps, hp with
  | [c, w, W], _ =>
    have t : steps [c, w, W] ≤ 3600000 * (c * w + W + 1) ^ 2 + 2 ∧
        (c * w + W + 1) ^ 2 ≤ 4 * steps [c, w, W] := by
      rw [steps]
      by_cases hc : c = 0
      · subst c
        have h := time_bounds 0 0 W le_rfl le_rfl
        simp only [Nat.zero_mul, Nat.zero_add, ite_true] at h ⊢
        omega
      by_cases hw : w = 0
      · subst w
        have h := time_bounds 0 0 W le_rfl le_rfl
        simp only [hc, Nat.mul_zero, Nat.zero_add, ite_true, ite_false] at h ⊢
        omega
      have h := time_bounds c w W (Nat.le_mul_of_pos_right _ (by omega))
        (Nat.le_mul_of_pos_left _ (by omega))
      simp only [hc, hw, ite_false]
      omega
    rw [show cost.eval 0 (LenRegion.env [c, w, W]) = (c * w + W) * (c * w + W) from rfl]
    generalize c * w + W = x at t ⊢
    constructor <;> nlinarith [Nat.le_self_pow (by decide : 2 ≠ 0) x]

end LenRegionTM

/-- Length and zero padding on a tape, in quadratic time in the total input and output bits. -/
def LenRegion.tm : Impl LenRegion where
  label := "tm"
  cost := LenRegionTM.cost
  steps := LenRegionTM.steps
  size := 6 * (LenRegionTM.lifted.size + LenRegionTM.lifted.size + 1 + LenRegionTM.lifted.size + 1) *
    3 ^ 26 * ComponentMachine.entryBits 26
      (LenRegionTM.lifted.size + LenRegionTM.lifted.size + 1 + LenRegionTM.lifted.size + 1)
  machine := ⟨_, LenRegionTM.implements, by decide, by
    rw [descLen_toComponent, Fintype.card_option, Fintype.card_sum, Fintype.card_option,
      Fintype.card_sum, card_state]⟩
  shaped := LenRegion.shaped
  tight := LenRegionTM.tight

end SigabaNeo.Circuit.Ops

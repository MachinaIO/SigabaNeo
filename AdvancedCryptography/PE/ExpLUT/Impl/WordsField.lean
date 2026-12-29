import PE.ExpLUT.RunStepShape
import PE.ExpLUT.Impl.WordsFieldComponent

/-!
# `Field` on column primitives

The machine of `Field⟨L, Wl, n, j, M, x⟩` (`FieldTM.prog`, see `WordsFieldBody`): one round of a
streaming decoder per bit of `w`, then a left shift of the field over `M` rounds. Every round sweeps
all words, among them `w` (`L` bits), `1^M`, the cut and the counters, so the time is
`Θ((L + M + 1) (L + M + Wl + log n + log j + log x + 1))`.
-/

namespace AdvancedCryptography.ExpLUT.Arch

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.ExpLUTWords FieldSpec

namespace FieldTM

theorem wf : prog.WF := wf_of_wfB rfl
theorem coinFree : prog.CoinFree := rfl
theorem charges : prog.charges = true := rfl
theorem f1_pre : F1 pre := rfl
theorem f1_rest : F1 rest := rfl
theorem loopFree_body : loopFreeB body = true := rfl
theorem loopFree_rot : loopFreeB rot = true := rfl

theorem obl_body : body.Obl := by unfold body; oblTac
theorem obl_rot : rot.Obl := by unfold rot; oblTac

/-- The tapes that agree on all inputs and steer `unaryB`. -/
def PP : Finset (Fin 34) := {4, 29}

theorem obp : ObP PP prog := by
  unfold prog rest pre una mid okP outP
  simp only [seqs]
  refine .seq ?_ (.seq (obp_unaryB (by decide) (by decide) (by decide) (by decide) (by decide)) ?_)
  · obp_tac
  · refine .seq (by obp_tac) (.seq (.loop _ (ObP.of_obl obl_body rfl ?_)) (.seq (by obp_tac)
      (.seq (.loop _ (ObP.of_obl obl_rot rfl ?_)) (.seq (ObP.of_obl (obl_condCarry _ _ _ _ _) rfl ?_)
        (.seq (ObP.of_obl (obl_condCarry _ _ _ _ _) rfl ?_) (by obp_tac))))))
    all_goals
      intro t ht
      simp only [PP, Finset.mem_insert, Finset.mem_singleton] at ht
      rcases ht with rfl | rfl <;> exact preserves_of_preservesB rfl

/-! ### Running time -/

theorem implements :
    (toComponent (progM (relay Field prog))).Implements Field
      fun ps => exactTime (relay Field prog) (canon Field 34 ps) :=
  implements_prog Field prog wf coinFree (P := PP)
    (fun i hi => by
      simp only [PP, Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> simp [ParamOrBlank, Field])
    obp (fun _ => rfl) (by simp [Field]) fun _ _ hx => run_prog_eq hx

/-- The bound on every word. -/
def B (L Wl n j M x : ℕ) : ℕ := L + M + Wl + Nat.size n + Nat.size j + Nat.size x + 1

theorem canon_eq (L Wl n j M x : ℕ) :
    canon Field 34 [L, Wl, n, j, M, x] =
      ofList (l0 (Component.bitsBE (Nat.size L) L) (Component.bitsBE (Nat.size Wl) Wl) (Component.bitsBE (Nat.size n) n)
        (Component.bitsBE (Nat.size j) j) (Component.bitsBE (Nat.size M) M) (Component.bitsBE (Nat.size x) x)
        (natsToBits (List.replicate L 0)) (Component.bitsBE Wl 0)) := by
  rw [canon, show Field.zeroInputs [L, Wl, n, j, M, x] = [List.replicate L 0, [0]] by
    simp [Component.zeroInputs, Field, pt, Component.env, Size.eval, List.lookup], inputStore_eq,
    Ops.flatMap_bitsBE_one (by simp)]

theorem cntU_body (b : ℕ) : cntU b body ≤ 100 * b + 300 := by
  simp only [cntU, body, seqs, condCarry, condPush, condDec, push, sin, Prim.pad]
  omega

theorem cntU_rot (b : ℕ) : cntU b rot ≤ 10 * b + 30 := by
  simp only [cntU, rot, Prim.pad]
  omega

theorem cntU_pre (b : ℕ) : cntU b pre ≤ 100 * b + 300 := by
  simp only [cntU, pre, seqs, Prim.pad]
  omega

theorem cntU_mid (b : ℕ) : cntU b mid ≤ 10 * b + 30 := by
  simp only [cntU, mid, seqs, Prim.pad]
  omega

theorem cntU_okP (b : ℕ) : cntU b okP ≤ 100 * b + 300 := by
  simp only [cntU, okP, seqs, Prim.pad]
  omega

theorem cntU_outP (b : ℕ) : cntU b outP ≤ 100 * b + 300 := by
  simp only [cntU, outP, seqs, condCarry, Prim.pad]
  omega

theorem run_main' (c : Cs) (m : MS) (w : List Bool) :
    run (.loop 8 body) (Function.update (G c m) 8 w) = G c ((mstep c)^[w.length] m) := by
  rw [run_loop_iter (σ := MS) 8 body (G c) (mstep c) (fun _ => True)
    (fun a w _ => run_body c a w) (fun _ _ => trivial) w m trivial, update_G]
  rfl

/-- The time of a loop, from below, through a preserved tape `t`. -/
theorem loop_ge (b : Prog 34) (t : Fin 34) (hp : (Prog.loop 8 b).Preserves t)
    (hc : (Prog.loop 8 b).CoinFree) (s : Tape.Store 34) :
    (s 8).length * (2 * (s t).length + 4) ≤ exactTime (.loop 8 b) s :=
  (cnt_loop_ge _ 8 b s).trans (cnt_le_exactTime _ s (maxGe_of_preserves _ hc hp s))

section
variable (a0 a1 a2 a3 a4 a5 W Lb : List Bool)

/-- The time, split at the segments. -/
theorem exactTime_split :
    exactTime prog (ofList (l0 a0 a1 a2 a3 a4 a5 W Lb) : Tape.Store 34) =
      exactTime pre (ofList (l0 a0 a1 a2 a3 a4 a5 W Lb)) +
        (exactTime una (ofList (l1 a0 a1 a2 a3 a4 a5 W Lb)) +
          exactTime rest (run una (ofList (l1 a0 a1 a2 a3 a4 a5 W Lb)))) := by
  simp only [prog, seqs, exactTime_seq, run_seq, run_pre]

/-- The state before the rounds. -/
abbrev s3 : Tape.Store 34 :=
  Function.update (G (c0 a0 a1 a2 a3 a4 a5 W Lb) (m0 a2 a3 a4 W Lb)) 8 W

/-- The state before the shifts. -/
abbrev s5 : Tape.Store 34 :=
  let c := c0 a0 a1 a2 a3 a4 a5 W Lb
  let m := (mstep c)^[W.length] (m0 a2 a3 a4 W Lb)
  ofList (Hl c m (okv c m) m.y m.q c.u)

theorem rest_split :
    exactTime rest (run una (ofList (l1 a0 a1 a2 a3 a4 a5 W Lb))) =
      exactTime mid (run una (ofList (l1 a0 a1 a2 a3 a4 a5 W Lb))) +
        (exactTime (.loop 8 body) (s3 a0 a1 a2 a3 a4 a5 W Lb) +
          (exactTime okP (run (.loop 8 body) (s3 a0 a1 a2 a3 a4 a5 W Lb)) +
            (exactTime (.loop 8 rot) (s5 a0 a1 a2 a3 a4 a5 W Lb) +
              exactTime outP (run (.loop 8 rot) (s5 a0 a1 a2 a3 a4 a5 W Lb))))) := by
  have h := run_setup a0 a1 a2 a3 a4 a5 W Lb
  simp only [seqs, run_seq, run_pre] at h
  simp only [rest, seqs, exactTime_seq, run_seq, h, run_main', run_okP]

theorem cnt_rest (b : ℕ) :
    cnt b rest (run una (ofList (l1 a0 a1 a2 a3 a4 a5 W Lb))) ≤
      (10 * b + 30) + (2 + W.length * (2 * b + 4 + (100 * b + 300))) + (100 * b + 300) +
        (2 + bitsVal a4 * (2 * b + 4 + (10 * b + 30))) + (100 * b + 300) := by
  have h := run_setup a0 a1 a2 a3 a4 a5 W Lb
  simp only [seqs, run_seq, run_pre] at h
  simp only [rest, seqs, cnt.eq_3, run_seq, h, run_main', run_okP]
  have e1 := cnt_le_cntU b mid rfl (run una (ofList (l1 a0 a1 a2 a3 a4 a5 W Lb)))
  have e2 := cnt_loop_le b 8 body (s3 a0 a1 a2 a3 a4 a5 W Lb) (R := 100 * b + 300)
    fun j _ => (cnt_le_cntU b body rfl _).trans (cntU_body b)
  have e3 := cnt_le_cntU b okP rfl (G (c0 a0 a1 a2 a3 a4 a5 W Lb)
    ((mstep (c0 a0 a1 a2 a3 a4 a5 W Lb))^[W.length] (m0 a2 a3 a4 W Lb)))
  have e4 := cnt_loop_le b 8 rot (s5 a0 a1 a2 a3 a4 a5 W Lb) (R := 10 * b + 30)
    fun j _ => (cnt_le_cntU b rot rfl _).trans (cntU_rot b)
  have e5 := cnt_le_cntU b outP rfl (run (.loop 8 rot) (s5 a0 a1 a2 a3 a4 a5 W Lb))
  have l3 : (s3 a0 a1 a2 a3 a4 a5 W Lb) 8 = W := by simp [s3]
  have l5 : (s5 a0 a1 a2 a3 a4 a5 W Lb) 8 = List.replicate (bitsVal a4) true := by
    simp [s5, Hl, c0]
  rw [l3] at e2
  rw [l5, List.length_replicate] at e4
  have := cntU_mid b
  have := cntU_okP b
  have := cntU_outP b
  dsimp only [s3, s5] at e2 e4 e5
  omega

theorem time_le (b : ℕ) (hb : 1 ≤ b) (hs0 : maxLen (ofList (l0 a0 a1 a2 a3 a4 a5 W Lb) : Tape.Store 34) ≤ b)
    (hs1 : maxLen (ofList (l1 a0 a1 a2 a3 a4 a5 W Lb) : Tape.Store 34) ≤ b)
    (hs2 : maxLen (run una (ofList (l1 a0 a1 a2 a3 a4 a5 W Lb) : Tape.Store 34)) ≤ b)
    (hv : bitsVal a4 ≤ b) :
    exactTime prog (ofList (l0 a0 a1 a2 a3 a4 a5 W Lb) : Tape.Store 34) ≤
      (100 * b + 300) + 20 * (a4.length + bitsVal a4 + 1) * (b + 1) +
      ((10 * b + 30) + (2 + W.length * (2 * b + 4 + (100 * b + 300))) + (100 * b + 300) +
        (2 + bitsVal a4 * (2 * b + 4 + (10 * b + 30))) + (100 * b + 300)) := by
  rw [exactTime_split]
  have e1 := (exactTime_le_cnt pre _ (maxLe_of_f1 hb pre f1_pre _ hs0)).trans
    ((cnt_le_cntU b pre rfl _).trans (cntU_pre b))
  have e2 := exactTime_unaryB_le (src := (4 : Fin 34)) (rem := 29) (cnt' := 30) (dst := 28)
    (tmp := 31) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (ofList (l1 a0 a1 a2 a3 a4 a5 W Lb)) rfl rfl rfl
    rfl hs1 hv
  have e3 := (exactTime_le_cnt rest _ (maxLe_of_f1 hb rest f1_rest _ hs2)).trans
    (cnt_rest a0 a1 a2 a3 a4 a5 W Lb b)
  have e4 : (ofList (l1 a0 a1 a2 a3 a4 a5 W Lb) : Tape.Store 34) 4 = a4 := rfl
  rw [e4] at e2
  change exactTime una _ ≤ _ at e2
  omega

theorem time_ge_main (t : Fin 34) (hp : (Prog.loop 8 body).Preserves t) :
    W.length * (2 * (s3 a0 a1 a2 a3 a4 a5 W Lb t).length + 4) ≤
      exactTime prog (ofList (l0 a0 a1 a2 a3 a4 a5 W Lb) : Tape.Store 34) := by
  have h := loop_ge body t hp rfl (s3 a0 a1 a2 a3 a4 a5 W Lb)
  have l3 : (s3 a0 a1 a2 a3 a4 a5 W Lb) 8 = W := by simp [s3]
  rw [l3] at h
  rw [exactTime_split, rest_split]
  omega

theorem time_ge_rot (t : Fin 34) (hp : (Prog.loop 8 rot).Preserves t) :
    bitsVal a4 * (2 * (s5 a0 a1 a2 a3 a4 a5 W Lb t).length + 4) ≤
      exactTime prog (ofList (l0 a0 a1 a2 a3 a4 a5 W Lb) : Tape.Store 34) := by
  have h := loop_ge rot t hp rfl (s5 a0 a1 a2 a3 a4 a5 W Lb)
  have l5 : (s5 a0 a1 a2 a3 a4 a5 W Lb) 8 = List.replicate (bitsVal a4) true := by
    simp [s5, Hl, c0]
  rw [l5, List.length_replicate] at h
  rw [exactTime_split, rest_split]
  omega

end

set_option maxHeartbeats 400000 in
theorem steps_bounds (L Wl n j M x : ℕ) :
    exactTime prog (canon Field 34 [L, Wl, n, j, M, x]) ≤
        3000 * ((L + M + 1) * B L Wl n j M x) ∧
      (L + M + 1) * B L Wl n j M x ≤ 20 * exactTime prog (canon Field 34 [L, Wl, n, j, M, x]) := by
  rw [canon_eq]
  have hL := size_le_self L
  have hWl := size_le_self Wl
  have hMs := size_le_self M
  have hM := bitsVal_bitsBE_size M
  have hW : (natsToBits (List.replicate L 0)).length = L := by simp [natsToBits]
  set a0 := Component.bitsBE (Nat.size L) L
  set a1 := Component.bitsBE (Nat.size Wl) Wl
  set a2 := Component.bitsBE (Nat.size n) n
  set a3 := Component.bitsBE (Nat.size j) j
  set a4 := Component.bitsBE (Nat.size M) M
  set a5 := Component.bitsBE (Nat.size x) x
  set W := natsToBits (List.replicate L 0)
  set Lb := Component.bitsBE Wl 0
  have l0' : a0.length ≤ L := by simp [a0, Component.length_bitsBE, hL]
  have l1' : a1.length ≤ Wl := by simp [a1, Component.length_bitsBE, hWl]
  have l2' : a2.length = Nat.size n := Component.length_bitsBE _ _
  have l3' : a3.length = Nat.size j := Component.length_bitsBE _ _
  have l4' : a4.length ≤ M := by simp [a4, Component.length_bitsBE, hMs]
  have l5' : a5.length = Nat.size x := Component.length_bitsBE _ _
  have lb' : Lb.length = Wl := Component.length_bitsBE _ _
  set b := B L Wl n j M x with hb
  simp only [B] at hb
  have hs0 : maxLen (ofList (l0 a0 a1 a2 a3 a4 a5 W Lb) : Tape.Store 34) ≤ b := by
    refine maxLen_ofList_le ?_
    simp only [l0, List.forall_mem_cons, List.length_nil, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> omega
  have hs1 : maxLen (ofList (l1 a0 a1 a2 a3 a4 a5 W Lb) : Tape.Store 34) ≤ b := by
    refine maxLen_ofList_le ?_
    simp only [l1, R, O, List.forall_mem_cons, List.length_nil, List.not_mem_nil, IsEmpty.forall_iff,
      implies_true, and_true, List.length_replicate, List.length_tail, List.length_append,
      List.length_singleton, List.length_cons]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_⟩ <;> omega
  have hs2 : maxLen (run una (ofList (l1 a0 a1 a2 a3 a4 a5 W Lb) : Tape.Store 34)) ≤ b := by
    rw [run_una _ rfl rfl rfl rfl rfl]
    refine maxLen_ofList_le ?_
    simp only [l1, R, O, List.set_cons_succ, List.set_cons_zero, List.getD_cons_succ,
      List.getD_cons_zero, List.forall_mem_cons, List.length_nil, List.not_mem_nil,
      IsEmpty.forall_iff, implies_true, and_true, List.length_replicate, List.length_tail,
      List.length_append, List.length_singleton, List.length_cons, hM]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      ?_, ?_, ?_, ?_⟩ <;> omega
  have hup := time_le a0 a1 a2 a3 a4 a5 W Lb b (by omega) hs0 hs1 hs2 (by omega)
  rw [hM, hW] at hup
  refine ⟨?_, ?_⟩
  · generalize exactTime prog (ofList (l0 a0 a1 a2 a3 a4 a5 W Lb) : Tape.Store 34) = T at hup ⊢
    clear_value a0 a1 a2 a3 a4 a5 W Lb b
    have hb1 : 1 ≤ b := by omega
    have e1 : 20 * (a4.length + M + 1) * (b + 1) ≤ 80 * ((M + 1) * b) := by nlinarith
    have e2 : L * (2 * b + 4 + (100 * b + 300)) ≤ 406 * (L * b) := by nlinarith
    have e3 : M * (2 * b + 4 + (10 * b + 30)) ≤ 46 * (M * b) := by nlinarith
    nlinarith
  -- lower bound
  have g0 := maxLen_le_exactTime prog charges (ofList (l0 a0 a1 a2 a3 a4 a5 W Lb) : Tape.Store 34)
  have m6 : W.length ≤ maxLen (ofList (l0 a0 a1 a2 a3 a4 a5 W Lb) : Tape.Store 34) :=
    le_maxLen_ofList (k := 34) (l0 a0 a1 a2 a3 a4 a5 W Lb) 6
  have m7 : Lb.length ≤ maxLen (ofList (l0 a0 a1 a2 a3 a4 a5 W Lb) : Tape.Store 34) :=
    le_maxLen_ofList (k := 34) (l0 a0 a1 a2 a3 a4 a5 W Lb) 7
  have m2 : a2.length ≤ maxLen (ofList (l0 a0 a1 a2 a3 a4 a5 W Lb) : Tape.Store 34) :=
    le_maxLen_ofList (k := 34) (l0 a0 a1 a2 a3 a4 a5 W Lb) 2
  have m3 : a3.length ≤ maxLen (ofList (l0 a0 a1 a2 a3 a4 a5 W Lb) : Tape.Store 34) :=
    le_maxLen_ofList (k := 34) (l0 a0 a1 a2 a3 a4 a5 W Lb) 3
  have m5 : a5.length ≤ maxLen (ofList (l0 a0 a1 a2 a3 a4 a5 W Lb) : Tape.Store 34) :=
    le_maxLen_ofList (k := 34) (l0 a0 a1 a2 a3 a4 a5 W Lb) 5
  have p28 := time_ge_main a0 a1 a2 a3 a4 a5 W Lb 28 (preserves_of_preservesB rfl)
  have p32 := time_ge_main a0 a1 a2 a3 a4 a5 W Lb 32 (preserves_of_preservesB rfl)
  have p10 := time_ge_main a0 a1 a2 a3 a4 a5 W Lb 10 (preserves_of_preservesB rfl)
  have p12 := time_ge_main a0 a1 a2 a3 a4 a5 W Lb 12 (preserves_of_preservesB rfl)
  have p14 := time_ge_main a0 a1 a2 a3 a4 a5 W Lb 14 (preserves_of_preservesB rfl)
  have p5 := time_ge_main a0 a1 a2 a3 a4 a5 W Lb 5 (preserves_of_preservesB rfl)
  have r28 := time_ge_rot a0 a1 a2 a3 a4 a5 W Lb 28 (preserves_of_preservesB rfl)
  have r32 := time_ge_rot a0 a1 a2 a3 a4 a5 W Lb 32 (preserves_of_preservesB rfl)
  have r10 := time_ge_rot a0 a1 a2 a3 a4 a5 W Lb 10 (preserves_of_preservesB rfl)
  have r12 := time_ge_rot a0 a1 a2 a3 a4 a5 W Lb 12 (preserves_of_preservesB rfl)
  have r14 := time_ge_rot a0 a1 a2 a3 a4 a5 W Lb 14 (preserves_of_preservesB rfl)
  have r5 := time_ge_rot a0 a1 a2 a3 a4 a5 W Lb 5 (preserves_of_preservesB rfl)
  simp only [s3, s5, G, Gl, Hl, c0, m0, ofList_apply, Fin.isValue, Fin.coe_ofNat_eq_mod,
    Nat.reduceMod, List.getD_cons_succ, List.getD_cons_zero, R, List.length_replicate, hM, hW,
    lb', l2', l3', l5', ne_eq, Fin.reduceEq, not_false_eq_true, Function.update_of_ne]
    at p28 p32 p10 p12 p14 p5 r28 r32 r10 r12 r14 r5
  rw [hW, lb', l2', l3', l5'] at *
  generalize exactTime prog (ofList (l0 a0 a1 a2 a3 a4 a5 W Lb) : Tape.Store 34) = T at *
  generalize maxLen (ofList (l0 a0 a1 a2 a3 a4 a5 W Lb) : Tape.Store 34) = mx at *
  clear_value a0 a1 a2 a3 a4 a5 W Lb b
  subst hb
  have hA : L * (L + M + Wl + n.size + j.size + x.size + 1) ≤ 3 * T := by
    linarith only [p28, p32, p10, p12, p14, p5]
  have hB : M * (L + M + Wl + n.size + j.size + x.size + 1) ≤ 3 * T := by
    linarith only [r28, r32, r10, r12, r14, r5]
  have hC : L + M + Wl + n.size + j.size + x.size + 1 ≤ 4 * T := by
    have : M * 4 ≤ M * (2 * M + 4) := Nat.mul_le_mul_left _ (by omega)
    omega
  have e : (L + M + 1) * (L + M + Wl + n.size + j.size + x.size + 1) =
      L * (L + M + Wl + n.size + j.size + x.size + 1) +
        M * (L + M + Wl + n.size + j.size + x.size + 1) +
        (L + M + Wl + n.size + j.size + x.size + 1) := by ring
  omega


/-- The cost: `(L + M + 1) (L + M + Wl + ⌈log₂ n⌉ + ⌈log₂ j⌉ + ⌈log₂ x⌉ + 1)`. -/
def cost : Size :=
  .mul (.add (.add "L" "M") 1)
    (.add (.add (.add (.add (.add (.add "L" "M") "Wl") (.clog2 "n")) (.clog2 "j")) (.clog2 "x")) 1)

theorem tight : ∃ C, 0 < C ∧ ∀ ps, ps.length = Field.params.length →
    exactTime prog (canon Field 34 ps) ≤ C * (cost.eval 0 (Field.env ps) + 1) ∧
      cost.eval 0 (Field.env ps) ≤ C * exactTime prog (canon Field 34 ps) := by
  refine ⟨12000, by norm_num, fun ps hps => ?_⟩
  match ps, hps with
  | [L, Wl, n, j, M, x], _ =>
    obtain ⟨h1, h2⟩ := steps_bounds L Wl n j M x
    have ev : cost.eval 0 (Field.env [L, Wl, n, j, M, x]) =
        (L + M + 1) * (L + M + Wl + Nat.clog 2 n + Nat.clog 2 j + Nat.clog 2 x + 1) := rfl
    rw [ev]
    generalize exactTime prog (canon Field 34 [L, Wl, n, j, M, x]) = T at h1 h2 ⊢
    have cn := clog_le_size n
    have cj := clog_le_size j
    have cx := clog_le_size x
    have sn := size_le_clog n
    have sj := size_le_clog j
    have sx := size_le_clog x
    simp only [B] at h1 h2
    have u1 : (L + M + 1) * (L + M + Wl + Nat.clog 2 n + Nat.clog 2 j + Nat.clog 2 x + 1) ≤
        (L + M + 1) * (L + M + Wl + Nat.size n + Nat.size j + Nat.size x + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have u2 : (L + M + 1) * (L + M + Wl + Nat.size n + Nat.size j + Nat.size x + 1) ≤
        4 * ((L + M + 1) * (L + M + Wl + Nat.clog 2 n + Nat.clog 2 j + Nat.clog 2 x + 1)) := by
      rw [← Nat.mul_assoc, Nat.mul_comm 4, Nat.mul_assoc]
      exact Nat.mul_le_mul_left _ (by omega)
    constructor <;> omega

end FieldTM

/-- **`Field` on column primitives**: a streaming decoder over the bits of `w`, then a shift of
the field, `Θ((L + M + 1) (L + M + Wl + log n + log j + log x + 1))` steps. -/
def Field.tm : Impl Field :=
  progImpl Field Field.shaped FieldTM.prog FieldTM.cost FieldTM.implements FieldTM.charges FieldTM.tight

end AdvancedCryptography.ExpLUT.Arch

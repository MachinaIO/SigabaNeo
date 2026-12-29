import PE.ExpLUT.Impl.RedBPRunRun
import SigabaNeoStd.Machines.Prog.Macros

/-!
# `BPRun` on column primitives

The machine of `BPRun⟨S, b, T, k⟩` (`BPRunTM.prog`, see `RedBPRunProg`): `1^b`, `1^T` and
`1^(b 2^b)` from the parameters (`unaryB`), the registers, the zero outputs and `S mod 2^b`, then
`T` steps (`RedBPRunRun`), then the verdict `z_T ≠ 0` and the outputs.
-/

namespace AdvancedCryptography.ExpLUT.Red

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.ComponentMachines
open SigabaNeo.ComponentMachines.ExpLUTWords SigabaNeo.ComponentMachines.ExpLUTRed SigabaNeo.ComponentMachines.ExpLUTArith
open AdvancedCryptography.ExpLUT.Arch

namespace BPRunTM

/-! ### Correctness -/

theorem admissible {ps : List ℕ} {xs : List (List ℕ)} (h : BPRun.Admissible ps xs) :
    ∃ S b T k tab xb, ps = [S, b, T, k] ∧ xs = [tab, xb] ∧ tab.length = T * 2 ^ b ∧
      xb.length = k ∧ (∀ y ∈ xb, y < 2 ^ 8) := by
  obtain ⟨hps, ⟨hxl, hsh⟩, -⟩ := h
  match ps, xs, hps, hxl with
  | [S, b, T, k], [tab, xb], _, _ =>
    simp [BPRun, pt, Component.env, Size.eval, List.lookup] at hsh
    obtain ⟨⟨htl, -⟩, ⟨hxl, hxb⟩⟩ := hsh
    exact ⟨S, b, T, k, tab, xb, rfl, rfl, htl, hxl, fun y hy => by
      have := hxb y hy; omega⟩

theorem inputStore_eq (S b T k : ℕ) (tab xb : List ℕ) :
    BPRun.inputStore 31 [S, b, T, k] [tab, xb] =
      ofList (l0 (Component.bitsBE (Nat.size S) S) (Component.bitsBE (Nat.size b) b) (Component.bitsBE (Nat.size T) T)
        (Component.bitsBE (Nat.size k) k) (tab.flatMap (Component.bitsBE b)) (xb.flatMap (Component.bitsBE 8))) := by
  funext i
  fin_cases i <;> simp [Component.inputStore, Component.words, BPRun, pt, Component.env, Size.eval, List.lookup, l0]

theorem bitsVal_append' (a c : List Bool) : bitsVal (a ++ c) = bitsVal a * 2 ^ c.length + bitsVal c := by
  induction a with
  | nil => simp [bitsVal]
  | cons x xs ih =>
    simp only [List.cons_append, bitsVal, List.length_append, ih, pow_add]
    ring

theorem bitsVal_suffix (b : ℕ) (a : List Bool) :
    bitsVal ((Z b ++ a).drop a.length) = bitsVal a % 2 ^ b := by
  have e := bitsVal_append' ((Z b ++ a).take a.length) ((Z b ++ a).drop a.length)
  rw [List.take_append_drop, bitsVal_replicate_false_append] at e
  have hl : ((Z b ++ a).drop a.length).length = b := by simp
  rw [hl] at e
  have := bitsVal_lt ((Z b ++ a).drop a.length)
  rw [hl] at this
  rw [e, Nat.mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt this]

/-- The fixed words after the setup. -/
def c0 (a0 a1 a2 a3 TB XB : List Bool) (b T : ℕ) : Cs :=
  ⟨a0, a1, a2, a3, TB, XB, (Z b ++ a0).drop a0.length, U b, Z b, O b, U T,
    U (bitsVal (a1 ++ Z b)), a1 ++ Z b⟩

/-- The state after the setup. -/
def m0 (TB XB : List Bool) (b T : ℕ) : MS :=
  ⟨TB, XB, Z b, Z b, [], Z b, O b, Z (T * b), Z (T * b) ++ Z b⟩

set_option maxHeartbeats 1000000 in
theorem run_setup (a0 a1 a2 a3 TB XB : List Bool) {b T : ℕ} (hb : bitsVal a1 = b)
    (hT : bitsVal a2 = T) :
    run pads (run setup (ofList (l0 a0 a1 a2 a3 TB XB) : Tape.Store 31)) =
      ofList (Gl (c0 a0 a1 a2 a3 TB XB b T) (m0 TB XB b T) [] []) := by
  simp only [setup, seqs, run_seq]
  rw [run_pre, run_una1, run_una2, run_wid, run_una3, run_regs, run_rep1, run_zoP, run_sbP,
    run_pads]
  simp only [hb, hT, List.length_replicate]
  rfl

theorem csOk (a0 a1 a2 a3 TB XB : List Bool) {S b T : ℕ} (hS : bitsVal a0 = S)
    (hb : bitsVal a1 = b) : CsOk (c0 a0 a1 a2 a3 TB XB b T) S b where
  sb := by
    refine eq_bitsBE (by simp [c0]) ?_
    simp only [c0]
    rw [bitsVal_suffix, hS]
  ub := by simp [c0]
  zb := rfl
  ob := rfl
  nb := by
    simp only [c0, List.length_replicate]
    rw [bitsVal_append', ExpLUTWords.bitsVal_replicate_false, hb]
    simp

theorem m0_eq (S b T : ℕ) (tab xb : List ℕ) :
    m0 (tab.flatMap (Component.bitsBE b)) (xb.flatMap (Component.bitsBE 8)) b T = mi S b T tab xb 0 := by
  ext1 <;> simp [m0, mi, uoF, zoF, zf, bpStates, bitsBE_zero']

theorem ofList_outL (zo uo : List Bool) (o : Bool) :
    (ofList (outL zo uo o) : Tape.Store 31) = ofList [zo, uo, [o]] := by
  funext i
  fin_cases i <;> rfl

theorem flatMap_range_succ (b : ℕ) (f : ℕ → ℕ) (T : ℕ) :
    ((List.range (T + 1)).map f).flatMap (Component.bitsBE b) =
      Component.bitsBE b (f 0) ++ ((List.range T).map fun j => f (j + 1)).flatMap (Component.bitsBE b) := by
  rw [List.range_succ_eq_map]
  simp [List.map_map, Function.comp_def]

/-- **Correctness**: the program writes the outputs of `BPRun` on the first tapes. -/
theorem run_prog_eq {ps : List ℕ} {xs : List (List ℕ)} (hx : BPRun.Admissible ps xs) :
    run prog (BPRun.inputStore 31 ps xs) =
      BPRun.outputStore0 31 ps (BPRun.meaning ps xs []) := by
  obtain ⟨S, b, T, k, tab, xb, rfl, rfl, htl, -, hxb⟩ := admissible hx
  rw [inputStore_eq]
  set a0 := Component.bitsBE (Nat.size S) S
  set a1 := Component.bitsBE (Nat.size b) b
  set a2 := Component.bitsBE (Nat.size T) T
  set a3 := Component.bitsBE (Nat.size k) k
  set TB := tab.flatMap (Component.bitsBE b)
  set XB := xb.flatMap (Component.bitsBE 8)
  have hS : bitsVal a0 = S := bitsVal_bitsBE_size S
  have hb : bitsVal a1 = b := bitsVal_bitsBE_size b
  have hT : bitsVal a2 = T := bitsVal_bitsBE_size T
  have hc := csOk a0 a1 a2 a3 TB XB (T := T) hS hb
  have hst := steps_mi (c0 a0 a1 a2 a3 TB XB b T) S b T tab xb hc htl hxb T le_rfl
  simp only [prog, main, seqs, run_seq]
  rw [run_setup a0 a1 a2 a3 TB XB hb hT, run_steps, m0_eq S b T tab xb]
  rw [show (c0 a0 a1 a2 a3 TB XB b T).tt.length = T by simp [c0], hst, run_outP, ofList_outL]
  show _ = ofList (BPRun.words [S, b, T, k] BPRun.outputs
    [(List.range (T + 1)).map (zf S b tab xb), (List.range T).map (uf S b tab xb),
      [(decide (zf S b tab xb T ≠ 0)).toNat]])
  simp only [Component.words, BPRun, pt, Component.env, Size.eval, List.lookup, List.zip_cons_cons,
    List.zip_nil_right, List.map_cons, List.map_nil, List.flatMap_cons, List.flatMap_nil,
    List.append_nil]
  congr 3
  · simp only [mi, zoF, Nat.sub_self, Nat.zero_mul, List.replicate_zero, List.nil_append]
    rw [flatMap_range_succ]
    simp [zf, bpStates, bitsBE_zero']
  · simp [mi, uoF]
  · have hz := zf_lt S b tab xb T
    have h0 : (0 : ℕ) < 2 ^ b := by positivity
    have key : Component.bitsBE b (zf S b tab xb T) = Z b ↔ zf S b tab xb T = 0 := by
      rw [← bitsBE_zero']; exact bitsBE_eq_bitsBE_iff hz h0
    by_cases h : zf S b tab xb T = 0
    · simp [mi, c0, h, bitsBE_zero']
    · have : ¬ Component.bitsBE b (zf S b tab xb T) = Z b := fun e => h (key.mp e)
      simp [mi, c0, this, h]; rfl

/-! ### Time independent of the data -/

theorem obl_stepBody : stepBody.Obl := by
  unfold stepBody hornerStep ucomp oU scanBit oZ
  simp only [seqs]
  refine .seq (obl_repS (by oblTac) 7) ?_
  oblTac

theorem obl_sbP : sbP.Obl := by unfold sbP sbBody push sin; simp only [seqs]; oblTac
theorem obl_steps : steps.Obl := by
  unfold steps
  exact .seq (by oblTac) (.loop _ obl_stepBody)
theorem obl_outP : outP.Obl := by unfold outP; simp only [seqs]; oblTac

/-- The public tapes: `b`, `T`, `b` followed by `0^b`, and the scratch of `unaryB`. -/
def PP : Finset (Fin 31) := {1, 2, 26, 27}

theorem obp_main : ObP PP main := by
  unfold main setup pre wid regs zoP pads padP fill rep1 rep nop
  simp only [seqs]
  have hP : ∀ (p : Tape.Prog 31), p.preservesB 1 = true → p.preservesB 2 = true →
      p.preservesB 26 = true → p.preservesB 27 = true → ∀ t ∈ PP, p.Preserves t := by
    intro p h1 h2 h3 h4 t ht
    simp only [PP, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl | rfl <;> exact preserves_of_preservesB (by assumption)
  have hA : ObP PP (seqs (Pm (.copy 6 4)) [Pm (.copy 7 5), Pm (.copy 26 1)]) := by
    simp only [seqs]; obp_tac
  have hU : ∀ src dst : Fin 31, src ∈ PP → dst ∉ PP → ObP PP (unaryB src 27 28 dst 29) :=
    fun _ _ hs hd => obp_unaryB hs (by decide) (by decide) hd (by decide)
  refine .seq (.seq hA (.seq (hU _ _ (by decide) (by decide)) (.seq (hU _ _ (by decide)
    (by decide)) (.seq (by obp_tac) (.seq (hU _ _ (by decide) (by decide)) (.seq (by obp_tac)
    (.seq (by obp_tac) (.seq (by obp_tac) (ObP.of_obl obl_sbP rfl (hP _ rfl rfl rfl rfl))))))))))
    (.seq (by obp_tac) (ObP.of_obl obl_steps rfl (hP _ rfl rfl rfl rfl)))

theorem wf : prog.WF := wf_of_wfB rfl
theorem coinFree : prog.CoinFree := rfl
theorem charges : prog.charges = true := rfl

theorem implements :
    (toComponent (progM (relay BPRun prog))).Implements BPRun
      fun ps => exactTime (relay BPRun prog) (canon BPRun 31 ps) :=
  implements_progT BPRun prog wf coinFree (fun _ => rfl) (by simp [BPRun])
    (fun _ _ hx => obP_seq_obl obp_main obl_outP (agree_canon BPRun (P := PP)
      (fun i hi => by
        simp only [PP, Finset.mem_insert, Finset.mem_singleton] at hi
        rcases hi with rfl | rfl | rfl | rfl <;> simp [ParamOrBlank, BPRun]) hx))
    fun _ _ hx => run_prog_eq hx

end BPRunTM

end AdvancedCryptography.ExpLUT.Red

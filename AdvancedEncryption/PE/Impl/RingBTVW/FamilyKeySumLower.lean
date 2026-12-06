import PE.Impl.RingBTVW.FamilyKeySumDegree
import PE.Impl.RingBTVW.RegisterBundleFloor
import PE.Impl.RingBTVW.FamilyRegisterLower

/-! The last key-generation phase scans a bundle from the register evaluator. -/
namespace AdvancedEncryption.RingBTVW.Family.Register

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.ValVM SigabaNeo.Tape.XProg SigabaNeo.Lattices
open AdvancedEncryption.RingBTVW.Prog AdvancedEncryption.RingBTVW.Prog.WB2
set_option maxRecDepth 24000
set_option maxHeartbeats 6000000

private theorem prepare_keeps (n : ℕ) :
    (prepGS (digit_capacity n) (config n) (2^50) 512).Preserves (mw FOUT) := by
  unfold prepGS cntS prepGRest
  refine ⟨?_,?_,?_,?_,?_,?_,preserve_templates _ _ (by decide) _ ?_,?_,?_,
    preserve_templates _ _ (by decide) _ ?_,?_,?_⟩
  all_goals first
    | exact SigabaNeo.Tape.Prog.preserves_of_preservesB rfl
    | exact of_decide_eq_true rfl
    | exact fun j h => False.elim ((show ∀ j, cntE j ≠ mw FOUT by decide) j h)
    | exact fun j h => False.elim ((show ∀ j, capE j ≠ mw FOUT by decide) j h)
    | exact fun j h => False.elim ((show ∀ j, tm31 j ≠ mw FOUT by decide) j h)

private theorem value_mono {n} (hn : 1 ≤ n) : Monotone (SigabaNeo.Tape.Prog.FirstRound.value n) := by
  intro a b h
  cases a with
  | zero => exact Nat.zero_le _
  | succ a =>
    cases b with
    | zero => omega
    | succ b => exact Nat.pow_le_pow_right hn (Nat.le_of_succ_le_succ h)

private theorem initialized (n : ℕ) (hn : 1 ≤ n) (l : Fin 256 → ℕ) :
    n^22 ≤ runTR.lenBoundT ((prepTS (digit_capacity n) (config n) (2^50) 512).lenBoundT l) (mw FOUT) := by
  apply (value_mono hn run_bundle_degree).trans
  apply (XProg.FirstRound.soundRounds true 6 hn runTR bundleSeed _ ?_).2
  intro i
  simp only [bundleSeed]
  split_ifs with ht hc
  · subst i
    exact bundle_lower n l
  · subst i
    simpa only [SigabaNeo.Tape.Prog.FirstRound.value, pow_zero] using count_lower n l
  · exact Nat.zero_le _

private theorem sum_input (n : ℕ) (l : Fin 256 → ℕ) (hF : n^22 ≤ l (mw FOUT)) (j : Fin 94) :
    SigabaNeo.Tape.Prog.FirstRound.value n (sumInput j) ≤
      (keyPrep (degree n) (modulusBits n) (digits n) (columns n)).lenBoundT l (oK2 j) := by
  let N := degree n
  let K := modulusBits n
  let k := digits n
  let d := columns n
  let store : Store 256 := Function.update (fun _ => []) (mw FOUT) (List.replicate (n^22) false)
  have fits : Fits store l := by
    intro i
    by_cases hi : i = mw FOUT
    · simpa [store,hi] using hF
    · simp [store, Function.update_of_ne hi]
  have h := (keyPrep N K k d).lenBoundT_spec l store fits (S5 N K k d store)
    (by rw [law_keyPrep _ _ _ _ _ rfl]; simp) (oK2 j)
  apply le_trans _ h
  unfold sumInput
  split
  all_goals try exact Nat.zero_le _
  all_goals rename_i hj
  all_goals rw [show j = Fin.ofNat 94 j.val from Fin.ext (Nat.mod_eq_of_lt j.isLt).symm,hj]
  all_goals first
    | change n^22 ≤ (List.replicate (n^22) false).length; simp
    | change n^0 ≤ ([false] : List Bool).length; simp
    | change n^_ ≤ (List.replicate (K) false).length; rw [List.length_replicate]
    | change n^_ ≤ (List.replicate (k) false).length; rw [List.length_replicate]
    | change n^_ ≤ (List.replicate (2*k) false).length; rw [List.length_replicate]
    | change n^_ ≤ (List.replicate (N) false).length; rw [List.length_replicate]
    | change n^_ ≤ (List.replicate (N*K) false).length; rw [List.length_replicate]
    | change n^_ ≤ (List.replicate (2*k*N) false).length; rw [List.length_replicate]
    | change n^_ ≤ (List.replicate (2*k*(N*K)) false).length; rw [List.length_replicate]
    | change n^_ ≤ (List.replicate (2*k*(2*k*(N*K))) false).length; rw [List.length_replicate]
    | change n^_ ≤ (List.replicate (d) false).length; rw [List.length_replicate]
    | change n^_ ≤ (List.replicate (d*(2*k)*(N*K)) false).length; rw [List.length_replicate]
    | change n^_ ≤ (List.replicate (d*(2*k)*N) false).length; rw [List.length_replicate]
    | change n^_ ≤ (List.replicate (nPos N k) false).length; rw [List.length_replicate]
    | change n^_ ≤ (List.replicate (VT N K k d) false).length; rw [List.length_replicate]
    | change n^_ ≤ (List.replicate (VG N K k d) false).length; rw [List.length_replicate]
    | change n^_ ≤ (List.replicate (lenA N K k 1) false).length; rw [List.length_replicate]
    | change n^_ ≤ (List.replicate (lenA N K k 2) false).length; rw [List.length_replicate]
  all_goals first
    | exact le_rfl
    | apply (Nat.pow_le_pow_left (index_le n) _).trans
      dsimp only [N,K,k,d]
      simp only [VT,VG,lenA,nPos,digits,degree_eq,modulusBits_eq,columns_eq]
      ring_nf
      all_goals omega
      done

/-- Charge for preparing the physical tapes and running the last key sum, from its entry layout. -/
noncomputable def preparedSumTime (n : ℕ) (l : Fin 256 → ℕ) : ℕ :=
  (XProg.seq (keyPrep (degree n) (modulusBits n) (digits n) (columns n))
    (.frame (mkE oK2 oK2_inj) (.prog SigabaNeo.Tape.Prog.simKeyP))).timeBoundT l

private theorem sum_floor (n : ℕ) (hn : 1 ≤ n) (l : Fin 256 → ℕ) (hf : n^22 ≤ l (mw FOUT)) :
    n^52 ≤ SigabaNeo.Tape.Prog.simKeyP.timeBoundT
      (fun j => (keyPrep (degree n) (modulusBits n) (digits n) (columns n)).lenBoundT l (oK2 j)) := by
  exact ((value_mono hn) sum_degree_lower).trans
    (SigabaNeo.Tape.Prog.FirstRound.soundAt 1 hn _ sumInput _ (sum_input n l hf)).1

/-- The two sides match for every polynomially bounded entry layout carrying the register bundle. -/
theorem tight_preparedSum {l : ℕ → Fin 256 → ℕ} {m : ℕ → ℕ} (hm : PolyCost m 22)
    (hl : ∀ n i, l n i ≤ m n) (hf : ∀ n, n^22 ≤ l n (mw FOUT)) :
    TightCost (fun n => preparedSumTime n (l n)) (.polynomial 52 (by decide)) := by
  obtain ⟨t,_,ht,_,phase⟩ := keySum_degree m hm
  have upper : PolyCost (fun n => preparedSumTime n (l n)) 52 :=
    ht.mono (fun n => (phase n (l n) (hl n)).1)
  apply TightCost.of_polynomial _ (upper.costLe (by decide)) 1
  filter_upwards [Filter.eventually_ge_atTop 1] with n hn
  have bound : n^52 ≤ preparedSumTime n (l n) := by
    unfold preparedSumTime
    rw [XProg.timeBoundT_seq, XProg.timeBoundT_frame, XProg.timeBoundT_prog]
    exact (sum_floor n hn _ (hf n)).trans (Nat.le_add_left ..)
  rw [one_mul]
  convert (show (n : ℝ)^52 ≤ (preparedSumTime n (l n) : ℝ) by exact_mod_cast bound) using 1 <;> norm_num

theorem stream_sum_lower (n : ℕ) (l : Fin 256 → ℕ) : n^52 ≤ (stream n).timeBoundT l := by
  cases n with
  | zero => simp
  | succ n =>
    let u := n+1
    let P := prepTS (digit_capacity u) (config u) (2^50) 512
    let Q := prepGS (digit_capacity u) (config u) (2^50) 512
    let l0 j := l (eW j)
    let a := runTR.lenBoundT (P.lenBoundT l0)
    let z := runGR.lenBoundT (Q.lenBoundT a)
    have hz : u^22 ≤ z (mw FOUT) := by
      dsimp only [z,Q]
      rw [XProg.lenBoundT_of_preserves _ _ keeps_bundle, XProg.lenBoundT_of_preserves _ _ (prepare_keeps u)]
      exact initialized u (Nat.succ_pos n) l0
    unfold stream wfB2S wfBodyS
    rw [XProg.timeBoundT_frame]
    iterate 5 apply le_trans _ (Nat.le_add_left ..)
    apply le_trans _ (Nat.le_add_right ..)
    rw [XProg.timeBoundT_frame]
    exact sum_floor u (Nat.succ_pos n) z hz

end AdvancedEncryption.RingBTVW.Family.Register

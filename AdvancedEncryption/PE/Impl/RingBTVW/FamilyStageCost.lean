import PE.Impl.RingBTVW.FamilyAccounting
import PE.Impl.RingBTVW.FamilyTailCost
import PE.Impl.RingBTVW.FamilyKeyCost
import SigabaNeoStd.Machines.Prog.FrameFamilyCost

/-! Component-by-component accounting of the three compiled reductions. -/

namespace AdvancedEncryption.RingBTVW.Family

open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.XProg Cslib
open AdvancedEncryption.RingBTVW.Prog AdvancedEncryption.PE.Generic AdvancedEncryption.PE.Gates.BPWord

private theorem lift_output (p : XProg 7) (a b : ℕ) :
    HandlerData.output (liftP two54 p) a b = lenBoundT p (io2 (R := 5) a b 0) 0 := by
  change embedF (liftE two54) (io2 (R := 254) a b 0)
    (lenBoundT p (fun j => io2 (R := 254) a b 0 (liftE two54 j))) (liftE two54 0) = _
  rw [embedF_apply_self, io2_comp_liftE]

private theorem lift_resources {p : ℕ → XProg 7} {a b : ℕ → ℕ}
    (h : PolynomiallyBounded (fun n => timeBoundT (p n) (io2 (R := 5) (a n) (b n) 0)) ∧
         PolynomiallyBounded (fun n => lenBoundT (p n) (io2 (R := 5) (a n) (b n) 0) 0)) :
    PolynomiallyBounded (fun n => HandlerData.clock (liftP two54 (p n)) (a n) (b n)) ∧
      PolynomiallyBounded (fun n => HandlerData.output (liftP two54 (p n)) (a n) (b n)) := by
  simpa only [HandlerData.clock, timeBoundT_liftP, lift_output] using h

private theorem stream_key {a : ℕ → ℕ} (_ha : PolynomiallyBounded a) {sd : ℕ → XProg 82}
    (hstream : PolyRun stream) {T L : ℕ → ℕ} (ht : PolynomiallyBounded T) (hl : PolynomiallyBounded L)
    (hsT : ∀ n, timeBoundT (sd n) (io2 (R := 80) (a n) 0 0) ≤ T n)
    (hsL : ∀ n, lenBoundT (sd n) (io2 (R := 80) (a n) 0 0) ≤ io2 (L n) 0 0) :
    PolynomiallyBounded (fun n => HandlerData.clock (keyCode n (sd n)) (a n) bpLen) ∧
      PolynomiallyBounded (fun n => HandlerData.output (keyCode n (sd n)) (a n) bpLen) := by
  let tailProg : XProg 256 := prog (.prim (.tail 1))
  have htP : PolyRun (fun _ => tailProg) := PolyRun.of_stable rfl
  have run : PolyRun (fun n => tailB (stream n)) := htP.seq hstream
  obtain ⟨tw, g, htw, hg, bound⟩ := run (fun n => max (L n) (frontBA bpLen)) (hl.max (.const _))
  have h (n : ℕ) := bound n (wfIn (L n) (frontBA bpLen)) (by
    intro i
    simp only [wfIn, io2]
    split_ifs <;> omega)
  apply keyCode_resources ht hl htw hg hsT hsL (fun n => (h n).1)
  intro n i
  by_cases hi : i.val = 0 ∨ i.val = 2
  · simpa only [v02, ite_eq_left hi] using (h n).2 i
  · obtain ⟨h0,h2⟩ := not_or.mp hi
    change lenBoundT (stream n) _ i ≤ _
    rw [wfB2S_clear _ _ _ _ _ i h0 h2]; exact Nat.zero_le _

private theorem setup_size {p : ℕ → XProg 7} (h : PolynomiallyBounded (fun n => (dropHead (p n)).size)) :
    PolynomiallyBounded (fun n => (setupCode (p n)).size) := by simpa only [setupCode,liftP,size_frame] using h

private theorem answer_poly :
    PolynomiallyBounded (fun n => fixLen (pkEnc (digit_capacity n) (config n)) +
      fixLen (skEnc (digit_capacity n) (config n)) + fixLen (ctEnc (digit_capacity n) (config n))) :=
  (layout_pkEnc.add layout_skEnc).add layout_ctEnc

theorem analyzed3 (sam : PolynomiallyBounded (fun n => (sampler n).P.size))
    (states : PolynomiallyBounded (fun n => (stream n).size)) (clock : PolyRun stream) :
    Analyzed (fun n => (stage3 n).data) where
  instanceBits := layout_inst3Enc
  secretBits := layout_sec3Enc
  answer := answer_poly
  states := by
    have hs := setup_size (setup3_states sam)
    have hkey := keyCode_size states_sd3P states
    change PolynomiallyBounded (fun n => 2*((setupCode (setup3P (digit_capacity n) (config n) (sampler n).P)).size + (pub3L (digit_capacity n) (config n)).size) +
      (keyCode n (sd3P (digit_capacity n) (config n))).size + authBPX.size + (chal3L (digit_capacity n) (config n)).size)

    exact ((((PolynomiallyBounded.const 2).mul (hs.add states_pub3L)).add hkey).add (.const authBPX.size) |>.add states_chal3L)
  setup ha := lift_resources (setup3_resources ha (.const nA))
  pub {a} ha := by
    constructor
    · refine PolynomiallyBounded.mono_of_le ?_ (fun n => time_pub3L (digit_capacity n) (config n) (a n) 0)
      simp only [timeFin]; fun_prop
    · refine PolynomiallyBounded.mono_of_le ?_ (fun n => len_pub3L (digit_capacity n) (config n) (a n) 0 0)
      simp only [io2]; fun_prop
  key {a} ha := by
    apply stream_key ha clock _ _ (fun n => time_sd3P (digit_capacity n) (config n) (a n) 0) (fun n => len_sd3P (digit_capacity n) (config n) (a n) 0)
    all_goals (try simp only [timeFin]); fun_prop
  challenge {a} ha := by
    constructor
    · refine PolynomiallyBounded.mono_of_le ?_ (fun n => time_chal3L (digit_capacity n) (config n) (a n) 1)
      simp only [timeFin]; fun_prop
    · refine PolynomiallyBounded.mono_of_le ?_ (fun n => len_chal3L (digit_capacity n) (config n) (a n) 1 0)
      simp only [io2]; fun_prop

theorem analyzed5 (states : PolynomiallyBounded (fun n => (stream n).size)) (clock : PolyRun stream) :
    Analyzed (fun n => (stage5 n).data) where
  instanceBits := layout_inst5Enc
  secretBits := layout_sec5Enc
  answer := answer_poly
  states := by
    have hs := setup_size (setup5_states)
    have hkey := keyCode_size states_sd5P states
    change PolynomiallyBounded (fun n => 2*((setupCode (setup5P (digit_capacity n) (config n))).size + (pub5L (digit_capacity n) (config n)).size) +
      (keyCode n (sd5P (digit_capacity n) (config n))).size + authBPX.size + (chal5L (digit_capacity n) (config n)).size)

    exact ((((PolynomiallyBounded.const 2).mul (hs.add states_pub5L)).add hkey).add (.const authBPX.size) |>.add states_chal5L)
  setup ha := lift_resources (setup5_resources ha (.const nA))
  pub {a} ha := by
    constructor
    · refine PolynomiallyBounded.mono_of_le ?_ (fun n => time_pub5L (digit_capacity n) (config n) (a n) 0)
      simp only [timeFin]; fun_prop
    · refine PolynomiallyBounded.mono_of_le ?_ (fun n => len_pub5L (digit_capacity n) (config n) (a n) 0 0)
      simp only [io2]; fun_prop
  key {a} ha := by
    apply stream_key ha clock _ _ (fun n => time_sd5P (digit_capacity n) (config n) (a n) 0) (fun n => len_sd5P (digit_capacity n) (config n) (a n) 0)
    all_goals (try simp only [timeFin]); fun_prop
  challenge {a} ha := by
    constructor
    · refine PolynomiallyBounded.mono_of_le ?_ (fun n => time_chal5L (digit_capacity n) (config n) (a n) 1)
      simp only [timeFin]; fun_prop
    · refine PolynomiallyBounded.mono_of_le ?_ (fun n => len_chal5L (digit_capacity n) (config n) (a n) 1 0)
      simp only [io2]; fun_prop

theorem analyzedI (sam : PolynomiallyBounded (fun n => (sampler n).P.size))
    (states : PolynomiallyBounded (fun n => (stream n).size)) (clock : PolyRun stream) :
    Analyzed (fun n => (stageI n).data) where
  instanceBits := layout_inst3Enc
  secretBits := layout_secIEnc
  answer := answer_poly
  states := by
    have hs := setup_size (setupI_states sam)
    have hkey := keyCode_size states_sd3P states
    change PolynomiallyBounded (fun n => 2*((setupCode (setupIP (digit_capacity n) (config n) (sampler n).P)).size + (pubIL (digit_capacity n) (config n)).size) +
      (keyCode n (sdIP (digit_capacity n) (config n))).size + authBPX.size + (chalIL2 (digit_capacity n) (config n)).size)

    exact ((((PolynomiallyBounded.const 2).mul (hs.add states_pub3L)).add hkey).add (.const authBPX.size) |>.add states_chalIL2)
  setup ha := lift_resources (setupI_resources ha (.const nA))
  pub {a} ha := by
    constructor
    · refine PolynomiallyBounded.mono_of_le ?_ (fun n => time_pubIL (digit_capacity n) (config n) (a n) 0)
      simp only [timeFin]; fun_prop
    · refine PolynomiallyBounded.mono_of_le ?_ (fun n => len_pubIL (digit_capacity n) (config n) (a n) 0 0)
      simp only [io2]; fun_prop
  key {a} ha := by
    apply stream_key ha clock _ _ (fun n => time_sd3P (digit_capacity n) (config n) (a n) 0) (fun n => len_sd3P (digit_capacity n) (config n) (a n) 0)
    all_goals (try simp only [timeFin]); fun_prop
  challenge {a} ha := by
    constructor
    · refine PolynomiallyBounded.mono_of_le ?_ (fun n => time_chalIL2 (digit_capacity n) (config n) (a n) 1)
      fun_prop
    · refine PolynomiallyBounded.mono_of_le ?_ (fun n => len_chalIL2 (digit_capacity n) (config n) (a n) 1 0)
      simp only [io2]; fun_prop

theorem polynomial_reductionCost (sam : PolynomiallyBounded (fun n => (sampler n).P.size))
    (states : PolynomiallyBounded (fun n => (stream n).size)) (clock : PolyRun stream) :
    PolynomiallyBounded reductionCost := by
  have three := polynomial_of_handlers (analyzed3 sam states clock)
    (fun n => dec3M (degree n) (modulusBits n) (digits n)) states_three time_three (fun _ => tapes_dec3M)
    (fun n => (stage3 n).bound_data _)
  have five := polynomial_of_handlers (analyzed5 states clock)
    (fun n => dec5M (degree n) (modulusBits n) (digits n) (columns n)) states_five time_five
    (fun n => tapes_dec5M (columns n)) (fun n => (stage5 n).bound_data _)
  have ideal := polynomial_of_handlers (analyzedI sam states clock)
    (fun n => dec3M (degree n) (modulusBits n) (digits n)) states_three time_three (fun _ => tapes_dec3M)
    (fun n => (stageI n).bound_data _)
  exact (((PolynomiallyBounded.const 1).add three).add five).add ideal

end AdvancedEncryption.RingBTVW.Family

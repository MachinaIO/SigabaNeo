import PE.Impl.RingBTVW.FamilyReductions
import PE.Impl.RingBTVW.FamilyComponentCost
import PE.Impl.RingBTVW.Prog.KeyCostV

/-! Polynomial resources for the simulation-data program, the BP front end, the evaluation
stream and the simulated key try in each reduction's key-query handler. -/

namespace AdvancedEncryption.RingBTVW.Family

open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Tape.Sym
open SigabaNeo.Lattices.Algo SigabaNeo.Encode AdvancedEncryption.RingBTVW.Prog
open AdvancedEncryption.PE AdvancedEncryption.PE.BranchingProgram AdvancedEncryption.PE.Gates.BPWord

set_option maxRecDepth 30000
set_option maxHeartbeats 1500000

private abbrev hk (n : ℕ) := digit_capacity n
private noncomputable abbrev cfg (n : ℕ) := config n

private theorem cols (n : ℕ) : (config n).d = columns n := rfl
private theorem boxWidth (n : ℕ) : (keyCfg n).B = boxBits n := rfl

@[fun_prop] theorem sim_key_randomBits : PolynomiallyBounded (fun n => (keyCfg n).m) := by
  have he n := (keyCfg_valid n).hm.symm
  simp only [Algo.nCoef_trap, cols, boxWidth, Algo.nT] at he
  simp only [he]; fun_prop

private theorem dummy_length : PolynomiallyBounded
    (fun n => ((keyEnc (N := degree n) (K := modulusBits n) (cfg n)).enc (dummyKey (cfg n))).length) := by
  simp only [length_enc_fixLen, fixLen, Algo.len_fin, Algo.len_col, Algo.len_trapCol]
  simp only [cols]
  fun_prop

@[fun_prop] theorem sim_templateMax : PolynomiallyBounded
    (fun n => tmplMax (keyTmpl (hk n) (cfg n) (keyCfg n))) := by
  have hp := layout_pkEnc
  simp only [tmplMax, keyTmpl, cols, boxWidth, Algo.nT]
  fun_prop

private theorem sim_env {G : ℕ → ℕ} (hG : PolynomiallyBounded G) :
    PolyEnv (fun n => ρS (hk n) (cfg n) (G n) (keyCfg n)) := by
  have hp := layout_pkEnc
  unfold ρS simTop
  simp only [cols, boxWidth, Algo.nT]
  repeat' first | apply PolyEnv.cons | exact PolyEnv.nil | fun_prop

private theorem normWidth (n : ℕ) : (keyCfg n).sW.length = modulusBits n := (keyCfg_valid n).hsl

private theorem radiusWidth (n : ℕ) : (powW (modulusBits n) ((keyCfg n).B-1)).length = modulusBits n :=
  SigabaNeo.Tape.Prog.length_powW ..

@[fun_prop] private theorem polyWin {g w : ℕ → ℕ} (hg : PolynomiallyBounded g) (hw : PolynomiallyBounded w) :
    PolynomiallyBounded (fun n => winRV (hk n) (cfg n) (g n) (keyCfg n) (w n)) := by
  have hp := layout_pkEnc
  simp only [winRV, simTop, prefT, coinT, normWidth, radiusWidth]
  fun_prop

@[fun_prop] private theorem polyBranchL {g m : ℕ → ℕ} (hg : PolynomiallyBounded g) (hm : PolynomiallyBounded m) :
    PolynomiallyBounded (fun n => branchLV (hk n) (cfg n) (g n) (m n)) := by
  have hd := dummy_length
  have hp := layout_pkEnc
  simp only [branchLV, dumD]; fun_prop

@[fun_prop] private theorem polyBranchT {g t m : ℕ → ℕ} (hg : PolynomiallyBounded g) (ht : PolynomiallyBounded t)
    (hm : PolynomiallyBounded m) : PolynomiallyBounded (fun n => branchTV (hk n) (cfg n) (g n) (t n) (m n)) := by
  have hd := dummy_length
  have hp := layout_pkEnc
  simp only [branchTV, longT, dumT, dumD, prefT, putT]; fun_prop

theorem keyCode_size {sd : ℕ → XProg 82}
    (hs : PolynomiallyBounded (fun n => (sd n).size))
    (hw : PolynomiallyBounded (fun n => (stream n).size)) :
    PolynomiallyBounded (fun n => (keyCode n (sd n)).size) := by
  have hfr : PolynomiallyBounded (fun n => (frontBP (cfg n).L).size) := PolynomiallyBounded.const (frontBP bpLen).size
  have htail : PolynomiallyBounded (fun n => (tailB (stream n)).size) := by
    simp only [AdvancedEncryption.RingBTVW.Prog.tailB, size_seq]; exact (PolynomiallyBounded.const _).add hw
  have hp := layout_pkEnc
  have hd := dummy_length
  apply PolynomiallyBounded.mono_of_le _ (fun n => size_keyPF_le (hk n) (cfg n) (sd n) eF _ _ _
    (tmplMax (keyTmpl (hk n) (cfg n) (keyCfg n))) (fun x hx =>
       lt_of_le_of_lt (le_tmplMax _ x hx) Nat.lt_two_pow_self))
  simp only [normWidth, radiusWidth]
  have k := modulusBits_polynomial
  exact (((((hs.add hfr).add htail).add ((PolynomiallyBounded.const 264).mul hp)).add
    ((PolynomiallyBounded.const 60).mul ((k.add k).add hd))).add
    ((PolynomiallyBounded.const 20).mul (((PolynomiallyBounded.const 195).mul sim_templateMax).add (.const 36)))).add (.const (2^18))

/-- Clock and length composition, using a certified run of the stream block on the two
input tapes of the simulated key query. The remaining scratch tapes are blank on return. -/
theorem keyCode_resources {sd : ℕ → XProg 82} {a t l tw g : ℕ → ℕ}
    (ht : PolynomiallyBounded t) (hl : PolynomiallyBounded l)
    (htw : PolynomiallyBounded tw) (hg : PolynomiallyBounded g)
    (hsT : ∀ n, timeBoundT (sd n) (io2 (R := 80) (a n) 0 0) ≤ t n)
    (hsL : ∀ n, lenBoundT (sd n) (io2 (R := 80) (a n) 0 0) ≤ io2 (l n) 0 0)
    (hwT : ∀ n, timeBoundT (tailB (stream n)) (wfIn (l n) (frontBA bpLen)) ≤ tw n)
    (hwL : ∀ n, lenBoundT (tailB (stream n)) (wfIn (l n) (frontBA bpLen)) ≤ v02 (g n)) :
    PolynomiallyBounded (fun n => timeBoundT (keyCode n (sd n)) (io2 (R := 254) (a n) bpLen 0)) ∧
    PolynomiallyBounded (fun n => lenBoundT (keyCode n (sd n)) (io2 (R := 254) (a n) bpLen 0) 0) := by
  let G := fun n => g n + modulusBits n + tmplMax (keyTmpl (hk n) (cfg n) (keyCfg n))
  have hG : PolynomiallyBounded G := by dsimp [G]; fun_prop
  let S := fun n => simTop (hk n) (cfg n) (G n)
  have hS : PolynomiallyBounded S := by dsimp [S, simTop]; have hp := layout_pkEnc; fun_prop
  let W := fun n => pEval (ρS (hk n) (cfg n) (G n) (keyCfg n)) KeySV.wKS
  have hW : PolynomiallyBounded W := (sim_env hG).eval _
  let T := fun n => winRV (hk n) (cfg n) (G n) (keyCfg n) (W n)
  have hT : PolynomiallyBounded T := polyWin hG hW
  let M := fun n => keyMF (hk n) (cfg n) (l n) (frontBA bpLen) (keyCfg n)
  have hM : PolynomiallyBounded M := by dsimp [M, keyMF]; fun_prop
  let L := fun n => branchLV (hk n) (cfg n) (S n) (M n)
  have hL : PolynomiallyBounded L := polyBranchL hS hM
  let B := fun n => t n + frontBTn bpLen bpLen bpLen + branchTV (hk n) (cfg n) (tw n) (T n) (M n) + clrT (L n)
  have hB : PolynomiallyBounded B := by dsimp [B, clrT]; fun_prop
  have both (n : ℕ) : timeBoundT (keyCode n (sd n)) (io2 (R := 254) (a n) bpLen 0) ≤ B n ∧
      lenBoundT (keyCode n (sd n)) (io2 (R := 254) (a n) bpLen 0) ≤ io2 (L n) 0 0 := by
    have hKT : modulusBits n ≤ S n := by dsimp [S, simTop, G]; omega
    have hTm : ∀ x ∈ keyTmpl (hk n) (cfg n) (keyCfg n), x.2 ≤ S n := fun x hx =>
      (le_tmplMax _ x hx).trans (by dsimp [S, simTop, G]; omega)
    have hw := ph_winRest_v (hk n) (cfg n) (G n) (keyCfg n) (Wk := W n) le_rfl
      (normWidth n).le (radiusWidth n).le hKT hTm
    have hwl : lenBoundT (tailB (stream n)) (wfIn (l n) (frontBA bpLen)) ≤ v02 (G n) := fun i =>
      (hwL n i).trans (by simp only [v02, G]; split_ifs <;> omega)
    exact time_keyPF_bound (hk n) (cfg n) (hsT n) (hsL n) frEmb_eF
      (frontSpecG_frontBP bpLen).ph (keyCfg n) (hwT n) hwl hw
      (K₀ := bpLen) (B := B n) le_rfl (L := L n) le_rfl
  exact ⟨hB.mono_of_le fun n => (both n).1, hL.mono_of_le fun n => (both n).2 0⟩

end AdvancedEncryption.RingBTVW.Family

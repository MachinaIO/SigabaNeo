import PE.Impl.ExpLUT.Asymptotic.SetupCost
import PE.Impl.ExpLUT.Asymptotic.Machines
import SigabaNeoStd.Machines.Prog.FirstRoundLower

/-! The per-tape clock of Setup's matrix product on the sampled trapdoor and dimension templates. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic
open Cslib SigabaNeo.Encode SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg
open Prog AdvancedEncryption.RingBTVW.Prog

set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

private abbrev trapLength (D : Dims) := D.mb*D.K*(D.N*D.K)

private theorem afterTrap {D : Dims} {χ : PMF (Rg D)} (X : RingSampler D χ) (l : Fin 128 → ℕ) :
    trapLength D ≤ lenBoundT (.frame eT (repF (D.mb*D.K) X.P)) l 83 := by
  let p := repF (D.mb*D.K) X.P
  let μ := catPow (χ.map (rEnc D).enc) (D.mb*D.K)
  have law := law_repF X.law (D.mb*D.K) (fun _ => []) (by repeat constructor)
  have lengths : LenSupp μ (trapLength D) := by
    apply lenSupp_catPow
    intro w hw
    rw [PMF.mem_support_map_iff] at hw
    obtain ⟨x,_,rfl⟩ := hw
    exact (rEnc D).length x
  obtain ⟨w,hw⟩ := μ.support_nonempty
  let s : Store 7 := Function.update (fun _ => []) 0 w
  have hs : s ∈ (p.law (fun _ => [])).support := by
    rw [show p.law _ = _ from law, PMF.mem_support_map_iff]
    exact ⟨w,hw,rfl⟩
  have fit := lenBoundT_spec p (fun j => l (eT j)) (fun _ => []) (fun _ => Nat.zero_le _) s hs 0
  change (embedF eT l (lenBoundT p (fun j => l (eT j))) (eT 0)) ≥ _
  rw [embedF_apply_self, ← lengths w hw]
  simpa only [s, Function.update_self] using fit

private theorem otherSampler (F : Fin 128) (hf : 40 ≤ F.val) (h83 : F ≠ 83)
    (p : XProg 40) (l : Fin 128 → ℕ) : lenBoundT (.frame (eUC F hf) p) l 83 = l 83 := by
  rcases embedF_cases (eUC F hf) l (lenBoundT p (fun j => l (eUC F hf j))) 83 with h | ⟨j,h,_⟩
  · exact h.2
  · have he := congrArg Fin.val h
    change (if j.val = 0 then F else (⟨j.val,by omega⟩ : Fin 128)).val = 83 at he
    split_ifs at he with hj
    · exact False.elim (h83 (Fin.ext he))
    · change j.val = 83 at he; omega

private def templateCode (i : Fin 128) : ℕ :=
  match i.val with
  | 40 | 45 => 2
  | 41 => 3
  | 42 | 44 => 4
  | 43 => 1
  | 46 => 5
  | 83 => 8
  | _ => 0

private theorem afterTemplates (n : ℕ) (l : Fin 128 → ℕ) (ht : trapLength (dims n) ≤ l 83) :
    ∀ i, Tape.Prog.FirstRound.value (n+1) (templateCode i) ≤ lenBoundT (Prog.tmplP (dims n)) l i := by
  let D := dims n
  let s : Store 128 := Function.update (fun _ => []) 83 (List.replicate (trapLength D) false)
  have fits : Fits s l := by
    intro i
    by_cases h : i = 83
    · simpa [s,h] using ht
    · simp [s,Function.update_of_ne h]
  have hs := law_tmplP (D := D) s (by simp [s])
  have hmem : tmplS D s ∈ ((Prog.tmplP D).law s).support := by rw [hs]; simp
  have hout := lenBoundT_spec (Prog.tmplP D) l s fits (tmplS D s) hmem
  have hN : (n+1)^2 ≤ D.N := (by have := ring_degree_lower n; dsimp [D]; omega)
  have hK : (n+1) ≤ D.K := by change _ ≤ 65536*(n+1); omega
  have hNK : (n+1)^3 ≤ D.N*D.K := by
    simpa only [← pow_succ] using Nat.mul_le_mul hN hK
  have hm : (n+1)^3 ≤ D.mb := hNK.trans (by change _ ≤ 3*(D.N*D.K)+408*(n+1); omega)
  have ht4 : (n+1)^4 ≤ D.K*(D.N*D.K) := by simpa only [←Nat.pow_succ'] using Nat.mul_le_mul hK hNK
  have htrap : (n+1)^7 ≤ trapLength D := by
    simpa only [← Nat.mul_assoc, ← pow_succ, ← pow_add] using Nat.mul_le_mul (Nat.mul_le_mul hm hK) hNK
  intro i
  apply le_trans _ (hout i)
  rcases i with ⟨i,hi⟩
  change Tape.Prog.FirstRound.value (n+1) (templateCode ⟨i,hi⟩) ≤ _
  unfold templateCode
  split <;> subst_vars <;> first
    | exact Nat.zero_le _
    | (simp [Prog.tmplS,s,Tape.Prog.FirstRound.value] <;> assumption)

private theorem setupDetLower (n : ℕ) {χ : PMF (Rg (dims n))}
    (X : RingSampler (dims n) χ) (l : Fin 128 → ℕ) :
    Tape.Prog.FirstRound.value (n+1) (Tape.Prog.FirstRound.analyzeAt 83 detCore templateCode).1 ≤
      timeBoundT (Prog.setupP X) l := by
  unfold Prog.setupP
  iterate 9 apply le_trans _ (Nat.le_add_left ..)
  apply le_trans _ (Nat.le_add_left ..)
  apply le_trans _ (Nat.le_add_right ..)
  apply (Tape.Prog.FirstRound.soundAt 83 (Nat.succ_pos n) detCore templateCode _ _).1
  apply afterTemplates
  iterate 7 rw [otherSampler _ _ (by decide)]
  exact afterTrap X _

-- This certificate depends only on the fixed matrix program and its dimension tapes.
private theorem detDegree : 18 ≤ (Tape.Prog.FirstRound.analyzeAt 83 detCore templateCode).1 := by
  decide +kernel

theorem setup_clock_lower (n : ℕ) : (n+1)^17 ≤ (setupMP (binSampler (dims n))).time := by
  have hm : Monotone (Tape.Prog.FirstRound.value (n+1)) := by
    intro a b h
    cases a with
    | zero => exact Nat.zero_le _
    | succ a =>
      cases b with
      | zero => omega
      | succ b => exact Nat.pow_le_pow_right (Nat.succ_pos n) (Nat.le_of_succ_le_succ h)
  have h := (hm detDegree).trans (setupDetLower n (binSampler (dims n)) (Tape.Prog.inputBound 126 Prog.nInS))
  rw [Prog.time_setupMP]
  exact h.trans ((Nat.le_add_left ..).trans (Nat.le_add_right ..))

open AdvancedEncryption.PE AdvancedEncryption.PE.BranchingProgram

theorem public_setup_lower (n : ℕ) : (n+1)^17 ≤ ((implementation n).machine .setup).cost := by
  have hi : (n+1)^17 ≤ ((internalImpl n).machine .setup).time := setup_clock_lower n
  have hw : ((internalImpl n).machine .setup).time ≤ ((implementation n).machine .setup).time := by
    change _ ≤ (Machine.andThenLin _ _).time
    rw [Machine.time_andThenLin]; omega
  exact (hi.trans hw).trans (Nat.le_add_right ..)

theorem charged_setup_lower (n : ℕ) : (n+1)^17 ≤ PE.cost (familyParams n) (implementation n) := by
  apply (public_setup_lower n).trans
  simp only [PE.cost,familyParams,Nat.one_mul,Machine.cost]
  omega

end AdvancedEncryption.ExpLUT.Asymptotic

import PE.Impl.ExpLUT.Asymptotic.KeyGatherLower
import PE.Impl.ExpLUT.Prog.KeyTimeFront

namespace AdvancedEncryption.ExpLUT.Asymptotic
open SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.MVM AdvancedEncryption.ExpLUT.Prog
open AdvancedEncryption.ExpLUT.Prog.KeyCore
set_option maxHeartbeats 100000
set_option pp.deepTerms false

attribute [local irreducible] dims keyDigitsC correctionC candidateC keyPrepareC assembleC acceptC

private theorem seqClock (p q : Code) (l : Fin 105 → ℕ) :
    (compile (.seq p q)).timeBoundT l =
      (compile p).timeBoundT l + (compile q).timeBoundT ((compile p).lenBoundT l) := rfl

private theorem afterCode (D : Dims) (p : Code) (w : St) (l : Fin 105 → ℕ)
    (fit : Fits (enc D.N D.K w) l) :
    Fits (enc D.N D.K (exec D.N D.K p w)) ((compile p).lenBoundT l) := by
  apply (compile p).lenBoundT_spec l _ fit
  rw [law_compile D.N_pos D.K_pos]
  simp

private theorem candidate_lower (n B r : ℕ) (w : St) (l : Fin 105 → ℕ)
    (hl : Fits (enc (dims n).N (dims n).K w) l) :
    (n+1)^18 ≤ (compile (candidateTryC (dims n) B r)).timeBoundT l := by
  let D := dims n
  let c := candidateC D B
  let a := keyDigitsC D
  let cp : Code := .cp 17 rDq
  let v := exec D.N D.K c w
  let va := exec D.N D.K a v
  let vc := exec D.N D.K cp va
  let z := (compile c).lenBoundT l
  let za := (compile a).lenBoundT z
  let zc := (compile cp).lenBoundT za
  have hz : Fits (enc D.N D.K v) z := afterCode D c w l hl
  have ha : Fits (enc D.N D.K va) za := afterCode D a v z hz
  have hc : Fits (enc D.N D.K vc) zc := afterCode D cp va za ha
  have bit : vc rB1 = [false] := (exec_writes (N := D.N) (K := D.K) cp va rB1 rfl).trans
    ((exec_writes (N := D.N) (K := D.K) a v rB1 (keyDigitsC_frame D rB1 (by simp))).trans
      (candidateC_templates D B w).1)
  have h := correction_degree_lower n vc bit zc hc
  rw [candidateTryC,seqClock,tryKeyC,seqClock,proposalKeyC,seqClock,proposalC,seqClock,seqClock]
  apply le_trans _ (Nat.le_add_left ..)
  apply le_trans _ (Nat.le_add_right ..)
  apply le_trans _ (Nat.le_add_right ..)
  apply le_trans _ (Nat.le_add_left ..)
  exact h.trans (Nat.le_add_left ..)

private theorem sampleFits (N K k : ℕ) (u : St) (l : Fin 105 → ℕ) (hu : Fits (enc N K u) l) :
    ∃ cs : List Bool, Fits (enc N K (Function.update u rCoin cs)) ((sampleP k).lenBoundT l) := by
  obtain ⟨s,hs⟩ := ((sampleP k).law (enc N K u)).support_nonempty
  have out := (sampleP k).lenBoundT_spec l _ hu s hs
  rw [law_sampleP, PMF.support_map] at hs
  obtain ⟨cs, _, rfl⟩ := hs
  exact ⟨cs,out⟩

private theorem twoPrefixes (p q z : XProg 105) (l : Fin 105 → ℕ) :
    z.timeBoundT (q.lenBoundT (p.lenBoundT l)) ≤ (XProg.seq p (.seq q z)).timeBoundT l :=
  (Nat.le_add_left ..).trans (Nat.le_add_left ..)

private theorem program_lower (n B r : ℕ) (w : St) (l : Fin 105 → ℕ)
    (hl : Fits (enc (dims n).N (dims n).K w) l) :
    (n+1)^18 ≤ (program (dims n) B r).timeBoundT l := by
  let D := dims n
  let c := keyPrepareC D
  let u := exec D.N D.K c w
  let k := nPI D * D.N * B
  let lc := (compile c).lenBoundT l
  obtain ⟨cs,fit⟩ := sampleFits D.N D.K k u lc (afterCode D c w l hl)
  exact (candidate_lower n B r (Function.update u rCoin cs) ((sampleP k).lenBoundT lc) fit).trans
    (twoPrefixes (compile c) (sampleP k) (compile (candidateTryC D B r)) l)

private def ClockFloor (b : ℕ) (p : XProg 105) := ∀ l, b ≤ p.timeBoundT l

private theorem before (p q : XProg 105) {b : ℕ} (h : ClockFloor b q) :
    ClockFloor b (.seq p q) :=
  fun l => (h (p.lenBoundT l)).trans (Nat.le_add_left ..)

private theorem after (p q : XProg 105) {b : ℕ} (h : ClockFloor b p) :
    ClockFloor b (.seq p q) :=
  fun l => (h l).trans (Nat.le_add_right ..)

private theorem branch (i : Fin 105) (p q : XProg 105) {b : ℕ} (h : ClockFloor b p) :
    ClockFloor b (.ifBit i p q) :=
  fun l => (h l).trans ((Nat.le_max_left (p.timeBoundT l) (q.timeBoundT l)).trans (Nat.le_succ _))

private theorem enterFits (D : Dims) (v : Fin 105 → ℕ) :
    Fits (enc D.N D.K (initialState [] [])) ((enterP D).lenBoundT v) := by
  let s : Store 105 := fun _ => []
  apply (enterP D).lenBoundT_spec v s (fun _ => Nat.zero_le _)
  rw [law_enterP]
  simp [s]

private theorem validFloor (n B r : ℕ) : ClockFloor ((n+1)^18) (validP (dims n) B r) := by
  intro l
  let D := dims n
  let v := (enterP D).lenBoundT l
  have h := program_lower n B r (initialState [] []) v (enterFits D l)
  rw [validP,XProg.timeBoundT_seq,outputProgram,XProg.timeBoundT_seq]
  apply le_trans _ (Nat.le_add_left ..)
  exact h.trans (Nat.le_add_right ..)

/-- The protected public key program reserves the full correction clock at every input bound. -/
theorem key_guard_correction_lower (n B r L : ℕ) (l : Fin 105 → ℕ) :
    (n+1)^18 ≤ (keyGuardP (dims n) B r L).timeBoundT l := by
  let D := dims n
  have h : ClockFloor ((n+1)^18) (keyGuardP D B r L) := by
    unfold keyGuardP
    apply before
    apply branch
    apply before
    unfold keyProgram
    apply before
    apply after
    unfold chooseP
    apply before
    apply branch
    exact validFloor n B r
  exact h l

end AdvancedEncryption.ExpLUT.Asymptotic

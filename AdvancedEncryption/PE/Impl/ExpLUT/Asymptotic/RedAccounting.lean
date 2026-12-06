import PE.Impl.ExpLUT.Asymptotic.RedSetupCost
import PE.Impl.ExpLUT.Asymptotic.RedViewCost
import PE.Impl.ExpLUT.Asymptotic.Reduction
import PE.Impl.RingBTVW.FamilyReductionCost

/-! From the five component programs and their physical tape bounds to the reduction cost. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic

open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg SigabaNeo.Encode
open Prog Prog.EncW AdvancedEncryption.PE.Generic

set_option maxRecDepth 32768
set_option maxHeartbeats 1800000

private theorem finished_clock {p : ℕ → XProg 247} {a : ℕ → Fin 247 → ℕ}
    (hc : PolynomiallyBounded (fun n => timeBoundT (p n) (a n)))
    (hs : ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n i, lenBoundT (p n) (a n) i ≤ s n) :
    PolynomiallyBounded (fun n => timeBoundT (finish (p n)) (a n)) := by
  obtain ⟨s,hs,h⟩ := hs
  apply PolynomiallyBounded.mono_of_le (g := fun n => timeBoundT (p n) (a n) +
    (scratchTapes.length*(2*(s n+1)+3)+(2*(s n+1)+3)))
  · exp_poly
  · intro n
    exact Nat.add_le_add_left ((AdvancedEncryption.RingBTVW.Prog.ub_clearL (s n) scratchTapes _ (h n)).1) _

private theorem finished_size {p : ℕ → XProg 247} (h : PolynomiallyBounded (fun n => (p n).size)) :
    PolynomiallyBounded (fun n => (finish (p n)).size) := h.add (.const _)

private noncomputable def start (n : ℕ) := stateBound (w8Codes (rawEnc (dims n))) (WR (dims n))
noncomputable def keyStateBits (n : ℕ) := sigBound (w8Codes (rawEnc (dims n))) (WR (dims n))

theorem polynomial_key_state : PolynomiallyBounded keyStateBits := polynomial_state_bound.tsub _

/-- Remaining scalar certificates for the compiled key handler at the certified input bounds. -/
structure KeyResources : Prop where
  size : PolynomiallyBounded (fun n => (keyHandler n).size)
  clock : PolynomiallyBounded (fun n => timeBoundT (keyHandler n) (io2 (keyStateBits n) predLen 0))
  workspace : ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n i,
    lenBoundT (keyHandler n) (io2 (keyStateBits n) predLen 0) i ≤ s n

private theorem answer : PolynomiallyBounded (fun n => (components n).La) := by
  have hs : PolynomiallyBounded (fun n => (skEnc (dims n)).len) := by
    have h := polynomial_enc_public
    have heq (D : Dims) : (skEnc D).len = fixedSize (mpkEnc D) + (Encode.Enum.list (α := KColt D)).length * (D.N * D.K) := rfl
    simp only [heq,DecConf.dtKcol_len,show ∀ n, (dims n).b = 22 from fun _ => rfl]
    exp_poly
  exact (polynomial_enc_public.add hs).add polynomial_ciphertext

private theorem serialized : PolynomiallyBounded (fun n => (components n).cb.Ssig) := by
  change PolynomiallyBounded (fun n => lenBoundT (setupRX (dims n) (R := 245) (by decide) (floodBits n)) (io2 (start n) 128 0) 0)
  exact (reduction_setup_resources (show PolynomiallyBounded start from polynomial_state_bound)).2

private def auth : XProg 247 := authWX (R := 245) (by decide)

private theorem public_word : PolynomiallyBounded (fun n => (components n).cb.Lp) := by
  dsimp only [components,RawComps.toRedComps,rawComponents]
  exact (reduction_public_resources (show PolynomiallyBounded serializedSize from serialized) (.const 0)).2

private theorem key_word (key : KeyResources) : PolynomiallyBounded (fun n => (components n).cb.Lk) := by
  change PolynomiallyBounded (fun n => lenBoundT (keyHandler n) (io2 (keyStateBits n) predLen 0) 0)
  obtain ⟨s,hs,h⟩ := key.workspace
  exact hs.mono_of_le (fun n => h n 0)

private theorem auth_word : PolynomiallyBounded (fun n => (components n).cb.La) := by
  exact PolynomiallyBounded.const (lenBoundT auth (io2 predLen 128 0) 0)

private theorem challenge_word : PolynomiallyBounded (fun n => (components n).cb.Lc) := by
  dsimp only [components,RawComps.toRedComps,rawComponents]
  exact (reduction_challenge_resources polynomial_key_state (.const 1)).2

private theorem words (key : KeyResources) : PolynomiallyBounded (fun n =>
    1 + (components n).cb.Ssig + (components n).cb.Lp + (components n).cb.Lk + (components n).cb.La +
       (components n).cb.Lc + (components n).W + (components n).nS + predLen + (components n).La) := by
  have w : PolynomiallyBounded (fun n => (components n).W) := polynomial_stateword
  have raw : PolynomiallyBounded (fun n => (components n).nS) := polynomial_raw
  exact (((((((((PolynomiallyBounded.const 1).add serialized).add public_word).add (key_word key)).add auth_word).add
    challenge_word).add w).add raw).add (.const predLen)).add answer

private theorem component_clocks (key : KeyResources) : PolynomiallyBounded (fun n => compTimeP (components n).cb) := by
  have h0 : PolynomiallyBounded start := polynomial_state_bound
  have s := finished_clock (reduction_setup_resources h0).1 (reduction_setup_workspace h0)
  have p := finished_clock (reduction_public_resources serialized (.const 0)).1 (reduction_public_workspace serialized (.const 0))
  have k := finished_clock key.clock key.workspace
  have c := finished_clock (reduction_challenge_resources polynomial_key_state (.const 1)).1
    (reduction_challenge_workspace polynomial_key_state (.const 1))
  exact (((s.add p).add k).add (.const (timeBoundT (finish auth) (io2 predLen 128 0)))).add c

private theorem code (key : KeyResources) : PolynomiallyBounded (fun n =>
    2*((components n).cs.setupP.size+(components n).cs.pubP.size)+(components n).cs.keyP.size+
      (components n).cs.authP.size+(components n).cs.chalP.size) :=
  ((((PolynomiallyBounded.const 2).mul ((finished_size reduction_setup_states).add (finished_size reduction_public_states))).add
    (finished_size key.size)).add (.const (finish auth).size)).add (finished_size reduction_challenge_states)

private theorem sum_bound {D : Dims} {kb : KeyBoxes D} {L : ℕ} {impl : Impl AdvancedEncryption.PE.sig} {χ : PMF (Rg D)}
    (rc : RedComps D kb L impl χ) :
    let x := 1+rc.cb.Ssig+rc.cb.Lp+rc.cb.Lk+rc.cb.La+rc.cb.Lc+rc.W+rc.nS+L+rc.La
    let h := 11*compTimeP rc.cb+2^26*(x*x)
    let sz := 2*(rc.cs.setupP.size+rc.cs.pubP.size)+rc.cs.keyP.size+rc.cs.authP.size+rc.cs.chalP.size
    rc.const ≤ AdvancedEncryption.RingBTVW.compBoundG 128 1 515 rc.P.states rc.P.time rc.P.tapes rc.R sz L h (rc.P.time+h) := by
  dsimp only
  apply rc.const_le _ _ _ _ _ _ _ le_rfl le_rfl le_rfl le_rfl le_rfl
  all_goals first | exact le_trans (Nat.le_add_right _ _) Nat.lt_two_pow_self.le
                  | exact le_trans (Nat.le_add_left _ _) Nat.lt_two_pow_self.le
                  | omega

theorem reduction_cost_of_key (key : KeyResources) :
    PolynomiallyBounded (fun n => (components n).const) := by
  let x n := 1 + (components n).cb.Ssig + (components n).cb.Lp + (components n).cb.Lk + (components n).cb.La +
       (components n).cb.Lc + (components n).W + (components n).nS + predLen + (components n).La
  let t n := compTimeP (components n).cb
  let slope n := 11*t n+2^26*(x n*x n)
  have hw : PolynomiallyBounded x := words key
  have hc : PolynomiallyBounded t := component_clocks key
  have hl : PolynomiallyBounded slope := by dsimp [slope]; exp_poly
  have hd := polynomial_decoder_time
  have h := AdvancedEncryption.RingBTVW.Family.polynomial_compBound 14 245 polynomial_decoder_states hd (code key)
    (.const predLen) hl (hd.add hl)
  exact h.mono_of_le fun n => sum_bound (components n)

end AdvancedEncryption.ExpLUT.Asymptotic

import PE.RingBTVW.Family.Reductions
import PE.RingBTVW.Family.Decoder
import PE.RingBTVW.AHComps
import PE.RingBTVW.ReductionCompsBound
import SigabaNeoStd.Machines.Prog.FamilyCost

/-! # Resource accounting for the three Ring-BTVW hybrid reductions -/

namespace AdvancedEncryption.RingBTVW.Family

open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg
open AdvancedEncryption.PE.Generic AdvancedEncryption.RingBTVW.Prog

section Bundle

variable {N K k : ℕ} {hk : 2^K < 2^k} {c : Conf N K k}
variable {Inst Sec : Type} {nI : ℕ} {ienc : Encode.FixedEnc Inst nI}
variable {setup : PUniv.Attr → PMF Sec} {view : Inst → Sec → PK hk c × CT hk c}
variable {sd : Inst → Sec → SimData hk c} (b : Bundle hk c ienc setup view sd)

noncomputable def bundleWords : ℕ :=
  1 + b.cb.Ssig + b.cb.Lp + b.cb.Lk + b.cb.La + b.cb.Lc + b.W + b.nS + c.L + b.L

noncomputable def bundleCode : ℕ :=
  2*(b.cs.setupP.size + b.cs.pubP.size) + b.cs.keyP.size + b.cs.authP.size + b.cs.chalP.size

theorem bundle_bound [NeZero c.d] (P : Machine) :
    let s := 11 * compTimeP b.cb + 2^26 * (bundleWords b * bundleWords b)
    b.const P ≤ compBoundG 128 1 515 P.states P.time P.tapes b.R (bundleCode b) c.L s (P.time+s) := by
  dsimp only
  apply compConst_le_bp b.cs b.cb P b.L P.states P.time P.tapes (bundleCode b) c.L
    (compTimeP b.cb) (bundleWords b) _ le_rfl le_rfl le_rfl le_rfl le_rfl
  all_goals first | exact le_rfl | unfold bundleWords; omega |
    exact le_trans (Nat.le_add_right _ _) (Nat.lt_two_pow_self.le) |
    exact le_trans (Nat.le_add_left _ _) (Nat.lt_two_pow_self.le)

end Bundle

/-- Sufficient scalar certificates for a family of compiled hybrid reductions. The tape count
is fixed while the transition table, actual clock, and the lengths on component boundaries grow. -/
structure ReductionResources (cost : ℕ → ℕ) where
  tapeCount : ℕ
  states : ℕ → ℕ
  decoderTime : ℕ → ℕ
  codeSize : ℕ → ℕ
  cut : ℕ → ℕ
  compTime : ℕ → ℕ
  words : ℕ → ℕ
  statesPoly : PolynomiallyBounded states
  decoderPoly : PolynomiallyBounded decoderTime
  codePoly : PolynomiallyBounded codeSize
  cutPoly : PolynomiallyBounded cut
  compPoly : PolynomiallyBounded compTime
  wordsPoly : PolynomiallyBounded words
  bound : ∀ n, let slope := 11 * compTime n + 2^26 * (words n * words n)
    cost n ≤ compBoundG 128 1 515 (states n) (decoderTime n) tapeCount 254
      (codeSize n) (cut n) slope (decoderTime n + slope)

theorem ReductionResources.polynomial {cost} (r : ReductionResources cost) : PolynomiallyBounded cost := by
  let slope := fun n => 11 * r.compTime n + 2^26 * (r.words n * r.words n)
  have hp := r.compPoly
  have hw := r.wordsPoly
  have hd := r.decoderPoly
  have hs : PolynomiallyBounded slope := by dsimp [slope]; fun_prop
  exact (polynomial_compBound r.tapeCount 254 r.statesPoly hd r.codePoly r.cutPoly hs (hd.add hs)).mono_of_le r.bound

end AdvancedEncryption.RingBTVW.Family

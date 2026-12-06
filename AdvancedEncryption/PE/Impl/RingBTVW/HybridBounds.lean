import PE.Impl.RingBTVW.AHComps
import PE.Impl.RingBTVW.Params.Advantage

/-! Statistical bounds and encoded instances used by the Ring-BTVW hybrid reductions. -/

namespace AdvancedEncryption.RingBTVW

open SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Matrix AdvancedEncryption.RingBTVW.Fresh Cslib
  Cslib.Probability SigabaNeo.Tape SigabaNeo.Tape.XProg
open AdvancedEncryption.PE AdvancedEncryption.PE.BranchingProgram AdvancedEncryption.PE.Gates
open AdvancedEncryption.PE.Gates.BPCircuit AdvancedEncryption.PE.Gates.BPWord AdvancedEncryption.PE.Generic
open AdvancedEncryption.RingBTVW.Prog AdvancedEncryption.RingBTVW.Params
open scoped ENNReal NNReal

section Stat

variable {N K k : ℕ} {hk : 2 ^ K < 2 ^ k} {c : Conf N K k}

/-- **The statistical part from exponents**: attributes at most `2^a`, every term at most
`2^{-(a + s + 3)}`; then `statTerm ≤ 2^{-s}`. -/
theorem statTerm_le_gen {ε : ℝ≥0∞} (a s : ℕ)
    (hA : (Fintype.card PUniv.Attr : ℝ≥0∞) ≤ 2 ^ a)
    (h1 : delta1 (Sdw (N := N) hk) (Fin c.d) ≤ ((2 : ℝ≥0∞) ^ (a + (s + 3)))⁻¹)
    (h6 : delta6 (Sdw (N := N) hk) (Fin c.d) ≤ ((2 : ℝ≥0∞) ^ (a + (s + 3)))⁻¹)
    (hε : ε ≤ ((2 : ℝ≥0∞) ^ (a + (s + 3)))⁻¹) :
    statTerm c hk ε ≤ ((2 : ℝ≥0∞) ^ s)⁻¹ := by
  set x : ℝ≥0∞ := ((2 : ℝ≥0∞) ^ (s + 3))⁻¹
  have m : ∀ {δ : ℝ≥0∞}, δ ≤ ((2 : ℝ≥0∞) ^ (a + (s + 3)))⁻¹ →
      (Fintype.card PUniv.Attr : ℝ≥0∞) * δ ≤ x := fun h =>
    card_mul_le (a := a) (t := s + 3) hA le_rfl h
  unfold statTerm
  calc _ ≤ x + x + x + x + x := by
        gcongr
        exacts [m h1, m hε, m h6, m h1, m h1]
    _ = 5 * x := by ring
    _ ≤ 2 ^ 3 * x := by gcongr; norm_num
    _ = ((2 : ℝ≥0∞) ^ s)⁻¹ := by
        show (2 : ℝ≥0∞) ^ 3 * ((2 : ℝ≥0∞) ^ (s + 3))⁻¹ = _
        rw [Nat.add_comm s 3]; exact two_pow_mul_inv 3 s

/-- **The statistical condition of the hybrid argument from an exponent**: `statTerm ≤ 2^{-s}`
and `λ + 2 ≤ 2 s` give `4 · 2^λ · statTerm² ≤ 1`. -/
theorem stat_of_le {bits : ℕ} {ε : ℝ≥0∞} (s : ℕ) (h : statTerm c hk ε ≤ ((2 : ℝ≥0∞) ^ s)⁻¹)
    (hs : bits + 2 ≤ 2 * s) :
    4 * (2 : ℝ) ^ bits * (statTerm c hk ε).toReal ^ 2 ≤ 1 := by
  have h' := ENNReal.toReal_mono (ENNReal.inv_ne_top.mpr (pow_ne_zero _ two_ne_zero)) h
  rw [ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat] at h'
  have h0 := ENNReal.toReal_nonneg (a := statTerm c hk ε)
  generalize (statTerm c hk ε).toReal = r at *
  have hr : r ^ 2 ≤ (((2 : ℝ) ^ s)⁻¹) ^ 2 := pow_le_pow_left₀ h0 h' 2
  let l := bits
  calc 4 * (2 : ℝ) ^ l * r ^ 2 ≤ 2 ^ 2 * 2 ^ l * (((2 : ℝ) ^ s)⁻¹) ^ 2 := by
        gcongr; norm_num
    _ = 2 ^ (l + 2) / 2 ^ (2 * s) := by rw [← pow_add, inv_pow, ← pow_mul]; ring_nf
    _ ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact pow_le_pow_right₀ (by norm_num) hs

theorem statTerm_ne_top_of_le {ε : ℝ≥0∞} {s : ℕ} (h : statTerm c hk ε ≤ ((2 : ℝ≥0∞) ^ s)⁻¹) :
    statTerm c hk ε ≠ ⊤ :=
  ne_top_of_le_ne_top (ENNReal.inv_ne_top.mpr (pow_ne_zero _ two_ne_zero)) h

end Stat

variable {Inst Sec : Type} [Nonempty Inst] {nI : ℕ} (ienc : FixedEnc Inst nI)
  (setupI : PUniv.Attr → PMF Sec)

/-- The instance words of a step: `true` and the encoding of an instance. -/
def IWof (w : List Bool) : Prop := ∃ i, w = true :: ienc.enc i

/-- The instance of an instance word. -/
noncomputable def instOf : List Bool → Inst := Function.invFun fun i => true :: ienc.enc i

theorem instOf_cons (i : Inst) : instOf ienc (true :: ienc.enc i) = i :=
  Function.leftInverse_invFun (fun a b h => ienc.inj (List.cons_injective h)) i

/-- The setup of the packed challenger (unused by the oracle, which draws from `setupPack`). -/
noncomputable def stOf : PUniv.Attr → PMF (Inst × Sec) :=
  setupPack (instOf ienc) (fun _ => setupI) []

end AdvancedEncryption.RingBTVW

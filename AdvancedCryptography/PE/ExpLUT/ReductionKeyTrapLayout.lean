import PE.ExpLUT.ReductionKeyTrapMath
import PE.ExpLUT.RunKeyGenLaw

/-!
# Coordinates of the short part and of the key

The accumulated correction is stored in the dense order of the short coordinates. The key also
contains the gadget columns at the end of each first block, which the correction leaves alone.
Every position of the key buffer is one of the three kinds listed by `key_cases`.
-/

set_option linter.overlappingInstances false
set_option linter.unusedSectionVars false
set_option maxRecDepth 100000

noncomputable section

namespace AdvancedCryptography.ExpLUT.Red.Key.Trap

open SigabaNeo.Encode

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle

open Samplers

variable (D : Dims)

/-- The helper coordinates and the last columns. -/
abbrev Tail := (Fin (setting D).E.W × Jh D × Col (setting D).τ) ⊕ Col (setting D).τ

def tailPos : Tail D → ℕ
  | .inl (i, k, c) => i * (J2 D * C2 D) + jIdx k * C2 D + colIdx c
  | .inr c => 2 ^ D.b * (J2 D * C2 D) + colIdx c

def pPos : PI D → ℕ
  | .inl (i, w) => i * D.mb + w
  | .inr q => 2 ^ D.b * D.mb + tailPos D q

theorem tailPos_lt (q : Tail D) : tailPos D q < tailLen D := by
  have e : tailLen D = 2 ^ D.b * (J2 D * C2 D) + C2 D := by
    unfold tailLen
    rw [Nat.mul_assoc]
  rw [e]
  rcases q with ⟨i, k, c⟩ | c
  · have hc : colIdx c < C2 D := colIdx_lt c
    have hi : i.val < 2 ^ D.b := i.isLt
    rw [tailPos, Nat.add_assoc]
    exact (mul_add_lt_mul hi (mul_add_lt_mul (jIdx_lt k) hc)).trans_le (Nat.le_add_right _ _)
  · have hc : colIdx c < C2 D := colIdx_lt c
    exact Nat.add_lt_add_left hc _

theorem pPos_lt (x : PI D) : pPos D x < nLp D := by
  rw [← nLp_add]
  rcases x with ⟨i, w⟩ | q
  · have := mul_add_lt_mul (show i.val < 2 ^ D.b from i.isLt) w.isLt
    show i * D.mb + w < 2 ^ D.b * D.mb + tailLen D
    omega
  · have := tailPos_lt D q
    show 2 ^ D.b * D.mb + tailPos D q < 2 ^ D.b * D.mb + tailLen D
    omega

theorem key_short (k : Keyt D) {i w : ℕ} (hi : i < 2 ^ D.b) (hw : w < D.mb) :
    keyF D k (i * BC D + w) = k (.inl (⟨i, hi⟩, .inl ⟨w, hw⟩)) :=
  getD_keyList_B k ⟨i, hi⟩ (.inl ⟨w, hw⟩)

theorem key_gad (k : Keyt D) {i c : ℕ} (hi : i < 2 ^ D.b) (hc : c < D.K) :
    keyF D k (i * BC D + D.mb + c) = k (.inl (⟨i, hi⟩, .inr ⟨c, hc⟩)) := by
  rw [Nat.add_assoc]
  exact getD_keyList_B k ⟨i, hi⟩ (.inr ⟨c, hc⟩)

theorem key_tail (k : Keyt D) (q : Tail D) :
    keyF D k (Arch.kE D + tailPos D q) = k (.inr q) := by
  rcases q with ⟨i, j, c⟩ | c
  · rw [tailPos, ← Nat.add_assoc, ← Nat.add_assoc]
    exact getD_keyList_E _ i j c
  · rw [tailPos, ← Nat.add_assoc, ← Nat.mul_assoc (2 ^ D.b) (J2 D)]
    exact getD_keyList_L k c

/-- Every position of the key buffer is a short coordinate of a first block, a gadget
coordinate of a first block, or a coordinate of the tail. -/
theorem key_cases {P : ℕ → Prop}
    (hs : ∀ i (_ : i < 2 ^ D.b) w, w < D.mb → P (i * BC D + w))
    (hg : ∀ i (_ : i < 2 ^ D.b) c, c < D.K → P (i * BC D + D.mb + c))
    (ht : ∀ q : Tail D, P (Arch.kE D + tailPos D q)) : ∀ r < KC D, P r := by
  intro r hr
  obtain ⟨x, rfl⟩ : ∃ x : KColt D, r = (KGB.eK D x : ℕ) :=
    ⟨(KGB.eK D).symm ⟨r, hr⟩, by rw [Equiv.apply_symm_apply]⟩
  rcases x with ⟨i, w | c⟩ | ⟨i, j, c⟩ | c
  · rw [KGB.eK_B]
    exact hs i i.isLt w w.isLt
  · rw [KGB.eK_B]
    have h := hg i i.isLt c c.isLt
    rwa [Nat.add_assoc] at h
  · rw [KGB.eK_E]
    have h : P (Arch.kE D + (i * (J2 D * C2 D) + jIdx j * C2 D + colIdx c)) := ht (.inl (i, j, c))
    rwa [← Nat.add_assoc, ← Nat.add_assoc] at h
  · rw [KGB.eK_L]
    have h : P (Arch.kE D + (2 ^ D.b * (J2 D * C2 D) + colIdx c)) := ht (.inr c)
    rwa [← Nat.add_assoc, ← Nat.mul_assoc (2 ^ D.b) (J2 D)] at h

end AdvancedCryptography.ExpLUT.Red.Key.Trap

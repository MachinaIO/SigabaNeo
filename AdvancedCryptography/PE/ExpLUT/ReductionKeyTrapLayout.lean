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

open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.OracleXf SigabaNeo.Lattices Cslib
open Arch Dim Arch.EncRun Oracle

open Samplers

variable (D : Dims)

/-- The helper coordinates and the last columns. -/
abbrev Tail := (Fin (setting D).E.W × Jh D × Col (setting D).τ) ⊕ Col (setting D).τ

def tailPos : Tail D → ℕ
  | .inl (i, k, c) => i * (J2 D * C2 D) + jI D k * C2 D + cIdx c
  | .inr c => 2 ^ D.b * (J2 D * C2 D) + cIdx c

def pPos : PI D → ℕ
  | .inl (i, w) => i * D.mb + w
  | .inr q => 2 ^ D.b * D.mb + tailPos D q

theorem cIdx_lt (c : Col (setting D).τ) : cIdx c < C2 D := by
  have h1 : (c.1 : ℕ) < 2 := c.1.isLt
  have h2 : (c.2 : ℕ) < D.K := c.2.isLt
  unfold cIdx C2
  change (c.1 : ℕ) * D.K + c.2 < 2 * D.K
  nlinarith

theorem jI_lt (k : Jh D) : jI D k < J2 D := by
  have h1 : (k.1 : ℕ) < D.b := k.1.isLt
  have h2 : (k.2 : ℕ) < 2 := k.2.isLt
  unfold jI J2
  omega

theorem tailPos_lt (q : Tail D) : tailPos D q < tailLen D := by
  have e : tailLen D = 2 ^ D.b * (J2 D * C2 D) + C2 D := by
    unfold tailLen
    rw [Nat.mul_assoc]
  rw [e]
  rcases q with ⟨i, k, c⟩ | c
  · have h := lt_blk (show i.val < 2 ^ D.b from i.isLt) (lt_blk (jI_lt D k) (cIdx_lt D c))
    have e2 : tailPos D (.inl (i, k, c)) = i * (J2 D * C2 D) + jI D k * C2 D + cIdx c := rfl
    rw [e2]
    generalize J2 D * C2 D = X at h ⊢
    omega
  · have h := cIdx_lt D c
    have e2 : tailPos D (.inr c) = 2 ^ D.b * (J2 D * C2 D) + cIdx c := rfl
    rw [e2]
    generalize J2 D * C2 D = X
    omega

theorem pPos_lt (x : PI D) : pPos D x < nLp D := by
  rw [← nLp_add]
  rcases x with ⟨i, w⟩ | q
  · have := lt_blk (show i.val < 2 ^ D.b from i.isLt) w.isLt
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
    keyF D k (Key.kE D + tailPos D q) = k (.inr q) := by
  rcases q with ⟨i, j, c⟩ | c
  · rw [tailPos, ← Nat.add_assoc, ← Nat.add_assoc]
    exact getD_keyList_E _ i j c
  · rw [tailPos, ← Nat.add_assoc]
    exact getD_keyList_L _ c

/-- Every position of the key buffer is a short coordinate of a first block, a gadget
coordinate of a first block, or a coordinate of the tail. -/
theorem key_cases {P : ℕ → Prop}
    (hs : ∀ i (_ : i < 2 ^ D.b) w, w < D.mb → P (i * BC D + w))
    (hg : ∀ i (_ : i < 2 ^ D.b) c, c < D.K → P (i * BC D + D.mb + c))
    (ht : ∀ q : Tail D, P (Key.kE D + tailPos D q)) : ∀ r < KC D, P r := by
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
    have h : P (Key.kE D + (i * (J2 D * C2 D) + jI D j * C2 D + cIdx c)) := ht (.inl (i, j, c))
    rwa [← Nat.add_assoc, ← Nat.add_assoc] at h
  · rw [KGB.eK_L]
    have h : P (Key.kE D + (2 ^ D.b * (J2 D * C2 D) + cIdx c)) := ht (.inr c)
    rwa [← Nat.add_assoc] at h

end AdvancedCryptography.ExpLUT.Red.Key.Trap

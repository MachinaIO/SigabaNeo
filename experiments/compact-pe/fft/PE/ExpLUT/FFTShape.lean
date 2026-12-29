import PE.ExpLUT.RunStripeRules

/-!
# One fixed buffer for a breadth-first product

An active parent at recursion depth i represents a prefix of length
2^(r+i). Splitting its entries into B children doubles that length.
The transform over all parents costs a factor eight in temporary cells.
Reserve a single large power of two. Its exponent permits both parities
of every candidate split with no subtraction or division in Size.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Sweep

open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid

def bound (S : ℕ) : Size := .add (.add (.add (.const (addr S)) ell) (.clog2 (.add ell 1))) 1
def addrBits (S : ℕ) : Size := 2 * bound S + 6
def total (S : ℕ) : Size := .pow2 (addrBits S)
def signedBits (S : ℕ) : Size := 4 * addrBits S + 6

def splits (S κ : ℕ) := addr S + Nat.clog 2 (κ+1) + Nat.clog 2 (Nat.clog 2 (κ+1)+1) + 1
def R (S κ : ℕ) := 2 * splits S κ + 6
def L (S κ : ℕ) := 2 ^ R S κ
def arena (S κ : ℕ) : Plan := ⟨0, 2 ^ (2 * splits S κ + 3), by positivity⟩

variable (S κ : ℕ)

theorem sizes :
    (bound S).evalK κ = splits S κ ∧ (addrBits S).evalK κ = R S κ ∧
    (total S).evalK κ = L S κ ∧ (signedBits S).evalK κ = 4 * R S κ + 6 :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem span_arena : span (arena S κ) = L S κ := by
  rw [span,mul_comm,area]
  simp only [arena,Plan.m,Plan.B,pow_zero,one_mul]
  rw [show 8 = 2^3 by decide, ← pow_add, L,R]
  congr 1
  omega

private theorem log_ub (l : ℕ) : Nat.clog 2 (l+1) ≤ l :=
  Nat.clog_le_of_le_pow (Nat.lt_two_pow_self (n := l))

theorem capacity :
    ringExp S κ + Nat.clog 2 (ringExp S κ + 1) + 3 ≤ R S κ := by
  let l := Nat.clog 2 (κ+1)
  let h := Nat.clog 2 (l+1)
  have hh : h ≤ l := log_ub l
  have hp : l+1 ≤ 2^h := Nat.le_pow_clog (by decide : 1 < 2) _
  have hb : addr S + 5 ≤ 2^(addr S+4) := Nat.lt_two_pow_self
  have he : ringExp S κ = addr S + 1 + 2*l + h := rfl
  have hr : R S κ = 2 * (addr S + l + h + 1) + 6 := rfl
  have hcl : Nat.clog 2 (ringExp S κ + 1) ≤ addr S + 4 + h := by
    apply Nat.clog_le_of_le_pow
    rw [pow_add]
    apply le_trans _ (Nat.mul_le_mul hb hp)
    nlinarith
  omega

theorem signed_room : 4 * R S κ + 6 + 1 < (dims S κ).K := by
  have hl := log_ub (Nat.clog 2 (κ+1))
  have hv : logUnit S κ ≤ volume S κ :=
    Nat.le_mul_of_pos_left _ (by have := sixteen_le_unit S κ; omega)
  change _ < 8 * volume S κ
  unfold R splits
  unfold logUnit at hv
  omega

theorem fits_q : L S κ < (dims S κ).q := by
  have := signed_room S κ
  have hh := Nat.pow_le_pow_right (show 0 < 2 by decide)
    (show R S κ + 2 ≤ (dims S κ).K by omega)
  rw [pow_add] at hh
  have := Nat.two_pow_pos (R S κ)
  unfold L Dims.q
  omega

theorem candidate {z parity : ℕ} (hz : z < splits S κ) (hp : parity < 2) :
    2 * (z+2) + parity + 3 ≤ R S κ := by unfold R; omega

theorem covers {e : ℕ} (he : 4 ≤ e) (hu : e ≤ ringExp S κ) :
    ∃ z < splits S κ, ∃ δ < 2, e = 2 * (z+2) + δ := by
  unfold ringExp at hu
  unfold splits
  exact ⟨e/2-2,by omega,e%2,by omega,by omega⟩

theorem total_order : IsTheta (total S).evalK ⟨2,2⟩ :=
  Size.order_sound (e := total S) rfl

theorem memory_order : IsTheta ((total S) * (width S)).evalK ⟨3,3⟩ :=
  Size.order_sound (e := (total S) * (width S)) rfl

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Sweep

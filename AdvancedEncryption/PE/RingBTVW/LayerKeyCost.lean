import PE.RingBTVW.LayerKeyMachine
import PE.RingBTVW.LayerSetupLower

namespace AdvancedEncryption.RingBTVW.LayerProgram

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg Family RingBTVW.Algo

theorem proposal_length (m : ℕ) : (tryConfig m).m =
    (columns m + (1+(2*digits m+2*digits m)))*degree m*boxBits m := by
  change Fintype.card (Coef (columns m) (TrapCol (digits m)) (degree m)) * _ = _
  rw [← nCoef_eq_card,nCoef_trap]

/-- Number of fresh bits in the single box-rejection proposal at each layer count. -/
theorem proposal_tight (S : ℕ) (hS : 0 < S) :
    TightCost (fun n => (tryConfig (parameterIndex S n)).m) (.polynomial 12 (by decide)) := by
  let m := parameterIndex S
  have hb : PolyCost (fun n => boxBits (m n)) 2 := (PolyCost.const _).mul ((scale_upper S).pow 2)
  have htrap := (PolyCost.const 1).add (((PolyCost.const 2).mul (digits_upper S)).add
    ((PolyCost.const 2).mul (digits_upper S)))
  have upper := (((columns_upper S).add htrap).mul (ring_upper S)).mul hb
  simp only [proposal_length]
  apply TightCost.of_polynomial _ (upper.costLe (by decide)) 1
  apply Filter.Eventually.of_forall
  intro n
  have hs := scale_ge_layers S n hS
  have hd : n^6 ≤ columns (m n) := (Nat.pow_le_pow_left hs 6).trans
    ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos 65)).trans_eq (columns_eq _).symm)
  have hN : n^4 ≤ degree (m n) := (Nat.pow_le_pow_left hs 4).trans
    ((Nat.le_mul_of_pos_left _ (Nat.two_pow_pos 36)).trans_eq (degree_eq _).symm)
  have hB : n^2 ≤ boxBits (m n) :=
    (Nat.pow_le_pow_left hs 2).trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 51056224))
  have lb : n^12 ≤ (columns (m n)+(1+(2*digits (m n)+2*digits (m n))))*degree (m n)*boxBits (m n) := by
    calc n^12 = n^6*n^4*n^2 := by ring
         _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul (hd.trans (Nat.le_add_right ..)) hN) hB
  rw [one_mul]
  convert (show (n:ℝ)^12 ≤ ((_ : ℕ):ℝ) from by exact_mod_cast lb) using 1; norm_num [m]

private theorem loadClock (offset count : ℕ) (l : Fin 7 → ℕ) :
    (count/2)^2 ≤ timeBoundT (loadRows offset count) l := by
  unfold loadRows
  iterate 3 apply le_trans _ (Nat.le_add_left ..)
  apply le_trans _ (Nat.le_add_right ..)
  exact natP_clock_lower (by decide) count _

/-- The public-row loader constructs a counter for the entire public array. Its
quadratic scan is charged even before the first homomorphic NAND is evaluated. -/
theorem publicKey_clock_lower (S n : ℕ) (hS : 0 < S) :
    n^34 ≤ (publicKeyMachine S hS n).time := by
  let m := parameterIndex S n
  let count := arrayBits (N := degree m) n (digit_capacity m)
  have h : 2*n^17 ≤ count := public_array_lower S n hS
  have lower : n^34 ≤ (count/2)^2 := by
    rw [show 34 = 17*2 by decide,pow_mul]
    exact Nat.pow_le_pow_left (by omega) 2
  apply lower.trans
  unfold publicKeyMachine
  change _ ≤ (_ + timeBoundT (publicKeyProgram ..) _ + _)
  apply le_trans _ (Nat.le_add_right ..)
  apply le_trans _ (Nat.le_add_left ..)
  unfold publicKeyProgram
  apply le_trans _ (Nat.le_add_left ..)
  unfold keyBody
  apply le_trans _ (Nat.le_add_left ..)
  apply le_trans _ (Nat.le_add_right ..)
  change _ ≤ timeBoundT (matrixProgram ..) _
  unfold matrixProgram
  apply le_trans _ (Nat.le_add_right ..)
  unfold evaluateRows
  apply le_trans _ (Nat.le_add_right ..)
  change _ ≤ timeBoundT (bundleLoader ..) _
  unfold bundleLoader
  apply le_trans _ (Nat.le_add_left ..)
  apply le_trans _ (Nat.le_add_right ..)
  exact loadClock _ _ _

end AdvancedEncryption.RingBTVW.LayerProgram

import PE.Impl.ExpLUT.Asymptotic.RedLayout
import PE.Impl.ExpLUT.Asymptotic.EncStates
import PE.Impl.ExpLUT.Prog.RedSetupPSize

/-! Certified resources of the simulator's setup routine for any polynomial instance length. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic

open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.XProg
open Prog AdvancedEncryption.RingBTVW.Prog

private theorem poly_fl : PolyBound (fun n => bFl (dims n) (floodBits n)) :=
  (flooded polynomial_modulusBits ((PolynomiallyBounded.const 400).mul (PolynomiallyBounded.id.add (.const 1)))).count
    (polynomial_flood_count.mul polynomial_degree)

private theorem poly_zr : PolyBound (fun n => bZr (dims n)) :=
  (coefficient_coin 1 0).count polynomial_programming_count

private theorem poly_uniform : PolynomiallyBounded (fun n => mU (dims n)) :=
  polynomial_uniform_count.mul (polynomial_degree.mul polynomial_modulusBits)

private noncomputable def scratch (D : Dims) (e x : ℕ) := x+128 + mU D + D.K + nU D*D.N + (bFl D e).S₀ + (bZr D).S₀

private theorem scratch_ok (D : Dims) (e x : ℕ) : RsHyp D e x (scratch D e x) := by
  constructor <;> unfold scratch <;> omega

private theorem poly_scratch {x : ℕ → ℕ} (hx : PolynomiallyBounded x) :
    PolynomiallyBounded (fun n => scratch (dims n) (floodBits n) (x n)) := by
  have u := poly_uniform
  have f := poly_fl.threshold
  have z := poly_zr.threshold
  have c := polynomial_uniform_count
  unfold scratch
  exp_poly

private theorem poly_time {x s : ℕ → ℕ} (hx : PolynomiallyBounded x) (hs : PolynomiallyBounded s) :
    PolynomiallyBounded (fun n => rsT (dims n) (floodBits n) (x n) (s n)) := by
  have u := poly_uniform
  have c := polynomial_uniform_count
  have f := poly_fl.scratch
  have a := poly_fl.append
  have z := poly_zr.scratch
  have b := poly_zr.append
  have t := poly_fl.clock (hs.add u) ((hs.add polynomial_modulusBits).add u)
  have v := poly_zr.clock ((hs.add u).add a) (((hs.add polynomial_modulusBits).add u).add f)
  unfold rsT rsM preT ucT' XProg.countT tCoin appT'
  exp_poly

private theorem poly_length {s : ℕ → ℕ} (hs : PolynomiallyBounded s) :
    PolynomiallyBounded (fun n => rsL (dims n) (floodBits n) (s n)) :=
  ((hs.add poly_uniform).add poly_fl.append).add poly_zr.append

theorem reduction_setup_resources {x : ℕ → ℕ} (hx : PolynomiallyBounded x) :
    PolynomiallyBounded (fun n => timeBoundT (setupRX (dims n) (R := 245) (by decide) (floodBits n)) (io2 (x n) 128 0)) ∧
    PolynomiallyBounded (fun n => lenBoundT (setupRX (dims n) (R := 245) (by decide) (floodBits n)) (io2 (x n) 128 0) 0) := by
  have h := poly_scratch hx
  exact ⟨(poly_time hx h).mono_of_le (fun n => time_setupRX (by decide) _ _ _ le_rfl le_rfl (scratch_ok ..)),
    (poly_length h).mono_of_le (fun n => len_setupRX (by decide) _ _ _ le_rfl le_rfl (scratch_ok ..) 0)⟩

theorem reduction_setup_workspace {x : ℕ → ℕ} (hx : PolynomiallyBounded x) :
    ∃ s : ℕ → ℕ, PolynomiallyBounded s ∧ ∀ n i,
      lenBoundT (setupRX (dims n) (R := 245) (by decide) (floodBits n)) (io2 (x n) 128 0) i ≤ s n := by
  refine ⟨_,poly_length (poly_scratch hx),fun n i => ?_⟩
  apply (len_setupRX (R := 245) (by decide) (floodBits n) _ _ le_rfl le_rfl (scratch_ok (dims n) _ (x n)) i).trans
  simp only [io2_apply]; split_ifs <;> omega

theorem reduction_setup_states : PolynomiallyBounded (fun n => (setupRX (dims n) (R := 245) (by decide) (floodBits n)).size) := by
  have hf := polynomial_flood_count.mul polynomial_degree
  have hz := polynomial_programming_count
  have hs := flood_size
  let m n := mU (dims n) + (dims n).K*((dims n).N*(dims n).K)
  have hm : PolynomiallyBounded m := poly_uniform.add (polynomial_modulusBits.mul (polynomial_degree.mul polynomial_modulusBits))
  have hcanon : PolynomiallyBounded (fun n => (unifCanonP (dims n).N (dims n).K (nU (dims n))).size) := by
    apply PolynomiallyBounded.mono_of_le _ (fun n => size_unifCanonP_le (D := dims n) (m := m n) ?_ ?_)
    · exp_poly
    all_goals apply Nat.lt_of_le_of_lt _ (Nat.lt_two_pow_self (n := m _)); dsimp [m,mU]; omega
  have hfl : PolynomiallyBounded (fun n => (repF (nFl (dims n)*(dims n).N) (entF (dims n).K (floodBits n))).size) := by
    apply PolynomiallyBounded.mono_of_le _ (fun n => size_repF_le _ (n := nFl (dims n)*(dims n).N) Nat.lt_two_pow_self)
    exp_poly
  have hzr : PolynomiallyBounded (fun n => (coinsF (nZ (dims n))).size) := by
    apply PolynomiallyBounded.mono_of_le _ (fun n => size_coinsF_le (n := nZ (dims n)) Nat.lt_two_pow_self)
    exp_poly
  simp only [size_setupRX_eq]
  exp_poly

end AdvancedEncryption.ExpLUT.Asymptotic

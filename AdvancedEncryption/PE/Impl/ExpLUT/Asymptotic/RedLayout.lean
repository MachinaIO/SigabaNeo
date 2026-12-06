import PE.Impl.ExpLUT.Asymptotic.EncLayout
import PE.Impl.ExpLUT.Prog.RedSetupPDc
import PE.Impl.ExpLUT.Prog.DecTimeConf

/-! Size bounds of the encoded circular instance, raw handler state, decoder and replies. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic

open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.XProg
open SigabaNeo.Lattices.RingLWEWord (encLen)
open Prog AdvancedEncryption.PE.Generic

@[fun_prop] theorem polynomial_rows : PolynomiallyBounded (fun n => rowsD (dims n)) := by
  simp only [rowsD_eq, mCirc, show ∀ n, (dims n).b = 22 from fun _ => rfl]
  exp_poly

@[fun_prop] theorem polynomial_decoder_bits : PolynomiallyBounded (fun n => decT (dims n)) := by
  unfold decT; have h := polynomial_rows; exp_poly

@[fun_prop] theorem polynomial_instance_bits : PolynomiallyBounded
    (fun n => encLen (rowsD (dims n)) (dims n).N (dims n).K) := by
  unfold encLen; have h := polynomial_rows; exp_poly

@[fun_prop] theorem polynomial_uniform_count : PolynomiallyBounded (fun n => nU (dims n)) := by
  simp only [nU_eq, show ∀ n, (dims n).b = 22 from fun _ => rfl]
  exp_poly

@[fun_prop] theorem polynomial_programming_count : PolynomiallyBounded (fun n => nZ (dims n)) := by
  simp only [nZ_eq, show ∀ n, (dims n).b = 22 from fun _ => rfl]
  exp_poly

theorem polynomial_stateword : PolynomiallyBounded (fun n => WR (dims n)) := by
  unfold WR; have h := polynomial_rows; exp_poly

theorem polynomial_raw : PolynomiallyBounded (fun n => (w8Codes (rawEnc (dims n))).nS) := by
  simp only [nS_rawEnc, nFl_eq,show ∀ n, (dims n).b = 22 from fun _ => rfl]
  have hu := polynomial_uniform_count
  have hz := polynomial_programming_count
  have hr := polynomial_rows
  exp_poly

theorem polynomial_state_bound : PolynomiallyBounded (fun n => stateBound (w8Codes (rawEnc (dims n))) (WR (dims n))) :=
  polynomial_stateword.max ((((PolynomiallyBounded.const 1).add (.const 128)).add polynomial_raw).add (.const 3))

noncomputable def decoder (n : ℕ) := decR (dims n) (encLen (rowsD (dims n)) (dims n).N (dims n).K)

theorem polynomial_decoder_time : PolynomiallyBounded (fun n => (decoder n).time) := by
  apply PolynomiallyBounded.mono_of_le _ (fun n => time_decodeMX_le false (dims n).K (decT (dims n)) _)
  have ht := polynomial_decoder_bits
  have hf := polynomial_instance_bits
  exp_poly

theorem polynomial_decoder_states : PolynomiallyBounded (fun n => (decoder n).states) := by
  let m n := (dims n).K+decT (dims n)+1
  have hm : PolynomiallyBounded m := (polynomial_modulusBits.add polynomial_decoder_bits).add (.const 1)
  apply PolynomiallyBounded.mono_of_le _ (fun n => states_decodeMX_le false (m := m n) ?_ ?_)
  · exp_poly
  all_goals apply Nat.lt_of_le_of_lt _ Nat.lt_two_pow_self; dsimp [m]; omega

end AdvancedEncryption.ExpLUT.Asymptotic

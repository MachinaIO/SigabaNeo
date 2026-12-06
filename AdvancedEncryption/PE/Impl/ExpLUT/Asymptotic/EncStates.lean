import SigabaNeoStd.Machines.Prog.PolynomialWitness
import PE.Impl.ExpLUT.Asymptotic.EncLayout
import PE.Impl.ExpLUT.Asymptotic.SamplerCost

/-! Transition table size of the growing encryption machine. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic

open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape SigabaNeo.Tape.XProg Cslib
open Prog Prog.EncW AdvancedEncryption.RingBTVW.Prog

private theorem count_size {k} (a b : Fin k) (p : XProg k) {f : ℕ → ℕ} (h : PolynomiallyBounded f) :
    PolynomiallyBounded (fun n => (withCount a b (f n) p).size) := by
  apply PolynomiallyBounded.mono_of_le (g := fun n => 195*f n+36+p.size+(XProg.prog (.prim (.clear a))).size)
  · exp_poly
  · intro n
    have := size_natP_le a b (f n) (f n) (Nat.lt_two_pow_self)
    simp only [withCount, XProg.size_seq]; omega

private theorem leaf_size (L : ℕ) (v : ℤ) : PolynomiallyBounded (fun n => (leafP (dims n).K L v).size) := by
  have h := count_size (3 : Fin 7) 4 (XProg.forN 4 3 (bitAp 0 (decide (v < 0))))
    (polynomial_modulusBits.tsub (fun _ => L))
  simp only [leafP, XProg.size_seq]
  exp_poly

private theorem chain_size (η L j : ℕ) : ∀ f, PolynomiallyBounded (fun n => (chainPM (dims n).K L η f j).size)
  | 0 => leaf_size _ _
  | f+1 => by
    have h := leaf_size L (mv ((j:ℤ)-η))
    have h' := chain_size η L (j+1) f
    simp only [chainPM, XProg.size_seq, XProg.size_ifBlank]
    exp_poly

private theorem cbd_size : PolynomiallyBounded (fun n => (cbdPM 16 6 (dims n).K).size) := by
  have h := chain_size 16 6 0 (16+16)
  simp only [cbdPM, XProg.size_seq]
  exp_poly

theorem flood_size : PolynomiallyBounded (fun n => (entF (dims n).K (floodBits n)).size) := by
  have he : PolynomiallyBounded floodBits := (PolynomiallyBounded.const 400).mul (PolynomiallyBounded.id.add (.const 1))
  have h := count_size (3 : Fin 7) 4 (XProg.forN 4 3 (coinAp 0 2))
    (he.mono_of_le (fun n => Nat.min_le_left (floodBits n) (dims n).K))
  have h' := count_size (3 : Fin 7) 4 (XProg.forN 4 3 (bitAp 0 false)) (polynomial_modulusBits.tsub floodBits)
  exact h.add h'

private theorem prepare_size : PolynomiallyBounded (fun n => (EncIO.prepare (dims n) 16 6 (floodBits n)).size) := by
  let m n := nEncSmall (dims n)*(dims n).N + nFl (dims n)*(dims n).N + (dims n).N
  have hm : PolynomiallyBounded m := ((polynomial_small_count.mul polynomial_degree).add
    (polynomial_flood_count.mul polynomial_degree)).add polynomial_degree
  apply PolynomiallyBounded.mono_of_le (g := fun n => 2*(cbdPM 16 6 (dims n).K).size +
    (entF (dims n).K (floodBits n)).size + 585*m n +10441)
  · have hc := cbd_size
    have hf := flood_size
    exp_poly
  · intro n
    have h : m n < 2^m n := Nat.lt_two_pow_self
    apply size_prepare_le <;> apply Nat.lt_of_le_of_lt _ h <;> dsimp [m] <;> omega

theorem polynomial_enc_states : PolynomiallyBounded (fun n => (encProgram (dims n) 16 6 (floodBits n)).size) := by
  have hp := prepare_size
  have hi := polynomial_enc_init
  have hn : PolynomiallyBounded (fun n => (normalizeInputsP (dims n)).size) := by
    apply PolynomiallyBounded.mono_of_le _ (fun n => size_normalizeInputsP (dims n))
    unfold publicLength
    have h := polynomial_enc_public
    have h' := polynomial_enc_coins
    exp_poly
  have hc : PolynomiallyBounded (fun n => (encCoreP (dims n)).size) := by
    simp only [EncW.size_encCoreP,show ∀ n, (dims n).b = 22 from fun _ => rfl]
    exact PolynomiallyBounded.const _
  apply PolynomiallyBounded.mono_of_le _ (fun n => size_encProgram_le (dims n) 16 6 (floodBits n))
  exp_poly

set_option maxRecDepth 60000 in
set_option maxHeartbeats 8000000 in
theorem encryption_states_degree :
    PolyCost (fun n => (encProgram (dims n) 16 6 (floodBits n)).size) 12 := by
  extract_poly_cost polynomial_enc_states

end AdvancedEncryption.ExpLUT.Asymptotic

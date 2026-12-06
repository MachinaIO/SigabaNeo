import PE.Impl.ExpLUT.Asymptotic.FamilyPolynomial
import PE.Impl.ExpLUT.Prog.EncInitSize

/-! Polynomial lengths of the public, random and literal fields used by encryption. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic

open Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Tape
open Prog Prog.EncW Prog.EncConf

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

local macro "layout_poly" : tactic => `(tactic| (
  have hb : PolynomiallyBounded (fun n => (dims n).b) := PolynomiallyBounded.const 22
  simp only [fixedSize, BCol, Wb, Jh, Col, Dig, Pos, Enum.length_prod, Prog.len_sum, Prog.len_fin]
  exp_poly))

theorem polynomial_enc_public : PolynomiallyBounded (fun n => fixedSize (mpkEnc (dims n))) := by
  layout_poly

theorem polynomial_ciphertext : PolynomiallyBounded (fun n => fixedSize (ctEnc (dims n))) := by
  layout_poly

theorem polynomial_enc_coins : PolynomiallyBounded (fun n => coinLength (dims n)) := by
  unfold coinLength
  layout_poly

theorem polynomial_enc_input : PolynomiallyBounded (fun n => encInputLength (dims n)) := by
  have h := polynomial_enc_public
  unfold encInputLength
  exp_poly

private theorem polynomial_init_public :
    PolynomiallyBounded (fun n => (((publicInitOps (dims n)).map InitOp.cost).sum)) := by
  simp only [publicInitOps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, InitOp.cost]
  layout_poly

private theorem polynomial_init_coins :
    PolynomiallyBounded (fun n => (((coinInitOps (dims n)).map InitOp.cost).sum)) := by
  simp only [coinInitOps, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, InitOp.cost]
  layout_poly

private theorem polynomial_init_template :
    PolynomiallyBounded (fun n => (((templateInitOps (dims n)).map InitOp.cost).sum)) := by
  have hct := polynomial_ciphertext
  have hr : PolynomiallyBounded (fun n => rotationSum (dims n)) :=
    .mono_of_le ((PolynomiallyBounded.const 16).mul polynomial_degree) (fun n => rotationSum_le (dims n))
  have hg : PolynomiallyBounded (fun n => gD (dims n)) := by
    unfold gD Lattices.gGen
    apply PolynomiallyBounded.add (.const 1)
    apply PolynomiallyBounded.mono_of_le ((PolynomiallyBounded.const 2).mul polynomial_degree)
    exact fun _ => Nat.div_le_self ..
  simp only [cost_templates_formula]
  exp_poly

theorem polynomial_enc_init : PolynomiallyBounded (fun n => ((encInitOps (dims n)).map InitOp.cost).sum) := by
  simp only [encInitOps, List.map_append, List.sum_append]
  exact (polynomial_init_public.add polynomial_init_coins).add polynomial_init_template

end AdvancedEncryption.ExpLUT.Asymptotic

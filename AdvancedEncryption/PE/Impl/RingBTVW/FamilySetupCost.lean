import PE.Impl.RingBTVW.FamilyMachines
import PE.Impl.RingBTVW.Params.FamilyPolynomial
import PE.Impl.RingBTVW.Prog.SetupConfA

/-! # The clock of the compiled setup along the Ring-BTVW family -/

namespace AdvancedEncryption.RingBTVW.Family

open Cslib SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Sym SigabaNeo.Tape.XProg
open AdvancedEncryption.RingBTVW.Prog AdvancedEncryption.RingBTVW.Prog.TightS

@[fun_prop] theorem polynomial_succ {f : ℕ → ℕ} (hf : PolynomiallyBounded f) :
    PolynomiallyBounded (fun n => (f n).succ) := hf.add (.const 1)

variable (n : ℕ)

theorem sampler_width : (sampler n).B.a = modulusBits n := by
  change (bCbd 16 6 _).a = _
  simp [bCbd, Bnd.seq, Bnd.rep_a, bChain_a _ _ (modulus_ge_six n), bCoin2, bStep, Bnd.ite, Bnd.prim]

theorem sampler_scratch : (sampler n).B.s = 64 := by
  change (bCbd 16 6 _).s = _
  simp [bCbd, Bnd.seq, Bnd.rep_s, bChain_s, bCoin2, bStep, Bnd.ite, Bnd.prim]

theorem sampler_threshold : (sampler n).B.S₀ ≤ modulusBits n := by
  have h₁ := Bnd.rep_S₀_le bCoin2 (16+16)
  have h₂ := Bnd.rep_S₀_le (Bnd.prim 0 1) 16
  have h₃ := Bnd.rep_S₀_le bStep 16
  have h₄ := Bnd.rep_S₀_le (((Bnd.prim 0 0).ite (Bnd.prim 0 0)).seq (Bnd.prim 0 0)) 16
  have h₅ := bChain_S₀_le (modulusBits n) 6 (16+16)
  change (bCbd 16 6 _).S₀ ≤ _
  simp only [bCbd, Bnd.seq, bCoin2, bStep, Bnd.prim, Bnd.ite] at *
  have := modulus_ge_six n
  omega

def samplerFactor (n : ℕ) := 1000000*(modulusBits n+1)

theorem sampler_linear : Lin (sampler n).B.T (samplerFactor n) (samplerFactor n) := by
  have hC := lin_bChain (modulusBits n) 6 (lin_bLeaf _ 6) (16+16)
  have hD := lin_Bseq (lin_Bite (lin_Bprim 0 0) (lin_Bprim 0 0)) (lin_Bprim 0 0)
  have h := lin_Bseq (lin_Brep lin_bCoin2 (16+16)) (lin_Bseq (lin_Brep (lin_Bprim 0 1) 16)
    (lin_Bseq (lin_Brep lin_bStep 16) (lin_Bseq (lin_Brep hD 16) hC)))
  apply h.mono <;>
    simp only [Bnd.rep_a, Bnd.rep_s, bCoin2, bStep, Bnd.ite, Bnd.seq, Bnd.prim, samplerFactor] <;>
    omega

/-- Coefficients of a fixed symbolic resource polynomial may be queried at any list of
polynomially bounded parameter functions. -/
inductive PolyEnv : (ℕ → List ℕ) → Prop
  | nil : PolyEnv (fun _ => [])
  | cons {f ρ} : PolynomiallyBounded f → PolyEnv ρ → PolyEnv (fun n => f n :: ρ n)

theorem PolyEnv.head {ρ} (h : PolyEnv ρ) : PolynomiallyBounded (fun n => (ρ n).headD 0) := by
  cases h with
  | nil => exact .const _
  | cons h _ => exact h

theorem PolyEnv.tail {ρ} (h : PolyEnv ρ) : PolyEnv (fun n => (ρ n).tail) := by
  cases h with
  | nil => exact .nil
  | cons _ h => exact h

theorem PolyEnv.monomial {ρ} (h : PolyEnv ρ) (m : Mono) :
    PolynomiallyBounded (fun n => mEval (ρ n) m) := by
  induction m generalizing ρ with
  | nil => exact .const _
  | cons x xs ih => exact (h.head.pow x).mul (ih h.tail)

@[fun_prop] theorem PolyEnv.eval {ρ} (h : PolyEnv ρ) (p : Poly) :
    PolynomiallyBounded (fun n => pEval (ρ n) p) := by
  induction p with
  | nil => exact .const _
  | cons a p ih => exact ((PolynomiallyBounded.const a.2).mul (h.monomial a.1)).add ih

private def setupEnv (n : ℕ) : List ℕ :=
  [0, degree n, modulusBits n, digits n, columns n, 2^16, modulusBits n, modulusBits n, 64, nA]

private theorem env : PolyEnv setupEnv := by
  unfold setupEnv
  repeat' first | apply PolyEnv.cons | exact PolyEnv.nil | fun_prop

theorem polynomial_setup_clock : PolynomiallyBounded (fun n => ((machines n).setup).time) := by
  apply PolynomiallyBounded.mono_of_le (g := fun n => setupF (degree n) (modulusBits n) (digits n)
    (columns n) (2^16) (modulusBits n) (modulusBits n) 64 (samplerFactor n) (samplerFactor n) nA)
  · have polys (p : Poly) := env.eval p
    have det : PolynomiallyBounded (fun n => detCostT (setupEnv n)) := by
      unfold detCostT appT' frT' bnd
      fun_prop
    unfold setupF lxB countT tCoin samplerFactor
    dsimp only
    try change PolynomiallyBounded _

    fun_prop (disch := first | exact env | exact det)
  · intro n
    have h := time_setupMP_le_setupF (digit_capacity n) (config n) (sampler n) (2^16)
      (modulusBits n) nInS_le_2_16 (Nat.one_le_two_pow) (sampler_threshold n) (sampler_linear n)
    rw [sampler_width, sampler_scratch] at h
    exact h

end AdvancedEncryption.RingBTVW.Family

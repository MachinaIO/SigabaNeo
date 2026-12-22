import PE.ExpLUT.Practical.IR.WordInverse

/-! The signed real inverse and its final integer center agree exactly with direct truncation. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Word
open _root_.ExpLUT.LDL

open FixedPoint FastTransform

open SpectralSampler Source ConcreteTV ConcreteSpectral
open scoped ComplexConjugate Matrix
variable {P : Profile p} {I : Input p} {d : ℕ} {s γ K L U e : ℝ} {u : Output}


theorem Reads.real {v : C} {a : ℂ} (h : Reads v a) : Represents v.re a.re := by
  obtain ⟨w,t,s⟩ := h
  exact ⟨_,t.re,s.re⟩

theorem Represents.divide {q b : Q} {r t : ℝ} (hq : Represents q r) (hb : Represents b t)
    (ht : t ≠ 0) (hf : |quantize 64 (r/t)| < 2^64) :
    Represents (computeQ .divide q b) (quantize 64 (r/t)) := by
  obtain ⟨_,u,h⟩ := hq
  obtain ⟨_,v,j⟩ := hb
  exact ⟨_,u.over v,h.over j ht hf⟩

theorem size_word (hn : (p.n:ℝ) ≤ 32768) : Represents (Q.integer p.n) p.n := by
  have h : p.n ≤ 32768 := by exact_mod_cast hn
  have e : (p.n:ℤ).natAbs < FastWords.R :=
    lt_of_le_of_lt h (by decide : 32768 < FastWords.R)
  simpa only [Int.cast_natCast] using Represents.int e

theorem Represents.as_int {q : Q} {z : ℤ} (h : Represents q (decode 64 z)) :
    q.bad = false ∧ q.num = z :=
  ⟨h.real.1,FastWords.decode_inj h.real.2⟩

theorem divides {z : C} (o : OnlineDomain P I d) (x : Seeds P)
    (i : SpectralSampler.Row p) (k : Fin p.n)
    (h : Reads z (invPrefix I P x i k Finset.univ)) :
    let q := computeQ .divide z.re (Q.integer p.n)
    q.bad = false ∧ q.num = centers I P x (i,k) := by
  have pos : 0 < (p.n:ℝ) := by exact_mod_cast Nat.zero_lt_of_lt k.isLt
  apply Represents.as_int
  simp only [centers,o.bits]
  exact h.real.divide (size_word o.length_bound) pos.ne' (inv_center o x i k)

end Word

end
end AdvancedEncryption.ExpLUT.Practical.IR

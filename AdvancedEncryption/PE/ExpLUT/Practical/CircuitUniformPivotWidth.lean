import PE.ExpLUT.Practical.CircuitUniformSpectralBound

/-! A public compiler precision with a fully unconditional fallback and
a polynomial dependence on the matrix dimension if the number of
exceptions grows at most logarithmically. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Precision
open FixedPoint ExpLUTSaved.KeyNet
open ExpLUTSaved.Net ExpLUTSaved.RingNet ExpLUTSaved.EncNet
open SpectralSampler PreimageSampling FinitePE BlockSampler
open scoped ComplexConjugate
variable {n m k h b s : ℕ} {p : Params} {P : Profile p} {f : BlockSampler.Factors}

open Compact
theorem actual (v : FinitePE.Fits p) (L : Static P k) (e : Condition P h b)
    (T : Trap p) (j : Fin p.n) :
    peak (assembled P T j)+66 ≤ allowance p.mBar (matWidth p k) h b := by
  have w : TrapW p (∅ : Ctx Unit) (fun _ => T) := fun i l a => zc _
  obtain ⟨_,_,u⟩ := vector (sv _ sc) (x := fun _ : Unit => block ⟨0,T,0⟩ P j)
    (fun i => Calc.vec sc (fun a => blockNet L v w j i a))
  obtain ⟨_,_,a⟩ := vector (sv _ sc) (x := fun _ : Unit => assembled P T j)
    (fun i => Calc.vec sc (fun l => assembledNet L j u i l))
  exact growth a (by unfold matWidth; omega) (e T j)

def precision (p : Params) (k h b : ℕ) :=
  min (allowance p.mBar (matWidth p k) h b) (allowance p.mBar (matWidth p k) 0 p.mBar)

theorem room : k ≤ precision p k h b := by
  have a : k ≤ matWidth p k := by unfold matWidth; omega
  exact le_min ((a.trans (Nat.le_add_right _ 66)).trans allowance_le)
    ((a.trans (Nat.le_add_right _ 66)).trans allowance_le)

theorem limits (v : FinitePE.Fits p) (z : Initialized P f) (w : Roots P)
    (l : profileBits P ≤ k) (e : Condition P h b) :
    Limits P (precision p k h b) ∧ WideEnough p (precision p k h b) := by
  have a := l.trans (room (p := p) (h := h) (b := b))
  refine ⟨⟨staticEnough z w a,fun T j => ?_⟩,?_⟩
  · have q := staticEnough z w l
    exact (Nat.le_add_right _ 66).trans (le_min (actual v q e T j) (actual v q (unconditional P) T j))
  · intro i
    have t : gpvWidth p ≤ precision p k h b := (Nat.le_add_left _ _).trans a
    have u := Finset.sup_le_iff.mp t i (Finset.mem_univ _)
    exact ⟨Nat.size_le.mp (max_le_iff.mp u).1,Nat.size_le.mp (max_le_iff.mp u).2⟩

theorem fallback : precision p k 0 p.mBar = 2^p.mBar*(matWidth p k+66+p.mBar*2) := by
  rw [precision,min_self]; rfl

theorem stable : precision p k h 0 ≤ matWidth p k+66+p.mBar*(h+2) := by
  apply (min_le_left _ _).trans
  simp [allowance]

theorem polynomial {N K H B : ℕ → ℕ} {a c d e : ℕ}
    (x : PolyCost N a) (w : PolyCost K c) (y : PolyCost H d) (q : PolyCost (fun i => 2^B i) e) :
    PolyCost (fun i => allowance (N i) (K i) (H i) (B i)) (e+max c (a+d)) :=
  (q.mul ((w.add (PolyCost.const 66)).add (x.mul (y.add (PolyCost.const 2))))).weaken (by simp)

end Precision
end ExpLUTSaved.Uniform

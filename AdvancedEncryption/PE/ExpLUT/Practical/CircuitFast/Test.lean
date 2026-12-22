import PE.ExpLUT.Practical.CircuitFast.Schur

open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.KeyNet.Fast
open EncNet Net RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
open FinitePE PreimageSampling SpectralSampler FixedPoint
open scoped ComplexConjugate
noncomputable section
set_option maxHeartbeats 2100000
set_option maxRecDepth 6000
variable {d : ℕ}
namespace Guard
open Source Source.ExactCap
variable {p : Params}

/-- The guard uses the independent quantized root table and exact dot
products in ExactCap, including all frequencies and zero pivots. -/
theorem entryNet (h : FinitePE.Fits p) (R : Vector ExactCap.Word (2*p.n))
    (j : Fin p.n) (b : Fin p.tau) (a : Fin p.mBar) :
    PairNet (fun t => entries R (Source.centered (p:=p) t) j b a) := by
  simp only [entries,transform,convert_sum]
  apply PairNet.sum
  intro i
  have z := IntNet.coeff h a b i
  exact ⟨(RatNet.cast ((IntNet.const _).mul z)).div (RatNet.const _),
    (RatNet.cast ((IntNet.const _).mul z)).div (RatNet.const _)⟩

theorem frequencyNet {m n : ℕ} {U : Trap p → Rect m n} (s : ℚ)
    (u : ∀ i j, PairNet (fun t => U t i j)) : BitNet (fun t => frequency s (U t)) := by
  simp only [frequency,fetch_store]
  apply schurNet
  intro i j
  unfold ExactCap.difference
  apply PairNet.sub (PairNet.const _)
  apply PairNet.sum
  intro l
  exact (u i l).conj.mul (u j l)

theorem testNet (h : FinitePE.Fits p) (w : Pair) (s : ℚ) :
    BitNet (fun t => test w s (Source.centered (p:=p) t)) := by
  unfold test
  apply BitNet.all
  intro j
  exact frequencyNet s (entryNet h (words w p.n) j)

theorem calendarNet :
    BitNet (fun t : Trap calendar => calendarTest (Source.centered t)) :=
  testNet calendar_fits calendarW 21000

end Guard

end
end ExpLUTSaved.KeyNet.Fast

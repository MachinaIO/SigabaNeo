import PE.Impl.ExpLUT.Asymptotic.EncSymbolicDegree

namespace AdvancedEncryption.ExpLUT.Asymptotic.EncDegree
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Tape.Sym
open AdvancedEncryption.ExpLUT.Prog.EncTight

set_option maxRecDepth 200000
set_option maxHeartbeats 24000000

theorem row_sweep_degree : pDegree [6,2,1,2,0,3] (work mrowP σME) ≤ 12 := by decide +kernel
theorem row_clock {k} (u : Fin 66 → Fin k) (hu : Function.Injective u)
    {m : ℕ → ℕ} (hm : PolyCost m 6) (l : ℕ → Fin k → ℕ)
    (hi : ∀ n i, l n (u i) ≤ bnd (inputs (m n) n) σME i) (ht : ∀ n i, l n i ≤ m n) :
    PolyCost (fun n => (SigabaNeo.Tape.Prog.map u mrowP).timeBoundT (l n)) 18 :=
  phase_clock_degree cert_mrowE u hu (input_degrees hm) row_sweep_degree l hi ht

end AdvancedEncryption.ExpLUT.Asymptotic.EncDegree

import PE.Impl.ExpLUT.Asymptotic.EncTailBottom
import PE.Impl.ExpLUT.Asymptotic.EncTailAttributes
import PE.Impl.ExpLUT.Asymptotic.EncTailConstant
import PE.Impl.ExpLUT.Asymptotic.EncTailMessage
/-! Add the certified times of the four tail stages at the actual family dimensions. -/
namespace AdvancedEncryption.ExpLUT.Asymptotic.EncDegree
open SigabaNeo SigabaNeo.Tape.Prog SigabaNeo.Tape.Sym AdvancedEncryption.ExpLUT.Prog.EncTight

def tailStageTime (ρ : List ℕ) (p : SigabaNeo.Tape.Prog 104) :=
  (2*top ρ+3)*pEval ρ (work p σTE)

def tailTime (ρ : List ℕ) :=
  tailStageTime ρ cinbotP + ((2*top ρ+3)*pEval ρ attributeWork + (tailStageTime ρ c0P + tailStageTime ρ cmP))

theorem tail_layout (ρ : List ℕ) : TB tailP ρ σTE σTE (tailTime ρ) :=
  (block_layout tailBottom_layout ρ).seq ((attributes_layout ρ).seq
    ((block_layout tailConstant_layout ρ).seq (block_layout tailMessage_layout ρ)))

set_option maxHeartbeats 600000 in
attribute [local irreducible] PolyCost in
theorem tail_degree {m : ℕ → ℕ} (hm : PolyCost m 6) :
    PolyCost (fun n => tailTime (inputs (m n) n)) 18 := by
  have charge (p : Tape.Prog 104) (h : pDegree [6,2,1,2,0,3] (work p σTE) ≤ 12) :
      PolyCost (fun n => tailStageTime (inputs (m n) n) p) 18 :=
    (((PolyCost.const 2).mul hm).add (.const 3)).mul (((input_degrees hm).polyCost (work p σTE)).weaken h)
  exact (charge _ tailBottom_sweeps).add ((attributes_degree hm).add
    ((charge _ tailConstant_sweeps).add (charge _ tailMessage_sweeps)))

set_option maxHeartbeats 600000 in
attribute [local irreducible] PolyCost in
theorem tail_clock {k} (u : Fin 104 → Fin k) (hu : Function.Injective u)
    {m : ℕ → ℕ} (hm : PolyCost m 6) (l : ℕ → Fin k → ℕ)
    (hi : ∀ n i, l n (u i) ≤ bnd (inputs (m n) n) σTE i) (ht : ∀ n i, l n i ≤ m n) :
    PolyCost (fun n => (map u tailP).timeBoundT (l n)) 18 := by
  apply (tail_degree hm).mono
  exact fun n => (tail_layout _ k u hu (l n) (hi n) (ht n)).2.2

end AdvancedEncryption.ExpLUT.Asymptotic.EncDegree

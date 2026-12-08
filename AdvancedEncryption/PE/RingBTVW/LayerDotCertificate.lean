import PE.RingBTVW.LayerDecryptionCost
import SigabaNeoStd.Machines.Prog.WeightedPolynomial
import SigabaNeoStd.Lattices.ProgAlgo.SpecT

namespace AdvancedEncryption.RingBTVW.LayerProgram.FinalDotCost

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Prog SigabaNeo.Tape.Sym SpecT Family

/-- The templates bound the counters of the three dot products. Operand and scratch
words can fill the entire workspace. The fourth variable bounds all three inner dimensions. -/
def layout : Asg := (List.range 101).map fun i =>
  if i = 6 then pK else if i = 7 then pN else if i ∈ [8,29] then pNK
  else if i ∈ [14,15] then pC 1 else if i ∈ [13,16,17] then pn else pTop

private def analysis := absRun 8 ProgKeyR.decFP layout
private def sweeps := (analysis.map Prod.snd).getD []
private def output := (analysis.map Prod.fst).getD []

set_option maxRecDepth 200000
set_option maxHeartbeats 2400000

private theorem checked : analysis = some (output,sweeps) := by decide +kernel

private theorem sweep_degree : pDegree [17,4,2,0,6,0,0] sweeps ≤ 18 := by decide +kernel

/-- Clock on the physical tape bank, including the reads of other live words on each sweep. -/
theorem clock_upper {j : ℕ} (u : Fin 101 ↪ Fin j) (l : ℕ → Fin j → ℕ) (env : ℕ → List ℕ)
    (params : Degrees env [17,4,2,0,6,0,0]) (fits : ∀ n, l n ∘ u ≤ bnd (env n) layout)
    (live : ∀ n t, l n t ≤ top (env n)) :
    PolyCost (fun n => (map u ProgKeyR.decFP).timeBoundT (l n)) 35 := by
  have count := (params.polyCost sweeps).weaken sweep_degree
  have peak : PolyCost (fun n => top (env n)) 17 := params.head
  apply (((((PolyCost.const 2).mul peak).add (PolyCost.const 3))).mul count).mono
  intro n
  exact ((absRun_sound 8 ProgKeyR.decFP checked) (env n) j u u.injective (l n) (fits n) (live n)).2

end AdvancedEncryption.RingBTVW.LayerProgram.FinalDotCost

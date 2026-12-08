import PE.RingBTVW.Prog.KeyTightTry
import SigabaNeoStd.Machines.Prog.WeightedPolynomial

namespace AdvancedEncryption.RingBTVW.LayerProgram

open SigabaNeo SigabaNeo.Tape SigabaNeo.Tape.Sym AdvancedEncryption.RingBTVW.Prog

set_option maxRecDepth 120000 in
private theorem proposal_sweep_degree :
    pDegree [17,4,2,2,6,2,17,2,12] KeyV.wKR ≤ 19 := by decide +kernel

attribute [local irreducible] PolyCost
set_option maxRecDepth 10000
set_option maxHeartbeats 1200000

/-- Clock of the actual rejection proposal on stores satisfying its per-tape bounds.
The first and seventh entries bound the largest live word and the public key. -/
theorem proposal_clock_degree (env : ℕ → List ℕ) (lengths : ℕ → Fin 101 → ℕ)
    (params : Degrees env [17,4,2,2,6,2,17,2,12])
    (fits : ∀ n, Function.update (Function.update (lengths n) 3 (lengths n 25)) 41
      (lengths n 25) ≤ bnd (env n) KeyV.σKR)
    (live : ∀ n j, lengths n j ≤ top (env n)) :
    PolyCost (fun n => ProgKeyR.keyTryRCoinsP.timeBoundT (lengths n)) 36 := by
  have ht : PolyCost (fun n => top (env n)) 17 := params.head
  have hm : PolyCost (fun n => lengths n 25) 17 := ht.mono (fun n => live n 25)
  have hs := (params.polyCost KeyV.wKR).weaken proposal_sweep_degree
  have coins : PolyCost (fun n => coinT (top (env n)) (lengths n 25)) 34 := by
    unfold coinT
    exact ((PolyCost.const 2).mul (((PolyCost.const 2).mul (ht.add (PolyCost.const 1))).add
      (PolyCost.const 3))).add ((hm.mul (((PolyCost.const 8).mul ht).add
        (PolyCost.const 34))).add (PolyCost.const 2))
  have bound : PolyCost (fun n => coinT (top (env n)) (lengths n 25) +
      (2*top (env n)+3)*pEval (env n) KeyV.wKR) 36 := coins.add ((((PolyCost.const 2).mul ht).add (PolyCost.const 3)).mul hs)
  exact bound.mono fun n => (ph_keyTryR_v (env n) (lengths n) (fits n) (live n) _ le_rfl).1

end AdvancedEncryption.RingBTVW.LayerProgram

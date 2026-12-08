import PE.ExpLUT.Family.LayerReductionSetup
import PE.ExpLUT.Family.LayerKeyGen
import PE.ExpLUT.Prog.RedKeyU
import PE.ExpLUT.Prog.RedKeyX

set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace AdvancedEncryption.ExpLUT.LayerFamily.ReductionSetup

open SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.MVM PE.BranchingProgram AdvancedEncryption.ExpLUT.Prog
open Cslib.Probability Cslib.BitString

private abbrev dim (S t : ℕ) := dimensions (address S) (t+1)
attribute [local irreducible] dimensions simTrap simKey view2 helperMap keyPK boxBits acceptRadius progOf
set_option maxHeartbeats 2000000

/-- Exact response law for the simulated proposal at every positive layer count,
given a store containing the public evaluation and the simulated matrix rows. -/
theorem keyAttempt_law (S t : ℕ) (hS : 0 < S) (s : Raw (dim S t) (t+1))
    (i : CInst (dim S t)) (F : Growing.Program S (t+1)) :
    let d := dim S t
    let sec := toSecret S t s
    let x := fun j => (sec.attributeValue j).val
    let v := view2 (helperMap d) S sec.publicData x sec.programming sec.core sec.flood
    let f := GrowingBP.program hS F
    let rh := simKey (helperMap d) v.1 f v.2 x (progOf sec.programming)
    let X := simX (helperMap d) (h1Of v.1) (keyPK (helperMap d) v.1 f) rh
    let B := boxBits (address S) (t+1)
    let r := acceptRadius (address S) (t+1)
    ∀ states : (PIdxS d → Rg d) → St, (∀ p, SimTryReady v.1 f (fun q k => X q k) p (states p)) →
      (uniformList (nPI d*d.N*B)).map (fun cs =>
        (mpkEncAt d (t+1)).enc v.1 ++ exec d.N d.K (simTryKeyC d (t+1) (uC d) B r)
          (states (coinDec d B cs)) 19) = (rawSpec S t hS i).key s (predicateWord hS (t+1) F) := by
  classical
  intro d sec x v f rh X B r states ready
  have valid : ∃ G, predicateWord hS (t+1) G = predicateWord hS (t+1) F := ⟨F,rfl⟩
  have same := predicateWord_injective hS (t+1) valid.choose_spec
  obtain ⟨hBK,hr,hq,hcount⟩ := box_conditions (address S) (t+1)
  have hk : 2 ≤ d.K := d.hK
  have law := map_coins_exec_simTryKeyC hk (uOk_uC hk) B r (key_bounds _ _) hBK hr hq hcount
    v.1 f rh states ready
  have encodedLaw := congrArg (PMF.map (fun w => (mpkEncAt d (t+1)).enc v.1 ++ w)) law
  simp only [PMF.map_comp,Function.comp_def] at encodedLaw
  rw [encodedLaw]
  change _ = (if h : ∃ G, predicateWord hS (t+1) G = predicateWord hS (t+1) F then _ else _)
  rw [dite_eq_left valid,same]
  unfold redKeyLaw
  exact congrArg (fun kb : KeyBoxes d =>
    (keyLaw (S := setting d) kb.Big kb.Small kb.hBig gadDec (helperMap d) v.1 f
      (simTrap (helperMap d) v.1 f rh)).map (fun o =>
        (mpkEncAt d (t+1)).enc v.1 ++ (keyEnc d).enc (keyOfOutput o)))
    (keyBox_def (address S) (t+1)).symm

end AdvancedEncryption.ExpLUT.LayerFamily.ReductionSetup

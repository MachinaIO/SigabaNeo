import PE.ExpLUT.Practical.PackedEval.Output
import PE.ExpLUT.Practical.FiniteEvaluation

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}

/-- FinitePE.evalPublic runs Compact.mulPK and Compact.branch for each
date step. Compact.evalPK itself specializes to a different, one-step BP. -/
abbrev datePK (K : Pub) := evalPublic K date

theorem projected (K : Pub) (C : Cipher) :
    (evaluate K C date).1 = datePK K := projection K C date

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval

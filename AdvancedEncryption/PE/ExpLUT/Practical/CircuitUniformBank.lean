import PE.ExpLUT.Practical.CircuitUniformFactorNoise
/-! The table representation has exactly 70 rows of 64 bits, without
a validity requirement or a list of admissible assignments. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Variable
open ExpLUTSaved.CDT
open ExpLUTSaved.Uniform.KeyNet ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet
open ExpLUTSaved.Uniform.Moving
set_option maxHeartbeats 1500000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m k r u v : ℕ} {x : S → ℤ} {i o : S → ℕ}
  {F : S → BlockSampler.Factors}

open Param
def bankPins : Pins BlockSampler.Factors (70*64) := fun b t =>
  let (i,j) := (finProdFinEquiv (m := 70) (n := 64)).symm t
  (b i).val.testBit j.val

def readBank (w : ∀ i, Known G (fun t => bankPins (F t) i)) : Bank G F := by
  intro i j
  by_cases e : j < 64
  · simpa only [bankPins,Equiv.symm_apply_apply] using w (finProdFinEquiv (i,⟨j,e⟩))
  · have z (t : S) := Nat.testBit_eq_false_of_lt ((F t i).isLt.trans_le
      (Nat.pow_le_pow_right (by decide) (not_lt.mp e)))
    simp only [z]
    exact kc false

def loadedBank (m n : ℕ) : Bank (init m n bankPins) Prod.fst := readBank (pins bankPins)

def update (m n : ℕ) (b : BlockSampler.Factors) (k : Batch.Kernel) :=
  install m n (bits bankPins b) k

end ExpLUTSaved.Uniform.Variable

import PE.ExpLUT.RunBlockSteps

/-!
# The scalar schedule of a block product

All positions in the following schedule are coefficient indices within x1.
The two source rings are staged at 56N and 57N. The normalized answer is
at 52N. The coefficient at 60N provides a persistent zero.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim

variable {D : Dims}
def GridHas (p : Plan) (f : Mem D) (base : ℕ) (x : ℕ → Mem D) : Prop :=
  ∀ k < p.T, Has f (base + k * p.P) p.P (x k)

def Region {R : Type*} (f g : Vec R) (b n c m : ℕ) : Prop :=
  ∀ i, (i < b ∨ b+n ≤ i) → (i < c ∨ c+m ≤ i) → g i = f i

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks

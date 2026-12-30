import SigabaNeoStd.GPU.PTX.Launch
import SigabaNeoStd.GPU.PTX.Decoding

/-! The same six-parameter signature and launch checks for every nvcc entry. -/
open PtxSym
namespace SigabaNeo.Lattices.GPU
scoped macro "check_abi " program:ident kernel:ident : tactic =>
  `(tactic| (
    refine ⟨rfl, rfl, rfl, ⟨rfl, by decide⟩, by decide, ?_, by decide, by decide,
      by decide, by decide, by decide, by decide, by decide, by decide, by decide, by decide,
      by decide, by decide, rfl⟩
    intro v hv
    unfold $program $kernel at hv
    simp [abiV1Vars, abiV1Param] at hv
    rcases hv with h | h | h | h | h | h <;> subst v <;> rfl))

end SigabaNeo.Lattices.GPU

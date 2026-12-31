import SigabaNeoStd.Lattices.GPU.Trapdoor.Layout

/-!
# The sampler's on-demand tape requests

Under successful allocation and CUDA execution the callback supplies
independent uniform bytes. A rejection requests another proposal, a tie
uses no new bytes, and exhaustion returns failure. Only a successful
proposal requests the online tape. The law below keeps all failures.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Host

open Cslib Cslib.Probability Hardware SigabaNeo.Lattices.Trapdoor.MP12 Profile

noncomputable section

set_option synthInstance.maxSize 2048

variable {b w : ℕ} {a : Public w} {t : Secret w} (h : Generated b a t) (u : Target)

/-- A single callback for all white warps and the retained comparison coin. -/
def proposal :=
  (uniformCoinBytes (8*Layout.perturbWords b w)).map
    (Run.proposal h ∘ Layout.proposal b w ∘ Layout.words (Layout.perturbWords b w))

def finish : Option (Generated.Coordinates w) → PMF (Option (Generated.Coordinates w))
  | none => PMF.pure none
  | some p => (uniformCoinBytes (8*Layout.onlineWords b w)).map
      (Run.finish h u p ∘ Layout.online b w ∘ Layout.words (Layout.onlineWords b w))

/-- `Retry.first` continues only on `none`. A shortage is `some none`.
Each bind uses fresh coins. -/
def samplePre := ((Retry.first (proposal h) 128).map Option.join).bind (finish h u)

theorem proposal_eq : proposal h = proposalLaw h :=
  (Layout.bytes (Layout.proposal b w) (Run.proposal h)).trans (Run.proposal_law h)

theorem on_demand :
    samplePre h u = (uniformCoinBytes (8*Layout.sampleWords b w)).map (Layout.samplePre h u) := by
  rw [samplePre, proposal_eq, Layout.samplePre_distribution h u, ← Run.samplePre_law h u,
    ← PMF.uniformOfFintype_prod (Run.Offline b w) (Run.Online b w), PMF.map_bind]
  change (offline h).bind (finish h u) = _
  rw [← Run.perturb_law h, PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext v
  rw [PMF.map_comp]
  simp only [Function.comp_def, Run.samplePre]
  cases Run.perturb h v with
  | none => exact (PMF.map_const _ _).symm
  | some p => exact Layout.bytes (Layout.online b w) (Run.finish h u p)

end
end SigabaNeo.Lattices.GPU.Trapdoor.Host

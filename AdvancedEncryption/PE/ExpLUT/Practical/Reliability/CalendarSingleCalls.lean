import PE.ExpLUT.Practical.Reliability.CalendarSingleJobs

/-! Exact evaluation of each native uniform and Gaussian lane against the logical slot at its original index. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Bus.Scalar
open IntegerTable Call LoopSpec
set_option maxRecDepth 2600

variable {α β : Type} {r : ℕ} {p : Provider} {ids : Ids} {z : Buffers r}
  {s : Domain} {base jobs start active : ℕ}

theorem uniform_loop (hp : Realizes p ids z)
    (ha : (Region.unit base jobs).Fits (limit r s))
    (hc : 0 < active) (hs : start+active ≤ jobs)
    (i : Fin active) (next : ℕ → ℕ → ℕ)
    (f : UInt64 → Option α) (accept : α → Option β) :
    let a := ordinary s base 1 jobs
    let idx := start+i.val
    ∃ m, read p r ⟨s,ids s,a.area.first start active⟩ = .ok m ∧
      a.loop p ids r idx (readOne f accept) next 128 m i.val 0 =
        some (((List.range 128).findSome? fun t =>
          f (Uniform.atWord (Bus.stage z s) (base+idx*128) t)).bind accept) := by
  have hr : (ordinary s base 1 jobs).Fits r :=
    ordinary_fits ((Region.unit_fits _ _ _).mp ha) (by decide)
  have he := started hp hr hc hs i (uniform_job f accept) next
  rw [control_eq] at he
  obtain ⟨m,hm,hv⟩ := he
  refine ⟨m,hm,?_⟩
  rw [Batch.commit_eq] at hv
  exact hv.trans (congrArg some (congrArg (fun a => Option.bind a accept)
    (Batch.uniform _)))

theorem gaussian_loop (hp : Realizes p ids z)
    (ha : (Region.triple base jobs).Fits (limit r s))
    (hc : 0 < active) (hs : start+active ≤ jobs)
    (i : Fin active) (next : ℕ → ℕ → ℕ)
    (A : Parameters) (hA : Lookup.Sized A) (hf : A.factors = factors)
    (accept : ℤ → Option β) :
    let a := ordinary s base 3 jobs
    let idx := start+i.val
    ∃ m, read p r ⟨s,ids s,a.area.first start active⟩ = .ok m ∧
      a.loop p ids r idx (readGaussian A accept) next 128 m i.val 0 =
        some ((Lookup.read A (Bus.stage z s) (base+idx*384) 128).bind accept) := by
  have hr : (ordinary s base 3 jobs).Fits r :=
    ordinary_fits ((Region.triple_fits _ _ _).mp ha) (by decide)
  have he := started hp hr hc hs i (gaussian_job A hA hf accept) next
  rw [control_eq] at he
  obtain ⟨m,hm,hv⟩ := he
  refine ⟨m,hm,?_⟩
  rw [Batch.commit_eq,Batch.scalar_at _ _ _ (show 0+128*(ordinary s base 3 jobs).candidates=128 from rfl)] at hv
  simp only [Batch.seek,Nat.zero_add] at hv
  exact hv

#print axioms uniform_loop
#print axioms gaussian_loop
end Bus.Scalar

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

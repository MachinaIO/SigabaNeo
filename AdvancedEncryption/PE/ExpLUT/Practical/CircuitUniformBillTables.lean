import PE.ExpLUT.Practical.CircuitUniformBillDegree

/-! The public parameter entry point. The generator is a closed
Machine-valued definition. Neither a PT witness nor a gate list is
among its arguments. The changing control is fully charged. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000

namespace Tables
open Batch Turing.MultiTapeTM
open ExpLUTSaved.Uniform.KeyNet (InputData Matches)
open BlockSampler SpectralSampler PreimageSampling FinitePE
open RationalTape (Job)
open RationalTape.Auto (Driver)
variable {p : Params} {P : Profile p} {d t : ℕ}
  (h : Fits p) (z : Initialized P factors) (a : Matches (profileData p d) P)

def engine (t : ℕ) (s : Schedule) (j : StageId) : Machine :=
  Wiring.build h (ready z a) (span s) t (s.query j)

def registers (s : Schedule) (j : StageId) : List Bool :=
  Wiring.pins (request z a (admits s)) (s.query j)

theorem register_result (ht : 0 < t) (s : Schedule) (j : StageId) :
    Result (fun _ => engine h z a t s j) (registers z a s j) (code h z a t s j)
      (select (protocol h z ht s) j) := by
  have e := Wiring.exact h (ready z a) (job z a ht s j) (sized z a ht s j)
  rw [job,destination] at e
  exact e

theorem register_stage (s : Schedule) (j : StageId) :
    Result (fun _ => engine h z a p.tMax s j) (registers z a s j)
      (code h z a p.tMax s j) (select (wanted h z s) j) := by
  have e := register_result h z a h.alg.2.2.2.2.2.2.2.1 s j
  rwa [protocol_eq] at e

theorem classical_stage (j : StageId) :
    Result (fun _ => engine h z a p.tMax classical j) (registers z a classical j)
      (code h z a p.tMax classical j)
      (select (FinitePE.core h P factors (generated P factors z)) j) := by
  have r := register_stage h z a classical j
  have k : (fun i : Fin 70 => (Vector.ofFn factors)[i]) = factors := by
    funext i
    exact Vector.getElem_ofFn i.isLt
  have e : wanted h z classical = FinitePE.core h P factors (generated P factors z) := by
    unfold classical
    rw [wanted,k]
  rwa [e] at r

local notation "cn" => PolyCost.const
variable {p' : ℕ → Params} {P' : ∀ i, Profile (p' i)} {d' t' : ℕ → ℕ}
  (H : ∀ i, Fits (p' i)) (Z : ∀ i, Initialized (P' i) factors)
  (A : ∀ i, Matches (profileData (p' i) (d' i)) (P' i))
  (T : ∀ i, 0 < t' i) {s : ℕ → Schedule} (J : ℕ → StageId) {g : ℕ}

open RationalTape.Auto (input_size field_size width_size scale_size)
theorem register_family (b : RawGrowth p' d' t' s g) :
    let M := fun i => engine (H i) (Z i) (A i) (t' i) (s i) (J i)
    let X := fun i => registers (Z i) (A i) (s i) (J i)
    let B := fun i => code (H i) (Z i) (A i) (t' i) (s i) (J i)
    PolyCost (fun i => (X i).length) g ∧
    Virtual.Charges M (15*g) 1 ∧ Assembler.Budget B (14*g) ∧
    ∀ i, Result (fun _ => M i) (X i) (B i) (select (protocol (H i) (Z i) (T i) (s i)) (J i)) := by
  let Y := fun i => job (Z i) (A i) (T i) (s i) (J i)
  let W := fun i => ready (Z i) (A i)
  have q := Portable.Size.bounded H
    (fun p _ => Job.ratioBits ((p.betaG+1 : ℚ)*trapdoorStdDev))
  have l := input_size H (X := Y) (d := g)
    ⟨b.trap,b.err,b.sigma,(cn (24*2^48).size).weaken (Nat.zero_le _),
      b.roots,b.layers,b.rawBits,b.step,b.cutoff,b.count,q.weaken (Nat.zero_le _),
      (cn (Job.ratioBits trapdoorStdDev)).weaken (Nat.zero_le _)⟩
  have u : ∀ i, RationalTape.Auto.Sized (Y i) := fun i => sized _ _ _ _ _
  have v := Wiring.sheet H W (fun i => (Y i).d) (fun i => Depth.resize (H i) (T i))
    (Q := fun i => (Y i).query) (g := g)
    ⟨field_size u l,width_size H u l,scale_size b.trap,scale_size b.err,b.layers,b.count⟩
  have e : (fun i => code (H i) (Z i) (A i) (t' i) (s i) (J i)) =
      (fun i => Calibrated.generate (H i) (W i) (span (s i))
        (Calibrated.input (t' i) (Y i).d (Y i).query)) :=
    funext fun i => Wiring.output_eq (H i) (W i) (Y i) (u i)
  refine ⟨v.1,v.2.1,?_,fun i => register_result _ _ _ (T i) (s i) (J i)⟩
  rw [e]
  exact v.2.2.1

end Tables
end ExpLUTSaved.Uniform

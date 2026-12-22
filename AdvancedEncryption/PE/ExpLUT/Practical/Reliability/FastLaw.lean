import PE.ExpLUT.Practical.Reliability.FastKey
import PE.ExpLUT.Practical.Reliability.KeyLaws

/-! The adaptive key law for radix-two centers, including independent row retries and aborts. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

open SpectralSampler Correctness AnchorTail


namespace RadixTwo
open ColumnRetry (region accepted)
open Extension (slots badColumn inflate)
open FastTransform (rawColumn)

variable (d : ℕ) (P : Profile p) (D : Tables p) (r : ℕ)
  (F : FinitePE.BP p) (K : PK p) (T : Trap p) (H : Fits p)

def sampler : Sampler p := fun I => (rawColumn d I P D).law

theorem read_law (I : Input p) :
    (fair (r*columnBits p)).map (read d P D r I) =
      accepted (sampler d P D I) r := by
  let f := fun x : BitString (columnBits p) =>
    ColumnRetry.check ((rawColumn d I P D).read (List.ofFn x))
  change (BitString.uniformList _).map (Extension.layer f r ∘ BitString.ofList (r*columnBits p)) = _
  rw [← PMF.map_comp,BitString.uniformList_ofList,Extension.block_law.2.1,accepted,
    sampler,FiniteSampler.Draw.law,raw_size]
  rw [BitString.uniformList,PMF.map_comp,PMF.map_comp]
  rfl

variable [NeZero p.q]

theorem rows_law (v : Key p) :
    (rows d P D r F K T v).law =
      independent fun i => accepted (sampler d P D (target K T F v i)) r := by
  rw [rows,FiniteSampler.Draw.law_rows]
  exact congrArg independent (funext fun i => read_law d P D r _)

theorem collect_law (v : Fin (slots p) → ZMod p.q) :
    (fair (region p r)).map (collect d P D r F K T v) =
      (independent fun i => accepted (sampler d P D (target K T F (inflate p v) i)) r).map
        (fun x => x.bind (checkedKey (inflate p v))) := by
  have sz : (rows d P D r F K T (inflate p v)).size = region p r := by
    change Fintype.card (Fin p.W) * _ = p.W * (r * columnBits p)
    rw [Fintype.card_fin]
  rw [← rows_law,FiniteSampler.Draw.law,sz,PMF.map_comp]
  rfl

/-- This is the joint law for all targets, including their dependence
on the same sampled extension. Failure is a separate output atom. -/
theorem exact_law (a : Extension.Profile) (extra : ℕ) :
    rawLaw (body d P D r H a extra) F K T =
      keyWith (extLaw p a extra) (retryRows (sampler d P D) r) F K T := by
  change Extension.stage a (Extension.encode p) (slots p) (region p r) extra
    (collect d P D r F K T) = _
  rw [indexed_stage,keyWith,extLaw,proceed,proceed,PMF.bind_map]
  apply congrArg (PMF.bind _)
  funext u
  cases u with
  | none => rfl
  | some u => exact collect_law d P D r F K T u

include H in
theorem collect_abort (v : Fin (slots p) → ZMod p.q)
    (hv : ∀ i, (v i).valMinAbs.natAbs ≤ p.keyCutoff) :
    ((fair (region p r)).map (collect d P D r F K T v)) none =
    (PMF.pi fun i => accepted (sampler d P D (target K T F (inflate p v) i)) r).toOuterMeasure
        {x | ∃ t, x t ∈ badColumn p} := by
  rw [collect_law,independent,PMF.map_comp,← PMF.toOuterMeasure_apply_singleton,
    PMF.toOuterMeasure_map_apply]
  apply congrArg (PMF.toOuterMeasure _)
  exact Set.ext fun x => Extension.checked_failure H.alg (inflate p v)
    (Extension.inflate_bounded v hv) x

#print axioms read_law
#print axioms exact_law
#print axioms collect_abort

end RadixTwo
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

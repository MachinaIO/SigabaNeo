import PE.ExpLUT.Practical.Reliability.KeyComparison

/-! Identification of all three finite tapes with the shared-extension conditional row laws. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

open Correctness SpectralSampler

variable {α β : Type} [Fintype α]

/-- Expose the independent residual tape without conditioning the
extension on successful sampling. -/
theorem indexed_stage (a : Extension.Profile) (tag : ℤ → α) (n g extra : ℕ)
    (post : (Fin n → α) → List Bool → Option β) :
    Extension.stage a tag n g extra post =
      proceed (Extension.extension a tag n (extra+1)) (fun u => (fair g).map (post u)) := by
  let f := fun t : Option (Fin n → α) × List Bool => t.1.bind (post · t.2)
  change PMF.map (f ∘ Extension.indexed a tag n g extra) _ = _
  rw [← PMF.map_comp,Extension.indexed_law.2.1,Extension.separate,PMF.map_bind,proceed]
  apply congrArg (PMF.bind _)
  funext u
  cases u with
  | none =>
    rw [PMF.map_comp]
    exact PMF.map_const _ _
  | some x => rw [PMF.map_comp]; rfl

variable (H : Fits p) (P : Profile p) (D : Tables p) (F : FinitePE.BP p)
  (K : PK p) (T : Trap p) [NeZero p.q]

def rawLaw (body : KeyBody p factors) : KeyLaw p :=
  fun F K T => (fair body.bits).map (body.run F K T)

theorem concrete_eq :
    concrete P D = (fun I => output I P D) :=
  funext fun I => FiniteSampler.column_law I P D

theorem original_exact :
    rawLaw (original H P factors D) F K T =
      keyWith (extensionDraw p factors).law (concrete P D) F K T := by
  rw [concrete_eq]
  exact keyGen_law H P factors D F K T

theorem indexed_exact (a : Extension.Profile) (extra : ℕ) :
    rawLaw (indexed H P D a extra) F K T =
      keyWith (extLaw p a extra) (concrete P D) F K T := by
  change Extension.stage a (Extension.encode p) (Extension.slots p) (Extension.gap p) extra
    (Extension.finish H P D F K T) = _
  rw [indexed_stage, keyWith, extLaw, proceed, proceed, PMF.bind_map, concrete_eq]
  apply congrArg (PMF.bind _)
  funext u
  cases u with
  | none => rfl
  | some u =>
    let v := Extension.inflate p u
    have size : (anchors H P D K T F v).size = Extension.gap p := by
      change Fintype.card (Fin p.W) * columnBits p = p.W * columnBits p
      rw [Fintype.card_fin]
    have h := anchors_law H P D K T F v
    rw [FiniteSampler.Draw.law,size] at h
    exact (PMF.map_comp _ _ _).symm.trans
      (congrArg (PMF.map (fun x => x.bind (checkedKey v))) h)

theorem retried_exact (a : Extension.Profile) (r : ℕ) :
    rawLaw (retried H P D a r) F K T =
      keyWith (extLaw p a 4) (retryRows (concrete P D) r) F K T := by
  change Extension.stage a (Extension.encode p) (Extension.slots p) (ColumnRetry.region p r) 4
    (ColumnRetry.finish H P D r F K T) = _
  rw [indexed_stage, keyWith, extLaw, proceed, proceed, PMF.bind_map, concrete_eq]
  apply congrArg (PMF.bind _)
  funext u
  cases u with
  | none => rfl
  | some u =>
    let v := Extension.inflate p u
    have size : (ColumnRetry.rows H P D r F K T v).size = ColumnRetry.region p r := by
      change Fintype.card (Fin p.W) * _ = p.W * (r * columnBits p)
      rw [Fintype.card_fin]
    have h := ColumnRetry.rows_law H P D r F K T v
    rw [FiniteSampler.Draw.law,size] at h
    exact (PMF.map_comp _ _ _).symm.trans
      (congrArg (PMF.map (fun x => x.bind (checkedKey v))) h)

#print axioms original_exact
#print axioms indexed_exact
#print axioms retried_exact
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

import PE.ExpLUT.Practical.IR.Arithmetic

/-! Fixed slots for white noise, rounding, and the adaptive gadget event loop. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Sampler
open ExpLUTIR.Micro

open FiniteSampler SpectralSampler

/-- GPV visits limb, place and coefficient in order. The center is
recomputed from the already written cells at every visit. -/
def events (D : Tables p) (v : R p) :
    List (GPV.Event p) → Draws p → List Bool → Option (Draws p)
  | [], d, _ => some d
  | e :: es, d, w =>
    (FiniteSampler.sample (D.gadget v e d) (w.take FiniteSampler.width)).bind fun z =>
      events D v es (GPV.write e d z) (w.drop FiniteSampler.width)

theorem events_exact (D : Tables p) (v : R p) (es : List (GPV.Event p))
    (d : Draws p) (w : List Bool) :
    events D v es d w = (steps D v es d).read w := by
  induction es generalizing d w with
  | nil => rfl
  | cons e es ih =>
    rw [events, steps]
    simp only [ih]
    rfl

def seeds (P : Profile p) (D : Tables p) : Draw (Option (Seeds P)) :=
  Draw.rows (finCongr (Fintype.card_fin (p.mB * p.n)).symm) FiniteSampler.width
    fun _ : Fin (p.mB * p.n) =>
      Option.map (Int.cast (R := ZMod (2 * P.seedCut + 1))) ∘ FiniteSampler.sample D.seed

def budget (P : Profile p) (D : Tables p) :=
  (seeds P D).size + Fintype.card (Coordinate p) * FiniteSampler.width

def rounding (D : Tables p) (x : Coordinate p → ℤ) : Draw (Option (Column p)) :=
  (Draw.rows (coordinateOrder p) FiniteSampler.width fun i : Coordinate p =>
    Option.map (Int.cast (R := ZMod p.q)) ∘ FiniteSampler.sample (D.rounding (x i))).map
    (Option.map pack)

def produce (P : Profile p) (D : Tables p) (I : Input p)
    (f : Seeds P → Coordinate p → ℤ) (w : List Bool) : Option (Column p) :=
  let u := w.take (budget P D)
  ((seeds P D).read (u.take (seeds P D).size)).bind fun z =>
    ((rounding D (f z)).read (u.drop (seeds P D).size)).bind fun y =>
      let v := syndrome I y
      (events D v (GPV.schedule p) ⟨0,0⟩ (w.drop (budget P D))).map fun d =>
        y + stack I.T (finish P.ok v d)

theorem direct_produce (P : Profile p) (D : Tables p) (I : Input p) (w : List Bool) :
    produce P D I (centers I P) w = (FiniteSampler.column I P D).read w := by
  simp only [produce,events_exact]
  rw [← Option.bind_assoc]
  rfl

theorem fast_produce (P : Profile p) (D : Tables p) (I : Input p) (d : ℕ) (w : List Bool) :
    produce P D I (FastTransform.rawCenters d I P) w =
      (FastTransform.rawColumn d I P D).read w := by
  simp only [produce,events_exact]
  rw [← Option.bind_assoc]
  rfl
end Sampler

end
end AdvancedEncryption.ExpLUT.Practical.IR

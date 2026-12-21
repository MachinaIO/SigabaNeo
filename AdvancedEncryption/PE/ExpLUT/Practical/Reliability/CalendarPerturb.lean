import PE.ExpLUT.Practical.Reliability.CalendarGPV
import PE.ExpLUT.Practical.FastWordChecks

/-! White words, flat fixed-point centers and rounding taps for one complete calendar perturbation. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Job
set_option maxRecDepth 2000
open SpectralSampler FastTransform FastWords

section
variable (P : Profile p) (hi : Initialized P factors)
    (I : Input p) (d : ℕ)

def seedDraw := FiniteSampler.Draw.rows (finCongr (Fintype.card_fin (p.mB*p.n)).symm)
    db fun _ : Fin (p.mB*p.n) => Option.map (Int.cast (R := ZMod (2*P.seedCut+1))) ∘
      FiniteSampler.sample (generated P factors hi).seed

def roundDraw (x : Seeds P) :=
  FiniteSampler.Draw.rows (FiniteSampler.coordinateOrder p) db fun i : Coordinate p =>
    Option.map (Int.cast (R := ZMod p.q)) ∘
      FiniteSampler.sample ((generated P factors hi).rounding (rawCenters d I P x i))

def seeds (l : List Packet) (j : ℕ) : Option (Seeds P) :=
  gather fun i : Fin (p.mB*p.n) =>
    (Lookup.read (seedParams factors) l (j+i.val*384) 128).map Int.cast

def rounding (l : List Packet) (j : ℕ) (x : Seeds P) :=
  gather fun i : Coordinate p =>
    let z := rawCenters d I P x i
    (Lookup.read (roundParams P factors z)
      l (j+(FiniteSampler.coordinateOrder p i).val*384) 128).map (Int.cast (R := ZMod p.q))

theorem seeds_eq (l : List Packet) (j : ℕ) (h : j+p.mB*p.n*384 ≤ l.length) :
    seeds P l j = (seedDraw P hi).read (Window.bits l j (p.mB*p.n)) := by
  have h' := Window.rows (α := ZMod (2*P.seedCut+1)) (fun _ : Fin (p.mB*p.n) => seedParams factors)
    (fun _ => hi.seed) (fun _ => Shape.white) (finCongr (Fintype.card_fin (p.mB*p.n)).symm)
    Int.cast l j (by rwa [Fintype.card_fin])
  exact h'.trans (congrArg (fun n => (seedDraw P hi).read (Window.bits l j n))
    (Fintype.card_fin (p.mB*p.n)))

theorem rounding_eq (l : List Packet) (j : ℕ) (h : j+p.mB*p.n*384 ≤ l.length)
    (x : Seeds P) (hr : ∀ i, Lookup.Sized (roundParams P factors (rawCenters d I P x i))) :
    rounding P I d l j x = (roundDraw P hi I d x).read (Window.bits l j (p.mB*p.n)) := by
  have hc : Fintype.card (Coordinate p) = p.mB*p.n := by
    simp only [Coordinate,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Params.mB]
  have h' := Window.rows (α := ZMod p.q) (fun i => roundParams P factors (rawCenters d I P x i))
    (fun _ => hi.rounding _) hr (FiniteSampler.coordinateOrder p) Int.cast l j (by rwa [hc])
  exact h'.trans (congrArg (fun n => (roundDraw P hi I d x).read (Window.bits l j n)) hc)

theorem size_perturb :
    (FiniteSampler.perturb (generated P factors hi) (rawScheme d I P)).size =
      (p.mB*p.n+p.mB*p.n)*db := by
  change Fintype.card (Fin (p.mB*p.n))*db + Fintype.card (Coordinate p)*db = _
  simp only [Coordinate,Fintype.card_prod,Fintype.card_sum,Fintype.card_fin,Params.mB,Nat.add_mul]

theorem read_perturb (l : List Packet) (j : ℕ) (h : j+(p.mB*p.n+p.mB*p.n)*384 ≤ l.length)
    (hr : ∀ x i, Lookup.Sized (roundParams P factors (rawCenters d I P x i))) :
    ((seeds P l j).bind fun x =>
      (rounding P I d l (j+p.mB*p.n*384) x).map PreimageSampling.pack) =
      (FiniteSampler.perturb (generated P factors hi) (rawScheme d I P)).read
        (Window.bits l j (p.mB*p.n+p.mB*p.n)) := by
  rw [Nat.add_mul,← Nat.add_assoc] at h
  have hs := (Nat.le_add_right _ _).trans h
  rw [seeds_eq P hi l j hs]
  change _ = ((seedDraw P hi).read ((Window.bits l j (p.mB*p.n+p.mB*p.n)).take
    (Fintype.card (Fin (p.mB*p.n))*db))).bind (fun x => ((roundDraw P hi I d x).read
    ((Window.bits l j (p.mB*p.n+p.mB*p.n)).drop (Fintype.card (Fin (p.mB*p.n))*db))).map
    PreimageSampling.pack)
  rw [Fintype.card_fin,Window.take,Window.drop]
  exact congrArg (Option.bind _) (funext fun x => congrArg (Option.map PreimageSampling.pack)
    (rounding_eq P hi I d l _ h x (hr x)))

end

local instance : NeZero calendar.q := ⟨calendar_fits.hq.ne'⟩

abbrev seedCount := calendar.mB*calendar.n
abbrev firstPart := seedCount+seedCount

def flatRounding (l : List Packet) (j : ℕ) (I : Input calendar) (x : Seeds calendarProfile) :=
  gather fun i : Coordinate calendar =>
    let z := flatCenters 14 calendarBytes I calendarProfile x i
    (Lookup.read (roundParams calendarProfile factors z)
      l (j+(FiniteSampler.coordinateOrder calendar i).val*384) 128).map (Int.cast (R := ZMod calendar.q))

def perturb (l : List Packet) (j : ℕ) (I : Input calendar) : Option (Column calendar) :=
  (seeds calendarProfile l j).bind fun x =>
    (flatRounding l (j+seedCount*384) I x).map PreimageSampling.pack

theorem perturb_eq (l : List Packet) (j : ℕ) (h : j+firstPart*384 ≤ l.length)
    (I : Input calendar) (ha : Source.Admitted calendarProfile I.T 21000) :
    perturb l j I =
      (FiniteSampler.perturb tabs (rawScheme 14 I calendarProfile)).read (Window.bits l j firstPart) := by
  simp only [perturb,flatRounding,calendar_centers I ha]
  exact read_perturb calendarProfile calendarInitialized I 14 l j h (Shape.calendar_rounding I ha)

#print axioms read_perturb
#print axioms perturb_eq
end Job

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

import PE.ExpLUT.Practical.Reliability.CalendarPhaseSteps

/-! Recover every online output bit via the packed phase accumulator, inverse NTT and centered CRT readback. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Block
open PackedRing
set_option maxRecDepth 3600

abbrev Acc (n : ℕ) := Fin n → Memory
variable (K : PK calendar) {n : ℕ} (qs : Fin n → Query) (v : Key calendar) (a : Disk)

def initialBatch : Acc n := fun j => beginPhase K (qs j)
def anchorStep (s : Acc n) (i : Wave) : Acc n := fun j => phaseAnchor K (qs j) a (s j) i
def helperBatch (r : Rank) (s : Acc n) (i : Wave) : Acc n :=
  fun j => phaseHelper K (qs j) v r (s j) i
def allHelpers (s : Acc n) (r : Rank) : Acc n :=
  (List.finRange 256).foldl (helperBatch K qs v r) s
def dcStep (s : Acc n) (i : Wave) : Acc n := fun j => phaseDC K (qs j) v (s j) i

/-- All ciphertexts draw on the same key rows and the same extension handle. -/
def phases : Acc n :=
  let z := (List.finRange 256).foldl (anchorStep K qs a) (initialBatch K qs)
  let h := (List.finRange 45).foldl (allHelpers K qs v) z
  let d := (List.finRange 256).foldl (dcStep K qs v) h
  let out := evaluated K qs
  fun j => phaseLast v out j (d j)

theorem phases_eq (hv : restricted v) (ha : Stored a) (j : Fin n) :
    One (phases K qs v a j) (phaseValue K (qs j) v a) := by
  let P := fun (s : Acc n) x => One (s j) x
  have hi : P (initialBatch K qs) ((ct K (qs j)).2.1 - K.2.1 1) := begin_eq K (qs j)
  have za := debit P (anchorStep K qs a) (termA K (qs j) a)
    (fun _ _ h i => phaseAnchor_eq K (qs j) a ha h i) hi
  have zh := debit P (allHelpers K qs v) (fun r => ∑ i, termH K (qs j) v r i)
    (fun _ _ h r => debit P (helperBatch K qs v r) (termH K (qs j) v r)
      (fun _ _ g i => phaseHelper_eq K (qs j) v hv r g i) h) za
  have zd := debit P (dcStep K qs v) (termD K (qs j) v)
    (fun _ _ h i => phaseDC_eq K (qs j) v hv h i) zh
  exact phaseLast_eq K v qs j hv zd

def bits : Fin n → Bool := fun j => testBit (phases K qs v a j)

theorem bits_eq (hv : restricted v) (ha : Stored a) (j : Fin n) :
    bits K qs v a j = decrypt calendar_fits K date (expand v a) (ct K (qs j)) := by
  have h := phases_eq K qs v a hv ha j
  rw [phase_value] at h
  exact read_bit h

def replayBits (r : ℕ) (l : List Packet) (disk : Disk) :=
  (sample r l).map fun x => bits K qs (vector x) disk

theorem read_disk (r : ℕ) (l : List Packet) (T : Trap calendar)
    (hi : issue r l K T = some a) :
    replayBits K qs r l a = (materialize r l a).map
      (fun k j => decrypt calendar_fits K date k (ct K (qs j))) := by
  obtain ⟨x,hx,hk⟩ := issued_coins r l K T hi
  rw [replayBits,hk,hx,Option.map_some,Option.map_some]
  exact congrArg some (funext (bits_eq K qs (vector x) a
    (bounded_vector hx) (stored_range r l K T hi)))

#print axioms phases_eq
#print axioms bits_eq
#print axioms read_disk
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

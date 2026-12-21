import PE.ExpLUT.Practical.Reliability.CalendarRight

/-! The wide primary-tower embedding on packed words, including preservation of the auxiliary towers. -/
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
set_option maxRecDepth 3100

variable (a : Left calendar) (T : Trap calendar) (j : Fin calendar.mB) (u : Big calendar)

/-- Projection consumes coefficient words before either forward transform.
Only primary towers are updated. -/
def projectedSingle :=
  twoPass false false (projectTile none 1 (raw true (fun _ : Fin 1 => u)))

theorem projectedSingle_eq : Spec (projectedSingle u) (down calendar u) :=
  (raw_eq true (fun _ : Fin 1 => u) 0).downBatch.launch

def corrected : Buffer :=
  adjustQ (PackedRing.read true (single true u) 0)
    (PackedRing.sub (source a T j) (PackedRing.read false (projectedSingle u) 0))

def embedded := download true (store true (fun _ => corrected a T j u))

theorem embedded_eq {w : List Bool} (hm : master factors w = some T) :
    embedded a T j u = fun i =>
      u i + (calendar.p : ZMod calendar.Q) * ((desired a T j i - down calendar u i).val : ℕ) := by
  have h := setup_embed ((source_eq a T hm j).sub (projectedSingle_eq u)) (single_eq true u)
  exact download_eq (p := 0) (Spectrum.store (x := fun _ => corrected a T j u) h)

/-- The second half of a wide polynomial is not written by the
embedding kernel. Its input is carried through unchanged. -/
theorem untouched (t i : ℕ) (ht : 15 ≤ t) (hw : t < 30) (hi : i < N) :
    store true (fun _ => corrected a T j u) (PackedRing.offset true 0 t i) =
      single true u (PackedRing.offset true 0 t i) := by
  have h : t < width true := hw
  have hq : tower true t ∉ calendar.qPrimes := by
    intro mem
    have e := (index_tower h).2
    change (calendar.qPrimes ++ calendar.pPrimes).idxOf (tower true t) = t at e
    rw [List.idxOf_append_of_mem mem] at e
    have hh := List.idxOf_lt_length_iff.mpr mem
    rw [e] at hh
    exact (not_lt_of_ge ht) hh
  rw [store_at _ 0 h hi,corrected,adjustQ,ite_eq_right hq,read_at _ _ _ h]

#print axioms embedded_eq
#print axioms untouched
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

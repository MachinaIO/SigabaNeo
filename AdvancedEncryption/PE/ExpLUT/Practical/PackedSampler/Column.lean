import PE.ExpLUT.Practical.PackedSampler.Transfer

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

open FiniteSampler
/-- Transform selected row l with every other lane and all unused memory
left arbitrary. A lane has the row-major order used by perturb. -/
def withLane (x : RowC) (l : ℕ) (z : Noise) : RowC := fun addr =>
  if addr/(W*N)=l then whiteBuffer (fun _ => z) addr else x addr

theorem inserted (x : RowC) (l : ℕ) (z : Noise) :
    Holds (withLane x l z) l (whiteRows z) := by
  intro r j
  rw [withLane,ite_eq_left (cell_address (Nat.lt_succ_self l) (row_lt r) j.isLt).2.1]
  exact white_at (fun _ => z) l r j

def packedScheme (ms : Master) (rp : ℕ) (a : Active) (c l : ℕ) (x : RowC)
    (I : Input calendar) : Scheme calendar :=
  { rawScheme 14 I calendarProfile with transform := fun z => readCenter ms rp a c (withLane x l z) l }

variable {ms : Master} {a : Active}

theorem scheme_eq (h : MasterOf ms I) (hl : l<c) (ha : a l=true) (rp : ℕ) (x : RowC) :
    packedScheme ms rp a c l x I = flatScheme 14 calendarBytes I calendarProfile := by
  have he : (fun z => readCenter ms rp a c (withLane x l z) l) =
      flatCenters 14 calendarBytes I calendarProfile := by
    funext z u
    erw [readCenter,index_eq u.1 u.2,← Nat.add_assoc,← atCell,
      output_eq (resident:=rp) h (inserted x l z) hl ha u.1 u.2];rfl
  exact congrArg (fun f : Noise → Coordinate calendar → ℤ =>
    ({ rawScheme 14 I calendarProfile with transform := f } : Scheme calendar)) he

def packedColumn (ms : Master) (rp : ℕ) (a : Active) (c l : ℕ) (x : RowC)
    (I : Input calendar) (D : Tables calendar) : Draw (Option (Column calendar)) :=
  (perturb D (packedScheme ms rp a c l x I)).attempt
    (FiniteSampler.width * (GPV.schedule calendar).length) fun y =>
      let v := syndrome I y
      ((steps D v (GPV.schedule calendar) ⟨0,0⟩).map
        (Option.map fun z => y + stack I.T (PreimageSampling.finish calendarProfile.ok v z))).read

theorem column_eq (h : MasterOf ms I) (hl : l<c) (ha : a l=true) (rp : ℕ) (x : RowC)
    (D : Tables calendar) :
    packedColumn ms rp a c l x I D = flatColumn 14 calendarBytes I calendarProfile D := by
  rw [packedColumn,scheme_eq h hl ha];rfl

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler

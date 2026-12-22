import PE.ExpLUT.Practical.Reliability.CalendarFixturePublication

/-! Generate the white input and the per-lane mask from the test kernel, including exhausted seed draws. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
set_option autoImplicit false
namespace Fixture
open Bus Bus.Scalar PackedSampler FastWords FastTransform SpectralSampler
set_option maxRecDepth 3200

variable (r : ℕ) (ids : Ids) (j : Device.Starts)

def tapeK := Bus.stage (service r ids).view .key

def white (lane i : ℕ) :=
  jobs r ids (ordinary .key (j lane) 3 Job.seedCount) i
    (readGaussian (seedParams weightWords) some) 128 0 0

def allTrue (P : Prop) := @decide P (Classical.propDecidable P)

theorem allTrue_iff (P : Prop) : allTrue P = true ↔ P := by
  simp only [allTrue,decide_eq_true_eq]

def alive (f : ℕ → Option (Option ℤ)) : Bool :=
  allTrue (∀ i < W*N, (f i).join.isSome)

theorem alive_iff (f : ℕ → Option (Option ℤ)) :
    alive f = true ↔ ∀ i < W*N, (f i).join.isSome := allTrue_iff _

def openLane : Active := fun lane => alive (white r ids j lane)

def filled (scratch : RowC) : RowC := fun k =>
  let x := white r ids j (k/(W*N)) (k%(W*N))
  (x.join.map PackedSampler.whiteWord).getD (scratch k)

variable {t : ℕ}

theorem white_eq (hb : j t+B ≤ keyWords r) {i : ℕ} (hi : i<W*N) :
    white r ids j t i = some (seedResult (Device.white (tapeK r ids) j) t i) := by
  have he : j t+B ≤ (tapeK r ids).length := by
    rw [tapeK,stage_length];exact hb
  have hg : (Region.triple (j t) Job.seedCount).Fits (Bus.limit r .key) := by
    rw [Region.triple_fits,Bus.limit]
    change j t + 9666560 * 384 ≤ keyWords r
    unfold B at hb
    omega
  have hw := cdt ids hg ⟨i,hi⟩ (seedParams factors) Shape.white rfl some
  have eq (v : Option ℤ) : v.bind some = v := by cases v <;> rfl
  rw [eq] at hw
  rw [white,weights_loaded.2]
  exact hw.trans (congrArg some (Device.word _ _ _ he ⟨i,hi⟩))

theorem open_eq (hb : j t+B ≤ keyWords r) :
    openLane r ids j t = true ↔ live (Device.white (tapeK r ids) j) t = true := by
  refine Iff.trans (alive_iff _) (Iff.trans ?_ (selected _ _).symm)
  constructor
  · intro h i hi
    have e := h i hi
    rwa [white_eq _ _ _ hb hi,Option.join_some] at e
  · intro h i hi
    rw [white_eq _ _ _ hb hi,Option.join_some];exact h i hi

theorem held (hb : j t+B ≤ keyWords r) (scratch : RowC)
    (hl : openLane r ids j t = true) :
    Holds (filled r ids j scratch) t
      (whiteRows (sampleRow (Device.white (tapeK r ids) j) t)) := by
  have hh := white_ready _ scratch ((open_eq r ids j hb).mp hl)
  intro u i
  have hc := cell_address (show t<t+1 by omega) (row_lt u) i.isLt
  have hi : PackedSampler.rowId u*N+i.val < W*N := rect_range (row_lt u) i.isLt
  rw [← hh u i,filled,whitePass,hc.2.1,hc.2.2.1,white_eq _ _ _ hb hi,Option.join_some]

#print axioms white_eq
#print axioms open_eq
#print axioms held

end Fixture

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

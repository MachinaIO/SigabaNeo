import PE.ExpLUT.Practical.PackedSampler.Indexed

namespace AdvancedEncryption.ExpLUT.Practical.PackedSampler
open FastWords FastTransform PreimageSampling SpectralSampler ConcreteTV ConcreteSpectral
open Source BlockSampler FinitePE
noncomputable section
set_option maxHeartbeats 1600000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r s t u v w : ℕ} {I : Input calendar}

open PackedRing (actual)

/-- One block of 128 indexed triples per scalar. No condition on
the contents, or on saturation of neighboring coefficients. -/
abbrev Slice := ℕ → ℕ → List Bool

def seedResult (w : Slice) (l i : ℕ) := FiniteSampler.sample actual.seed (w l i)
def accepted (w : Slice) (l : ℕ) := ∀ i<W*N, (seedResult w l i).isSome=true

def live (w : Slice) : Active := by
  classical
  exact fun l => decide (accepted w l)

def whitePass (w : Slice) (scratch : RowC) : RowC := fun j =>
  ((seedResult w (j/(W*N)) (j%(W*N))).map whiteWord).getD (scratch j)

def seedVal (w : Slice) (l i : ℕ) := (seedResult w l i).getD 0
def sampleRow (w : Slice) (l : ℕ) := seedsOf (seedVal w l)

theorem selected (w : Slice) (l : ℕ) : live w l=true ↔ accepted w l := by
  simp [live]

theorem white_ready (w : Slice) (scratch : RowC) (h : live w l=true) :
    Holds (whitePass w scratch) l (whiteRows (sampleRow w l)) := by
  have hv (i : ℕ) (hi : i<W*N) : seedResult w l i = some (seedVal w l i) := by
    have hh := (selected _ _).mp h i hi
    unfold seedVal;cases he : seedResult w l i with
    | none => rw [he] at hh;contradiction
    | some z => rfl
  refine seed_input (w l) hv ?_
  intro i hi
  unfold whitePass
  rw [show (l*W*N+i)/(W*N)=l by unfold W N at *;omega,
    show (l*W*N+i)%(W*N)=i by unfold W N at *;omega,hv i hi];rfl

def sampled (ms : Master) (rp count : ℕ) (w : Slice) (scratch : RowC) :=
  launchCenters ms rp (live w) count (whitePass w scratch)

theorem accepted_centers {ms : Master} (h : MasterOf ms I)
    (ha : Admitted calendarProfile I.T 21000) (hl : l<c) (w : Slice) (scratch : RowC)
    (rp : ℕ) :
    if live w l then
      successLane ms rp (live w) c (whitePass w scratch) l (sampleRow w l) I
    else
      ∀ i<W*N, sampled ms rp c w scratch (l*W*N+i)=whitePass w scratch (l*W*N+i) := by
  cases he : live w l with
  | false => exact fun _ hi => masked hl he hi
  | true => exact checked_lane h (calendar_checked_words I ha) hl he (white_ready _ _ he) rp

def roundingPass (ms : Master) (rp count : ℕ) (w rnd : Slice) (scratch : RowC)
    (l i : ℕ) :=
  if live w l then FiniteSampler.sample
    (actual.rounding (sampled ms rp count w scratch (l*W*N+i)).re.val) (rnd l i)
  else none

def expected (I : Input calendar) (w rnd : Slice) (l : ℕ) (u : Coordinate calendar) :=
  if live w l then FiniteSampler.sample
    (actual.rounding (flatCenters 14 calendarBytes I calendarProfile (sampleRow w l) u))
    (rnd l (FiniteSampler.coordinateOrder calendar u).val)
  else none

theorem round_replay {ms : Master} (h : MasterOf ms I) (hl : l<c)
    (w rnd : Slice) (scratch : RowC) (rp : ℕ) (u : Coordinate calendar) :
    roundingPass ms rp c w rnd scratch l (FiniteSampler.coordinateOrder calendar u).val =
      expected I w rnd l u := by
  unfold roundingPass expected
  split
  · rename_i h₁
    have he := replay h hl h₁ rp (white_ready w scratch h₁)
      (fun v => rnd l (FiniteSampler.coordinateOrder calendar v).val)
    have hu := congrFun he u
    rw [coordinate_generic]
    rw [coordinate_generic] at hu
    exact hu
  · rfl

end
end AdvancedEncryption.ExpLUT.Practical.PackedSampler

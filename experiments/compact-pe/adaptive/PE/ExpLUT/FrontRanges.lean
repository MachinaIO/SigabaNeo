import PE.ExpLUT.GapRotate
import PE.ExpLUT.RangeMirror

/-! # Interval circuits for the forward FFT placement -/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.FrontRanges
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes FlatTree
open Sweep (Bounds Choice candidateSize degree Kept)
open Sweep.Router (lowBits)
open GapRotate.Driver (Intervals intervals Reflects)
open RangeMirror (Endpoint)

variable {D : Dims} {κ r R v z a : ℕ} {p : Plan} {e : Env}
  {s : Shape} {b : Bank D} {x : Mem D}

def changes := GapRotate.Driver.frontChanges RangeMirror.changes

/-- Both indices are independent of the mirror and cell loop counters. -/
theorem endpoints (hc : Choice e v z a) (he : s.e = degree z a) :
    Endpoint κ e candidateSize s.e ∧ Endpoint κ e lowBits (FlatPack.mu s) := by
  have hm := (Sweep.Router.coordinates hc he).2
  constructor
  · refine ⟨(hc.value κ).trans he.symm,fun j => ⟨?_,?_⟩⟩
    all_goals simp [candidateSize,Size.eval,bindVar,hc.index,hc.parity,he,degree]
  · refine ⟨?_,fun j => ⟨?_,?_⟩⟩
    all_goals simp [lowBits,Sweep.Router.beta,Size.eval,bindVar,hc.index,hc.parity,hm]

theorem reflects {L H : Size} {l h : ℕ} (hb : Bounds D p e r R v)
    (alloc : 2^R ≤ span p) (lo : Endpoint κ e L l) (hi : Endpoint κ e H h)
    (lh : l ≤ h) (hr : h ≤ R) :
    Reflects D κ p e R l h RangeMirror.changes (RangeMirror.node L H) := by
  intro b x hu hx
  exact RangeMirror.runs_moves hb alloc lo hi lh hr hu hx

/-- The hypothesis of GapRotate.Driver.level, including the empty restore range. -/
theorem ready (hr : R = 2*v+6) (alloc : 2^R ≤ span p) (s : Shape)
    (hb : Bounds D p e r R v) (hc : Choice e v z a) (he : s.e = degree z a) :
    GapRotate.Driver.Ready D κ p e R s RangeMirror.changes q := by
  obtain ⟨exp,low⟩ := endpoints (κ := κ) hc he
  have arena := Endpoint.arena (κ := κ) hb
  have size := (Sweep.Router.ranges (κ := κ) hb hc hr alloc he).size
  have := FlatPack.split s
  refine ⟨?_,reflects hb alloc exp arena (by omega) le_rfl,
    reflects hb alloc (exp.inc 3) arena size le_rfl,
    reflects hb alloc low (exp.inc 3) (by omega) size⟩
  intro j hj
  exact ⟨RangeMirror.local_changes j hj,by
    simp [RangeMirror.changes] at hj
    rcases hj with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide⟩

theorem runs (hr : R = 2*v+6) (alloc : 2^R ≤ span p) (hb : Bounds D p e r R v)
    (hc : Choice e v z a) (he : s.e = degree z a)
    (hu : b "U" 0 = 1) (hx : Has (b "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e node b t ∧ Preserves b t changes ∧ Kept b t ∧
      Has (t "X") 0 (2^R) (GapRotate.prepare R s x) :=
  GapRotate.Driver.front_run (Sweep.Router.ranges hb hc hr alloc he)
    (ready hr alloc s hb hc he) hu hx

theorem level (hr : R = 2*v+6) (alloc : 2^R ≤ span p) :
    Sweep.LevelSpec D κ p r R v false (GapRotate.Driver.node q) :=
  GapRotate.Driver.level hr alloc (scratch := RangeMirror.changes) (ready hr alloc)

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.FrontRanges

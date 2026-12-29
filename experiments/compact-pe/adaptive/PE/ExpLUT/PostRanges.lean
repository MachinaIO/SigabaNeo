import PE.ExpLUT.GapRotate
import PE.ExpLUT.RangeMirror

/-!
# Odd-frequency placement with two interval reversals

The frequency negation permutes rows. The separate minus wire folds the two
halves of each row before the odd rows are moved into the packed prefix.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.PostRanges
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes FlatTree
open Sweep (Bounds Choice Kept degree)
open Sweep.Router (lowBits wire_run wire_kept moves_append)
open FlatPack (mu moves toggle)
open RangeMirror (Endpoint)

variable {D : Dims} {κ r R v z a : ℕ} {p : Plan} {e : Env}
  {s : Shape} {b : Bank D} {x : Mem D}

def changes := ["X","B","H","Dg","direct","wrap","digitBit","L","R","Q","tmp"]

theorem local_changes : ∀ j ∈ changes, j ∈ localNames := by simp [changes,localNames]

theorem low_endpoint (hc : Choice e v z a) (he : s.e = degree z a) :
    Endpoint κ e lowBits (mu s) := by
  rw [(Sweep.Router.coordinates hc he).2]
  refine ⟨?_,fun d => ⟨?_,?_⟩⟩ <;>
    simp [lowBits,Sweep.Router.beta,Size.eval,bindVar,hc.index,hc.parity]

theorem size_le (h : Bounds D p e r R v) (hc : Choice e v z a) (he : s.e = degree z a) :
    s.e+3 ≤ R := by
  have := h.spare
  have := hc.ltz
  have := hc.lta
  unfold degree at he
  omega

theorem toChild_run (h : Bounds D p e r R v) (hc : Choice e v z a)
    (alloc : 2^R ≤ span p) (he : s.e = degree z a)
    (hu : b "U" 0 = 1) (hx : Has (b "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e toChild b t ∧ Preserves b t changes ∧ Kept b t ∧
      Has (t "X") 0 (2^R) (GapRotate.compress R s x) := by
  have ctx : Sweep.Router.Context D p e R := ⟨h.toRoom,alloc,h.space⟩
  have lo := low_endpoint (κ := κ) hc he
  have hi := Endpoint.arena (κ := κ) h
  have atLow : Sweep.Router.At κ e lowBits (mu s) := by
    refine ⟨lo.val,?_⟩
    simp [lowBits,Sweep.Router.beta,Size.eval,bindVar,hc.index,hc.parity,
      (Sweep.Router.coordinates hc he).2]
  have := FlatPack.split s
  have := size_le h hc he
  obtain ⟨u,ru,fu,xu⟩ := wire_run (γ := none) .minus ctx hu (atLow.inc 1)
    (by omega) (by simp [Sweep.Router.Stable]) hx
  have uu := (wire_kept fu).unit.trans hu
  obtain ⟨w,rw',fw,xw⟩ := wire_run (γ := none) .route ctx uu (atLow.inc 2)
    (by omega) (by simp [Sweep.Router.Stable]) xu
  have uw := (wire_kept fw).unit.trans uu
  obtain ⟨q,rq,fq,xq⟩ := RangeMirror.runs_moves h alloc (lo.inc 3) hi
    (by omega) le_rfl uw xw
  obtain ⟨t,rt,ft,xt⟩ := RangeMirror.runs_moves h alloc (lo.inc 1) hi
    (by omega) le_rfl ((wire_kept fq).unit.trans uw) xq
  have f : Preserves b t changes := ((fu.again fw).chain (fq.again ft)).more
    (by simp [changes,FlatPack.Wire.scratch,RangeMirror.changes])
  refine ⟨t,.cons ru (.cons rw' (.cons rq (.cons rt .nil))),f,wire_kept f,?_⟩
  rw [GapRotate.compress,GapRotate.fromOdd,GapRotate.unshift,moves_append,moves_append]
  exact xt

def negate (R : ℕ) (s : Shape) (c : RotatePlanes.Plane) (y x : Mem D) : Mem D :=
  (FlatPass.exec (FlatPass.negations (2^R) (FlatPass.cols s) (FlatPass.rows s-1))
    ((c,x),y)).1.2

theorem runs (h : Bounds D p e r R v) (hc : Choice e v z a)
    (alloc : 2^R ≤ span p) (he : s.e = degree z a)
    (hu : b "U" 0 = 1) (hx : Has (b "X") 0 (2^R) x)
    (c : RotatePlanes.Plane) (y : Mem D) :
    ∃ t, Runs D κ p e node b t ∧ Preserves b t changes ∧ Kept b t ∧
      Has (t "X") 0 (2^R) (GapRotate.compress R s (negate R s c y x)) := by
  obtain ⟨hl,hm⟩ := Sweep.Router.coordinates hc he
  have hw : FlatPass.cols s = z+2+a+2 := congrArg (· + 2) hm
  have hn : FlatPass.rows s = z+2+1 := congrArg (· + 1) hl
  obtain ⟨u,ru,fu,xu⟩ := NegateScan.runs (κ := κ) h hc alloc hu hx c y
  obtain ⟨t,rt,ft,kt,xt⟩ := toChild_run (κ := κ) h hc alloc he
    ((wire_kept fu).unit.trans hu) xu
  refine ⟨t,.cons ru (.cons rt .nil),
    (fu.more (by simp [NegateScan.changes,changes])).again ft,(wire_kept fu).trans kt,?_⟩
  rw [negate,hw,hn,Nat.add_sub_cancel]
  exact xt

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.PostRanges

import PE.ExpLUT.FrontRanges
import PE.ExpLUT.PostRanges
import PE.ExpLUT.FFTAdapt
import PE.ExpLUT.OrderedBack

/-!
# A single network of butterfly rounds per level

All positions of the short and long factors share public dimensions.
Run the interval permutations before and after the central network. The
network sees the actual parent exponent in a scalar word, so the work
of the butterfly stages no longer carries a sweep over candidate shapes.
-/

noncomputable section
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Floating
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid FlatTree Sweep

variable {D : Dims} {κ r R v z a j i : ℕ} {p : Plan} {e : Env} {s t u : Bank D}
  {side : Bool} {σ : Shape} {x : Mem D} {op : Node} {f : Shape → Mem D → Mem D}

def state (R : ℕ) (g : Shape) (x : Mem D) :=
  FlatPass.exec ((List.range (FlatPass.rows g)).flatMap
    (FlatPass.merge (2^R) (FlatPass.cols g))) (((fun _ => false),x),fun _ => 0)

def center (R : ℕ) (g : Shape) (x : Mem D) := (state R g x).1.2

def finish (R : ℕ) (orig : Mem D) (g : Shape) (x : Mem D) :=
  let m := state R g (GapRotate.prepare R g orig)
  GapRotate.compress R g (PostRanges.negate R g m.1.1 m.2 x)

theorem front_maps (hr : R = 2*v+6) (alloc : 2^R ≤ span p) :
    Maps D κ p r R v FrontRanges.node (GapRotate.prepare R) := by
  intro e b z a g x h hc he hu hx
  obtain ⟨t,rt,_,kt,xt⟩ := FrontRanges.runs (κ := κ) hr alloc h hc he hu hx
  exact ⟨t,rt,kt,xt⟩

theorem post_maps (alloc : 2^R ≤ span p) (orig : Mem D) :
    Maps D κ p r R v PostRanges.node (finish R orig) := by
  intro e b z a g x h hc he hu hx
  let m := state R g (GapRotate.prepare R g orig)
  obtain ⟨t,rt,_,kt,xt⟩ := PostRanges.runs (κ := κ) h hc alloc he hu hx m.1.1 m.2
  exact ⟨t,rt,kt,xt⟩

theorem forward_result (h : FlatPack.Room R σ) {L : ℕ} (hL : σ.child.cells ≤ L)
    {z : Mem D} (hx : Has x 0 σ.cells z) :
    Has (finish R x σ (center R σ (GapRotate.prepare R σ x))) 0 σ.child.cells (down D L σ z) := by
  have eq := GapRotate.fused_forward h hL (fun _ => false) (fun _ => 0) hx
  rw [GapRotate.butterflies,FlatPass.exec_append] at eq
  exact eq

theorem step_run (pays : Adapts D κ p r R v op (center R)) (hr : R = 2*v+6)
    (alloc : 2^R ≤ span p) (h : Bounds D p e r R v) (lo : 3 ≤ σ.e)
    (hs : Sweep.Fits r σ) (hu : s "U" 0 = 1) (hk : s "spread" 0 = (↑σ.e : ZMod D.q))
    (hx : Saved side s σ.cells x) :
    ∃ t, Runs D κ p e (step side op) s t ∧ Still side s t ∧
      (if 4 ≤ σ.e then Saved side t σ.child.cells (down D (FlatTree.width r) σ x)
        else Saved side t σ.cells x) := by
  let orig := s (channel side)
  have start : Saved side s (2^R) orig := by intro i _; rw [zero_add]
  obtain ⟨b,rb,kb,yb⟩ := choose_all (κ := κ) (front_maps hr alloc) hs.valid h hu hk start
  obtain ⟨u,ru,ku,yu⟩ := adapt_run pays lo hs.valid h (kb.unit.trans hu)
    ((congrFun kb.stack _).trans hk) yb
  have q := kb.trans ku
  obtain ⟨t,rt,kt,yt⟩ := choose_all (κ := κ) (post_maps alloc orig) hs.valid h
    (q.unit.trans hu) ((congrFun q.stack _).trans hk) yu
  refine ⟨t,.cons rb (.cons ru (.cons rt .nil)),q.trans kt,?_⟩
  have cap : FlatTree.width r ≤ 2^R := by have := h.active; omega
  by_cases active : 4 ≤ σ.e
  · simp only [ite_eq_left active] at yt ⊢
    have size : σ.e+3 ≤ R := by have := hs.valid; have := h.depth; omega
    have space : σ.count*(σ.p.T*σ.p.P) ≤ 2^R := by
      rw [Shape.grid]
      exact (Nat.mul_le_mul_left 8 hs.parent).trans h.active
    have room := FlatPack.Room.of_grid size space
    have val := forward_result room (hs.child active) (x := orig) (z := x) hx
    intro j hj
    rw [yt j (hj.trans_le ((hs.child active).trans cap))]
    simpa only [zero_add] using val j hj
  · simp only [ite_eq_right active] at yt ⊢
    intro j hj
    rw [yt j (hj.trans_le (hs.parent.trans cap))]
    simpa only [zero_add] using hx j hj

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Floating

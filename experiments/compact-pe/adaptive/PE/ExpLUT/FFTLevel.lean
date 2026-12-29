import PE.ExpLUT.FFTPlace
import PE.ExpLUT.FFTRounds
import PE.ExpLUT.FloatingMerge
import PE.ExpLUT.FloatingPair
import PE.ExpLUT.MergeScan
import PE.ExpLUT.NegateScan
import PE.ExpLUT.MirrorScan
import PE.ExpLUT.FoldScan
import PE.ExpLUT.CloseScan

/-!
# Linking the packed FFT to the physical bank

The number of live parents is used only for the invariant. The nodes
also run on an empty batch, which is how all unselected shapes are
shown to have a total execution.
-/

noncomputable section
set_option maxHeartbeats 1200000

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Sweep
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Lattices Cslib Dim Stripes FlatTree Router

variable {D : Dims} {κ R r v z a : ℕ} {p : Plan} {e : Env} {s t : Bank D}
  {x : Mem D} {g : Shape}

def image (D : Dims) (R : ℕ) (g : Shape) (inv : Bool) :=
  FlatPass.applyPass D R (fun _ => false) (fun _ => 0) g inv

theorem pass_run (inv : Bool) (h : Bounds D p e r R v) (hc : Choice e v z a)
    (alloc : 2^R ≤ span p) (hg : g.e = degree z a) (hu : s "U" 0 = 1)
    (hx : Has (s "X") 0 (2^R) x) :
    ∃ t, Runs D κ p e (pass inv) s t ∧ Kept s t ∧ Has (t "X") 0 (2^R) (image D R g inv x) := by
  let w := z+2+a+2
  let n := z+2+1
  have hn : FlatPass.rows g = n := congrArg (·+1) (coordinates hc hg).1
  have hw : FlatPass.cols g = w := by
    have := FlatPass.bits g
    unfold degree at hg
    unfold n at hn
    unfold w
    omega
  let a0 : FlatPass.State (ZMod D.q) := ((fun _ => false,x),fun _ => 0)
  let a1 := FlatPass.exec (FlatPass.moves (2^R) w (FlatFFT.mirrors n (n/2))) a0
  let a2 := FlatPass.exec ((List.range n).flatMap (FlatPass.merge (2^R) w)) a1
  obtain ⟨u,ru,fu,xu⟩ := MirrorScan.runs (κ := κ) h hc alloc hu hx a0.1.1 a0.2
  have ku := wire_kept fu
  have uu := ku.unit.trans hu
  obtain ⟨b,rb,fb,xb⟩ := MergeScan.runs (κ := κ) h hc alloc uu xu a1.1.1 a1.2
  have kb := ku.trans (wire_kept fb)
  cases inv
  · obtain ⟨t,rt,ft,xt⟩ := NegateScan.runs (κ := κ) h hc alloc (kb.unit.trans hu) xb a2.1.1 a2.2
    refine ⟨t,.cons ru (.cons rb (.cons rt .nil)),kb.trans (wire_kept ft),?_⟩
    rw [image,FlatPass.applyPass,hn,hw,FlatPass.schedule,FlatPass.exec_append,
      FlatPass.rounds,FlatPass.exec_append]
    exact xt
  · refine ⟨b,.cons ru (.cons rb .nil),kb,?_⟩
    rw [image,FlatPass.applyPass,hn,hw,FlatPass.schedule,ite_eq_left rfl,List.append_nil,
      FlatPass.rounds,FlatPass.exec_append]
    exact xb

theorem enough (h : Bounds D p e r R v) (hw : g.child.cells ≤ FlatTree.width r) :
    g.cells ≤ FlatTree.width r ∧ 8*g.cells ≤ 2^R := by
  rw [Shape.twice] at hw
  have := h.active
  omega

theorem image_ok (inv : Bool) (ha : 8*g.cells ≤ 2^R) :
    FlatTree.Grid.Implements D g inv (image D R g inv) :=
  FlatPass.implements D (by rw [Shape.grid]; exact ha) _ _ inv

theorem forward_ok (hr : R = 2*v+6) (alloc : 2^R ≤ span p) :
    LevelSpec D κ p r R v false forward := by
  intro e s z a g x h hc hg hw hu hx
  obtain ⟨_,ha⟩ := enough h hw
  have b := ranges (κ := κ) h hc hr alloc hg
  have room : FlatPack.Room R g := FlatPack.Room.of_grid b.size (by rw [Shape.grid]; exact ha)
  have full : Has (s "X") 0 (2^R) (s "X") := by intro i _; rw [zero_add]
  obtain ⟨t,rt,ft,xt⟩ := open_run (κ := κ) b hu full
  obtain ⟨u,ru,fu,xu⟩ := pass_run (κ := κ) false h hc alloc hg (ft.unit.trans hu) xt
  obtain ⟨w,rw',fw,xw⟩ := reduce_run (κ := κ) b (fu.unit.trans (ft.unit.trans hu)) xu
  have correct := FlatPack.forward room hw (image_ok (D := D) false ha) hx
  refine ⟨w,.cons rt (.cons ru (.cons rw' .nil)),(ft.trans fu).trans fw,?_⟩
  intro i hi
  change i < g.child.cells at hi
  have lim : i < 2^R := by have := h.active; omega
  exact (xw i lim).trans (by simpa [changeLevel] using correct i hi)

theorem inverse_ok (hr : R = 2*v+6) (alloc : 2^R ≤ span p) :
    LevelSpec D κ p r R v true inverse := by
  intro e s z a g x h hc hg hw hu hx
  obtain ⟨hl,ha⟩ := enough h hw
  have b := ranges (κ := κ) h hc hr alloc hg
  have room : FlatPack.Room R g := FlatPack.Room.of_grid b.size (by rw [Shape.grid]; exact ha)
  have full : Has (s "X") 0 (2^R) (s "X") := by intro i _; rw [zero_add]
  obtain ⟨t,rt,ft,xt⟩ := inject_run (κ := κ) b hu full
  obtain ⟨u,ru,fu,xu⟩ := pass_run (κ := κ) true h hc alloc hg (ft.unit.trans hu) xt
  have ku := ft.trans fu
  obtain ⟨w,rw',fw,xw⟩ := FoldScan.runs (κ := κ) h hc alloc (ku.unit.trans hu) xu g hg
  have kw := ku.trans (wire_kept fw)
  obtain ⟨y,ry,fy,xy⟩ := CloseScan.runs (κ := κ) h hc alloc (kw.unit.trans hu) xw
  have correct := FlatPack.backward room hl (image_ok (D := D) true ha) hx
  obtain ⟨hp,hm⟩ := coordinates hc hg
  have he : FlatFold.mu g = z+2+a := hm
  rw [← he,← hp] at xy
  refine ⟨y,.cons rt (.cons ru (.cons rw' (.cons ry .nil))),kw.trans (wire_kept fy),?_⟩
  intro i hi
  change i < g.cells at hi
  have lim : i < 2^R := by omega
  refine (xy i lim).trans ?_
  change _ = up D (FlatTree.width r) g x i
  rw [← correct]
  exact FlatFold.packed_at D b.size ha hl _ hi

theorem adaptive_ok (alloc : 2^R ≤ span p) :
    Floating.Adapts D κ p r R v adaptive (Floating.center R) := by
  intro e b g x h _ upper hk hu hx
  have spec : FloatingMerge.PairSpec D κ p r R v FloatingPair.node := by
    intro e s w j y
    exact FloatingPair.pair_run
  have room : g.e+3 ≤ R := by have := h.depth; omega
  obtain ⟨t,rt,_,kt,xt⟩ := FloatingMerge.runs_grid spec g h alloc hu hk room hx
    (fun _ => false) (fun _ => 0)
  exact ⟨t,rt,kt,xt⟩

theorem product_run {x y : Rg D} {m : ℕ} (h : Bounds D p e D.e R v)
    (hr : R = 2*v+6) (ready : FlatLeaf.Ready D p e m (4*R+6))
    (hu : s "U" 0 = 1) (hx : Saved false s D.N (Schoolbook.coeff x))
    (hy : Saved true s D.N (Schoolbook.coeff y)) (small : cnorm x ≤ 16) :
    ∃ t, Runs D κ p e product s t ∧ t "U" 0 = 1 ∧
      Saved false t D.N (Schoolbook.coeff (x*y)) := by
  have alloc : 2^R ≤ span p := by rw [← h.f,ready.length]; exact ready.space
  have hb (i : ℕ) (hi : i < D.N) : zabs (Schoolbook.coeff x i) < 2^5 := by
    rw [Schoolbook.coeff, dite_eq_left hi]
    exact ((zabs_coeffs_le_cnorm _ _).trans small).trans_lt (by decide)
  obtain ⟨t,rt,ut,out⟩ := Floating.both_run (κ := κ) (adaptive_ok alloc) hr alloc (inverse_ok hr alloc)
    h ready hu hx hy hb
  have val := output_column small out
  refine ⟨t,rt,ut,?_⟩
  intro j hj
  rw [Nat.zero_add,Schoolbook.coeff,dite_eq_left hj,← val,altCoeff _ _ _ (by omega),
    ite_eq_left hj,ite_eq_right (by simp),sub_zero]
  rfl

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Sweep

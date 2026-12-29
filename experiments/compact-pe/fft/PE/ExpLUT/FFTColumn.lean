import PE.ExpLUT.FFTDriver
import PE.ExpLUT.FlatLeaf

/-! # The leaf block and the complete column circuit -/

noncomputable section

namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Sweep
open SigabaNeo SigabaNeo.Lattices SigabaNeo.Circuit Finset Cslib Dim Stripes Stripes.Grid FlatTree

variable {D : Dims} {κ r R v m : ℕ} {p : Plan} {e : Env} {s t : Bank D}
  {x y z : Mem D} {fwd rev : Node}

theorem transfer_run {toBuf fromBuf : String} (h : Bounds D p e r R v) (s : Bank D)
    (ht : toBuf ∈ localNames) (hf : fromBuf ∈ localNames) :
    ∃ t, Runs D κ p e (transfer toBuf fromBuf) s t ∧ Preserves s t [toBuf] ∧
      Has (t toBuf) 0 (2^R) (s fromBuf) := by
  have fit (b : String) (hb : b ∈ localNames) : FitsRef D κ p e (ptr b) (2^R) := by
    change 0 + 2^R ≤ cap D p b ∧ _
    rw [Nat.zero_add]
    exact ⟨h.toRoom.fits hb,Nat.two_pow_pos _⟩
  refine ⟨_,Runs.copy (sz := "F") h.f (fit _ ht) (fit _ hf),?_,?_⟩
  · intro j hj
    exact Function.update_of_ne (by simpa [ptr] using hj) _ _
  · intro j hj
    simp [writeRange,ptr,Index.eval,hj]

theorem depth_bound (r : ℕ) : depth r ≤ r :=
  Nat.clog_le_of_le_pow ((Nat.sub_le _ _).trans (Nat.lt_two_pow_self (n := r)).le)

def result (D : Dims) (r : ℕ) (x y : Mem D) :=
  let l := depth r
  back D r 5 l (bottom D (FlatTree.width r) (tier r 5 l)
    (front D r 5 l x) (front D r 5 l y))

theorem middle_run (h : Bounds D p e r R v)
    (ready : FlatLeaf.Ready D p e m (4*R+6))
    (hx : ∀ i < 2^r, zabs (x i) < 2^5) (prev : UpState r x y r s) :
    ∃ t, Runs D κ p e middle s t ∧ DownState r (result D r x y) r t := by
  let g := tier r 5 (depth r)
  let X := front D r 5 (depth r) x
  let Y := front D r 5 (depth r) y
  have hc : g.cells = FlatTree.width r := active r 5 _
  have hw : FlatTree.width r ≤ 2^R := by have := h.active; omega
  have ha : g.cells ≤ m*8 := by rw [hc,← ready.length,h.f]; exact hw
  have hb : g.bits ≤ 4*R+6 := by
    have := h.depth
    exact (bits_le r 5 _ le_rfl).trans (by omega)
  have hf : (level r r).cells = g.cells := by
    rw [level,height,min_eq_right (depth_bound r)]
  have xs := prev.left
  have ys := prev.right
  rw [hf,fed,height,min_eq_right (depth_bound r)] at xs ys
  obtain ⟨a,ra,fa,xa⟩ := transfer_run (κ := κ) (toBuf := "X") (fromBuf := "input")
    h s (by decide) (by decide)
  obtain ⟨b,rb,fb,yb⟩ := transfer_run (κ := κ) (toBuf := "Y") (fromBuf := "part")
    h a (by decide) (by decide)
  have xb : ∀ j < g.cells, b "X" j = X j := by
    intro j hj
    rw [fb _ (by decide)]
    have a' := xa j (hj.trans_le (hc.le.trans hw))
    rw [Nat.zero_add] at a'
    exact a'.trans (by simpa [Saved,channel,X] using xs j hj)
  have yb' : ∀ j < g.cells, b "Y" j = Y j := by
    intro j hj
    have b' := yb j (hj.trans_le (hc.le.trans hw))
    rw [Nat.zero_add,fa _ (by decide)] at b'
    exact b'.trans (by simpa [Saved,channel,Y] using ys j hj)
  have ub : b "U" 0 = 1 := by rw [fb _ (by decide),fa _ (by decide),prev.unit]
  obtain ⟨c,rc,fc,zc,_⟩ := FlatLeaf.bottom_run (κ := κ) ready ub h.small
    (FlatLeaf.final_width h.first) hb ha (front_short D r 5 _ le_rfl x hx) xb yb'
  obtain ⟨t,rt,ft,zt⟩ := transfer_run (κ := κ) (toBuf := "input") (fromBuf := "Z")
    h c (by decide) (by decide)
  refine ⟨t,.cons ra (.cons rb (.cons rc (.cons rt .nil))),?_,prev.stack.same ?_,?_⟩
  · rw [ft _ (by decide),fc _ (by decide),ub]
  · rw [ft _ (by decide),fc _ (by decide),fb _ (by decide),fa _ (by decide)]
  · refine ⟨bottom D (FlatTree.width r) g X Y,?_,?_⟩
    · rw [hf]
      intro j hj
      have zz := zc j hj
      rw [hc] at zz
      exact (zt j (hj.trans_le (hc.le.trans hw))).trans zz
    · rw [height,min_eq_right (depth_bound r)]
      rfl

theorem both_run (forward : LevelSpec D κ p r R v false fwd)
    (reverse : LevelSpec D κ p r R v true rev) (h : Bounds D p e r R v)
    (ready : FlatLeaf.Ready D p e m (4*R+6))
    (hu : s "U" 0 = 1) (hx : Saved false s (2^r) x) (hy : Saved true s (2^r) y)
    (small : ∀ i < 2^r, zabs (x i) < 2^5) :
    ∃ t, Runs D κ p e (both fwd rev) s t ∧ t "U" 0 = 1 ∧
      Saved false t (2^r) (FlatTree.run D r 5 x y) := by
  obtain ⟨a,ra,ha⟩ := rise_run forward h hu hx hy
  obtain ⟨b,rb,hb⟩ := middle_run (κ := κ) h ready small ha
  obtain ⟨t,rt,ut,out⟩ := fall_run reverse h hb
  refine ⟨t,.cons ra (.cons rb (.cons rt .nil)),ut.symm.trans hb.unit,?_⟩
  intro i hi
  rw [out i hi]
  change result D r x y i = FlatTree.row D (2^r) (result D r x y) 0 i
  simp [FlatTree.row,hi]

theorem output_column {x y : Rg D} (hx : cnorm x ≤ 16)
    (saved : Saved false s (2^D.e)
       (FlatTree.run D D.e 5 (Schoolbook.coeff x) (Schoolbook.coeff y))) :
    embed D.N D.N (s "input") = x*y := by
  rw [← FlatTree.column D x y hx]
  have h : ∀ i < D.N, s "input" i =
      FlatTree.run D D.e 5 (Schoolbook.coeff x) (Schoolbook.coeff y) i := by
    intro i hi
    simpa [channel] using saved i hi
  unfold embed
  exact sum_congr rfl fun i hi => by rw [h i (mem_range.mp hi)]

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Sweep

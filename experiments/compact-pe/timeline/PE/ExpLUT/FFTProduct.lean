import PE.ExpLUT.FFTSweep
import PE.ExpLUT.FFTReverse

/-! # Three passes of one clock and the eight-cell base product -/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Timeline
open SigabaNeo SigabaNeo.Lattices SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid FlatTree
open Sweep (Bounds transfer transfer_run constant constant_run scanTo writes_before writes_frame)
open FlatPass (rows)
open RotatePlanes (Plane)

variable {D : Dims} {κ r R v j d : ℕ} {p : Plan} {e : Env} {s t : Bank D}
  {x y : Mem D} {g : Shape}

open Sweep (channel channel_in Saved)
variable {side inv : Bool} {a : Slot} {i : ℕ}

variable {m : ℕ} {op : Node}

def leaves (D : Dims) (r : ℕ) (x y : Mem D) :=
  bottom D (FlatTree.width r) (tier r 5 (depth r))
    (front D r 5 (depth r) x) (front D r 5 (depth r) y)

theorem middle_run (h : Bounds D p e r R v)
    (ready : FlatLeaf.Ready D p e m (4*R+6))
    (hx : ∀ i < 2^r, zabs (x i) < 2^5) (prev : Ready s r R)
    (xs : Saved false s (tier r 5 (depth r)).cells (front D r 5 (depth r) x))
    (ys : Saved true s (tier r 5 (depth r)).cells (front D r 5 (depth r) y)) :
    ∃ t, Runs D κ p e Sweep.middle s t ∧ Ready t r R ∧
      Saved false t (tier r 5 (depth r)).cells (leaves D r x y) := by
  let g := tier r 5 (depth r)
  let X := front D r 5 (depth r) x
  let Y := front D r 5 (depth r) y
  have hc : g.cells = FlatTree.width r := active r 5 _
  have hw : FlatTree.width r ≤ 2^R := by have := h.active; omega
  have ha : g.cells ≤ m*8 := by rw [hc,← ready.length,h.f]; exact hw
  have hb : g.bits ≤ 4*R+6 := by
    have := h.depth
    exact (bits_le r 5 _ le_rfl).trans (by omega)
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
  have keep := ((fa.chain fb).chain fc).chain ft
  refine ⟨t,.cons ra (.cons rb (.cons rc (.cons rt .nil))),
    prev.same (keep _ (by decide)) (keep _ (by decide)) (keep _ (by decide)),?_⟩
  intro j hj
  have zz := zc j hj
  rw [hc] at zz
  exact (zt j (hj.trans_le (hc.le.trans hw))).trans zz

theorem both_run (ending : EndSpec D κ p r R v false op)
    (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (ready : FlatLeaf.Ready D p e m (4*R+6))
    (hu : s "U" 0 = 1) (hx : Saved false s (2^r) x) (hy : Saved true s (2^r) y)
    (small : ∀ i < 2^r, zabs (x i) < 2^5) :
    ∃ t, Runs D κ p e (both op) s t ∧ t "U" 0 = 1 ∧
      Saved false t (2^r) (FlatTree.run D r 5 x y) := by
  obtain ⟨a,ra,fa,pa⟩ := generate_run (κ := κ) h alloc hu
  have qa : Ready a r R := ⟨pa,by rw [fa _ (by decide),hu]⟩
  obtain ⟨b,rb,qb,kb,xb⟩ := sweep_forward ending h alloc qa (hx.same (fa _ (by decide)))
  obtain ⟨c,rc,qc,kc,yc⟩ := sweep_forward ending h alloc qb
    (hy.same (kb.trans (fa _ (by decide))))
  obtain ⟨u,ru,qu,zu⟩ := middle_run (κ := κ) h ready small qc (xb.same kc) yc
  obtain ⟨t,rt,qt,out⟩ := sweep_reverse (κ := κ) reverse_ok h alloc qu zu
  refine ⟨t,.cons ra (.cons rb (.cons rc (.cons ru (.cons rt .nil)))),qt.unit,?_⟩
  intro i hi
  rw [out i hi]
  change Sweep.result D r x y i = FlatTree.row D (2^r) (Sweep.result D r x y) 0 i
  simp [FlatTree.row,hi]

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Timeline

import PE.ExpLUT.FFTFetch

/-! # The two boundary switches of a butterfly -/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Timeline
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid FlatTree
open Sweep (Bounds transfer transfer_run constant constant_run scanTo writes_before writes_frame)
open FlatPass (rows)
open RotatePlanes (Plane)

variable {D : Dims} {κ r R v j d : ℕ} {p : Plan} {e : Env} {s t : Bank D}
  {x y : Mem D} {g : Shape}

open Sweep (channel channel_in Saved)
variable {side inv : Bool} {a : Slot} {i : ℕ}

theorem startData_run (inv : Bool) (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (ha : live r ⟨g.e,j⟩) (st : Head s ⟨g.e,j⟩)
    (hx : Saved side s (2^R) x) :
    ∃ t, Runs D κ p e (startData inv side) s t ∧ Stable s t ∧
      Has (t "X") 0 (2^R) (entryData R inv g j x) := by
  obtain ⟨a,ra,fa,xa⟩ := transfer_run (κ := κ) (toBuf := "X") h s (by decide) (channel_in side)
  have f := Stable.of_frame fa
  obtain ⟨hg,hd,hj⟩ : 3 ≤ g.e ∧ g.e ≤ r ∧ j < g.e/2+1 := ha
  obtain ⟨b,rb,fb,xb⟩ := WordLayout.begin_run (κ := κ) inv h alloc hg
    (by have := h.depth; omega) ⟨by rw [f.unit,hu],(st.next f).d⟩ (prefix_of xa hx)
  have frame := f.trans (Stable.of_frame fb)
  have original : Has (b (channel side)) 0 (2^R) x := by
    rw [frame.keep]
    exact hx
  obtain ⟨t,rt,ft,out⟩ := mux_run (κ := κ) (flag := "pos") (dst := "X") h
    (by decide) (by decide) (channel_in side) (by decide) (by decide) original xb
  have small : j < D.q := lt_trans (show j < r by omega) h.level_small
  have eq : b "pos" 0 = 0 ↔ j = 0 := by
    rw [show b "pos" 0 = ↑j from (st.next frame).j]
    exact cast_zero small
  simp only [eq] at out
  refine ⟨t,.cons ra (.cons rb (.cons rt .nil)),frame.trans (Stable.of_frame ft),?_⟩
  unfold entryData
  split_ifs at out ⊢ <;> assumption

def merged (R : ℕ) (inv : Bool) (g : Shape) (j : ℕ) (x : Mem D) (c : Plane) (y : Mem D) :=
  FlatPass.exec (FlatPass.merge (2^R) (FlatPass.cols g) j) ((c,entryData R inv g j x),y)

theorem openRow_run (inv : Bool) (h : Bounds D p e r R v) (alloc : 2^R ≤ span p)
    (hu : s "U" 0 = 1) (ha : live r ⟨g.e,j⟩) (st : Head s ⟨g.e,j⟩)
    (hx : Saved side s (2^R) x) (c : Plane) (y : Mem D) :
    ∃ t, Runs D κ p e (openRow inv side) s t ∧ Stable s t ∧
      Has (t "X") 0 (2^R) (merged R inv g j x c y).1.2 ∧
      Has (t "outside") 0 (2^R) (merged R inv g j x c y).1.2 := by
  obtain ⟨a,ra,fa,xa⟩ := startData_run (κ := κ) inv h alloc hu ha st hx
  have hd : g.e+3 ≤ R := by have h' : g.e ≤ r := ha.2.1; have := h.depth; omega
  obtain ⟨b,rb,fb,xb⟩ := WordButterfly.runs (κ := κ) (s := a) h alloc
    (by rw [fa.unit,hu]) (st.next fa).d hd (st.next fa).j ha.2.2 xa c y
  obtain ⟨t,rt,ft,xt⟩ := transfer_run (κ := κ) (toBuf := "outside") (fromBuf := "X")
    h b (by decide) (by decide)
  exact ⟨t,.cons ra (.cons rb (.cons rt .nil)),
    (fa.trans (Stable.of_frame fb)).trans (Stable.of_frame ft),
    by rw [ft _ (by decide)]; exact xb,prefix_of xt xb⟩

theorem chooseLast_run (h : Bounds D p e r R v) (hu : s "U" 0 = 1)
    (ha : live r ⟨g.e,j⟩) (st : Head s ⟨g.e,j⟩)
    (hx : Has (s "X") 0 (2^R) x) (hy : Has (s "outside") 0 (2^R) y) :
    ∃ t, Runs D κ p e chooseLast s t ∧ Stable s t ∧
      Has (t "X") 0 (2^R) (if j+1 = rows g then x else y) := by
  obtain ⟨a,ra,fa,reg⟩ := inspect_run (κ := κ) h hu ha st
  obtain ⟨hg,hd,hj⟩ : 3 ≤ g.e ∧ g.e ≤ r ∧ j < g.e/2+1 := ha
  have lt : g.e/2+1-(j+1) < D.q := lt_trans (show _ < r by omega) h.level_small
  have eq : a "tmp" 0 = 0 ↔ j+1 = rows g := by
    rw [reg.left,cast_zero (show (flip ⟨g.e,j⟩).row < D.q from lt)]
    change g.e/2+1-(j+1) = 0 ↔ j+1 = g.e/2+1
    omega
  obtain ⟨t,rt,ft,out⟩ := mux_run (κ := κ) (s := a) (dst := "X") (flag := "tmp")
    (yes := "outside") (no := "X") h (by decide) (by decide) (by decide) (by decide) (by decide)
    (x := y) (by rw [fa _ (by decide)]; exact hy)
    (y := x) (by rw [fa _ (by decide)]; exact hx)
  simp only [eq] at out
  refine ⟨t,.cons ra (.cons rt .nil),Stable.of_frame (fa.chain ft),?_⟩
  split_ifs at out ⊢ <;> assumption

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.Timeline

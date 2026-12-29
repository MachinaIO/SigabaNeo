import PE.ExpLUT.FFTPulse
import PE.ExpLUT.WordShift
import PE.ExpLUT.WordPair
import PE.ExpLUT.AdaptiveMarks

/-! # A butterfly driven by two scalar words -/

noncomputable section
set_option linter.overlappingInstances false
namespace AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.WordButterfly
open SigabaNeo SigabaNeo.Circuit Cslib Dim Stripes Stripes.Grid FlatTree
open Sweep (Bounds transfer transfer_run constant constant_run scanTo writes_before writes_frame)
open FlatPass (rows)
open RotatePlanes (Plane)

variable {D : Dims} {κ r R v j d : ℕ} {p : Plan} {e : Env} {s t : Bank D}
  {x y : Mem D} {g : Shape}

theorem decode_shape (h : Bounds D p e r R v) (hu : s "U" 0 = 1)
    (word : s "spread" 0 = ↑g.e) (hd : g.e+3 ≤ R) :
    ∃ t, Runs D κ p e AdaptiveMarks.decode s t ∧ Preserves s t ["mid","period","block"] ∧
      AdaptiveMarks.Words t (FlatPass.cols g) (rows g) := by
  have hc : FlatPass.cols g = g.e/2+g.e%2+2 := by unfold FlatPass.cols CoeffFFT.nextExp; omega
  rw [hc]
  exact AdaptiveMarks.decode_run h hu word (lt_trans (by omega)
    (lt_trans (Nat.lt_two_pow_self (n := R)) h.space))

def changes := ["mid","period","block"] ++ WordPair.changes ++ WordShift.changes

theorem runs (h : Bounds D p e r R v) (alloc : 2^R ≤ span p) (hu : s "U" 0 = 1)
    (word : s "spread" 0 = ↑g.e) (hd : g.e+3 ≤ R) (level : s "pos" 0 = ↑j)
    (hj : j < rows g) (hx : Has (s "X") 0 (2^R) x) (c : Plane) (y : Mem D) :
    ∃ t, Runs D κ p e node s t ∧ Preserves s t changes ∧
      Has (t "X") 0 (2^R)
        (FlatPass.exec (FlatPass.merge (2^R) (FlatPass.cols g) j) ((c,x),y)).1.2 := by
  have size := FlatPass.bits g
  have hw : FlatPass.cols g ≤ R := by omega
  have le : j+1 ≤ FlatPass.cols g := by
    change j < g.e/2 + 1 at hj
    unfold FlatPass.cols CoeffFFT.nextExp
    omega
  obtain ⟨a,ra,fa,wa⟩ := decode_shape (κ := κ) h hu word hd
  obtain ⟨b,rb,fb,both⟩ := WordPair.pair_run (κ := κ) h alloc
    (by rw [fa _ (by decide),hu]) wa.cols hw (j := j) (by rw [fa _ (by decide),level])
    (by omega) (x := x) (by rw [fa _ (by decide)]; exact hx)
  obtain ⟨even,odd⟩ := both (by omega)
  have frame := fa.chain fb
  let m := put b "period" 0 (b "pos" 0 + b "U" 0)
  have rm : Runs D κ p e (add (ptr "period") (ptr "pos") (ptr "U")) b m :=
    Runs.add h.k (local_fits (by decide)) (local_fits (by decide)) (local_fits (by decide))
  have fm : Preserves b m ["period"] := put_frame _ _ _ _
  have top : m "period" 0 = ↑(j+1) := by
    simp [m,put,frame "pos" (by decide),frame "U" (by decide),level,hu]
  obtain ⟨u,ru,fu,shift⟩ := WordShift.runs (κ := κ) (s := m) h alloc
    (by rw [fm _ (by decide),frame _ (by decide),hu])
    (by rw [fm _ (by decide),fb _ (by decide),wa.cols]) top (by omega) le hw
    (x := MergeScan.broadcast _ _ _ true x) (by rw [fm _ (by decide)]; exact odd)
  have rt := Sweep.scan_run (κ := κ) (s := u) (z := "X") (.add "Y" "X") h.toRoom
    (by decide) (by decide) (by decide)
  refine ⟨_,.cons ra (.cons rb (.cons rm (.cons ru (.cons rt .nil)))),
    (((frame.chain fm).chain fu).chain (writes_frame _ _)).more
      (by simp [changes,WordPair.changes,WordShift.changes]),?_⟩
  intro i hi
  rw [MergeScan.merge_at c x y hi,zero_add,writes_before _ hi,Sweep.LaneOp.val,
    fu "Y" (by decide),fm _ (by decide)]
  simpa only [zero_add] using congrArg₂ (· + ·) (even i hi) (shift i hi)

end AdvancedCryptography.ExpLUT.Arch.EncRun.Blocks.WordButterfly

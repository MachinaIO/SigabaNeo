import PE.ExpLUT.Practical.PackedRing.Branch
import PE.ExpLUT.Practical.PackedRing.CPUProject
import PE.ExpLUT.Practical.PackedRing.Input
import PE.ExpLUT.Practical.PackedRing.Kernel
import PE.ExpLUT.Practical.PackedRing.Local
import PE.ExpLUT.Practical.PackedRing.Barrier
import PE.ExpLUT.Practical.PackedRing.Anchor
import PE.ExpLUT.Practical.PackedRing.Sparse

namespace AdvancedEncryption.ExpLUT.Practical.PackedRing
open SigabaNeo.Lattices Cslib
noncomputable section
set_option maxHeartbeats 900000
set_option maxRecDepth 5000
variable {m n k d i j t a b : ℕ}
/-!
Entry points for the calendar packed-ring kernels. Memory is a flat array
of uint32 words, with specifications only at allocated offsets. Either
width is allowed. The integer sign and CRT lemmas also cover the two-tower
signed-convolution path in the streaming engine.
-/
variable {big : Bool} {X Y : Memory} {p : ℕ}

def Active (big : Bool) (X : Memory) (p : ℕ) :=
  ∀ t < width big, ∀ i < N, X (offset big p t i) < tower big t

theorem active_iff : Active big X p ↔ Canonical big (read big X p) := by
  constructor
  · intro h m hm i hi
    obtain ⟨ht,he⟩ := tower_index hm
    have ha := h _ ht _ hi
    rw [he] at ha;exact ha
  · intro h t ht i hi
    have ha := h _ (index_tower ht).1 i hi
    rw [read_at _ _ _ ht] at ha;exact ha

theorem Enc.atWord {A : Model big} {Y : Memory}
    (hx : Enc big (read big X p) A) (hy : Enc big (read big Y p) A)
    (ht : t < width big) (hi : i < N) :
    X (offset big p t i) = Y (offset big p t i) := by
  have hm := (index_tower ht).1
  have h := (hx _ hm ⟨i,hi⟩).val.symm.trans (hy _ hm ⟨i,hi⟩).val
  rw [read_at _ _ _ ht,read_at _ _ _ ht] at h
  exact h

theorem Spectrum.atWord {A : Model big} {Y : Memory}
    (hx : Spectrum big (read big X p) A) (hy : Spectrum big (read big Y p) A)
    (ht : t < width big) (hi : i < N) :
    X (offset big p t i) = Y (offset big p t i) := by
  have hm := (index_tower ht).1
  have h := (hx _ hm ⟨i,hi⟩).val.symm.trans (hy _ hm ⟨i,hi⟩).val
  rw [read_at _ _ _ ht,read_at _ _ _ ht] at h
  exact h

/-- No characteristic-polynomial or generated-input condition. -/
theorem calendar_roundtrips (hx : Active big X p) :
    Active big (twoPass big false X) p ∧ Active big (twoPass big true X) p ∧
    ∀ t < width big, ∀ i < N,
    twoPass big true (twoPass big false X) (offset big p t i) = X (offset big p t i) ∧
    twoPass big false (twoPass big true X) (offset big p t i) = X (offset big p t i) := by
  obtain ⟨A,ha⟩ := encoding (active_iff.mp hx)
  obtain ⟨B,hb⟩ := decoding (active_iff.mp hx)
  exact ⟨active_iff.mpr ha.launch.fits,active_iff.mpr hb.launch.fits,
    fun _ ht _ hi => ⟨ha.launch.launch.atWord ha ht hi,hb.launch.launch.atWord hb ht hi⟩⟩

def convolutionMem (big : Bool) (X Y : Memory) :=
  let u := twoPass big false X
  let v := twoPass big false Y
  twoPass big true (kernelWord big true false 0 1 1 1 (fun _ => 0) u v)

theorem calendar_convolution {A B : Model big}
    (hx : Enc big (read big X p) A) (hy : Enc big (read big Y p) B) :
    Enc big (read big (convolutionMem big X Y) p) (negacyclicMul A B) := by
  simp only [convolutionMem,← kernel_eq]
  apply Spectrum.launch
  have h := mul_slots (big := big) (p := p) (k := 1) (sx := 1) (sy := 1) (old := fun _ => 0)
    (x := twoPass big false X) (y := twoPass big false Y)
    (A := fun _ => A) (B := fun _ => B) (C := 0) true false 0 (by decide) (by simp)
    (fun j => by simp only [operand,mul_one,Fin.val_eq_zero,add_zero];exact hx.launch)
    (fun j => by simp only [operand,mul_one,Fin.val_eq_zero,add_zero];exact hy.launch)
  simpa only [updateRef,autoRef,Bool.false_eq_true,ite_true,ite_false,zero_add,
    Fin.sum_univ_one] using h

theorem calendar_auto {A : Model big} (e : ℕ)
    (hx : Enc big (read big X p) A) :
    Enc big (read big (twoPass big true
      (unaryWord big true false e (fun _ => 0) (twoPass big false X))) p) (autoRef big e A) := by
  rw [← unary_eq]
  apply Spectrum.launch
  simpa only [updateRef,Bool.false_eq_true,ite_true,ite_false,zero_add] using
    op_slots (old := fun _ => 0) (C := 0) true false e (by simp) hx.launch

theorem calendar_digits {A : Compact.R calendar} (hx : Enc false (read false X p) A) :
    (∀ d : Fin calendar.tau, Enc false (read false (digitTile 0 30 X) (p*30+d))
      (Compact.dec calendar d A)) ∧
    ∑ d : Fin calendar.tau, (crtWeight calendar d : ZMod calendar.q) • Compact.dec calendar d A = A := by
  refine ⟨fun d => ?_,Compact.reconstruct_flat calendar_algOK A⟩
  have h := hx.digitBatch (w := 30) (f := 0) (d := d) (by decide) d.isLt
  rw [zero_add] at h;exact h

theorem calendar_project {A : Compact.Big calendar} (hx : Enc true (read true X p) A) :
    Enc false (read false (projectTile none 1 X) p) (Practical.down calendar A) ∧
    ∀ d : Fin calendar.tau, Enc false (read false (projectTile (some 0) 30 X) (p*30+d))
      (Compact.dc calendar A d) := by
  refine ⟨hx.downBatch,fun d => ?_⟩
  have h := hx.projectBatch (w := 30) (f := 0) (d := d) (by decide) d.isLt
  rw [zero_add] at h;exact h

end
end AdvancedEncryption.ExpLUT.Practical.PackedRing

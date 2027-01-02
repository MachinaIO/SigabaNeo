import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Windows

/-! # The proposal, scratch planes and result buffer -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled Area

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

variable {s : Shape} {u : Buffers} {B : Bank} {i j n z : ℕ} {t : Modulus}

theorem draw_le (s : Shape) : 8*s.coords ≤ s.drawBytes := by
  apply le_trans _ (v_le s)
  unfold Shape.v
  omega

theorem proposal (h : Setup s .sample u) (le : n ≤ s.coords) :
    Region (u.heap B) 3 0 8 n (u.base 3) := by
  refine h.region (by decide) (Nat.add_zero _).symm rfl (by decide) ?_
  change 0+8*n ≤ s.drawBytes+s.workBytes
  have := draw_le s
  omega

theorem m_coords (s : Shape) : s.m*s.n ≤ s.coords := by
  unfold Shape.coords Shape.dim; rw [Nat.add_mul]; omega

theorem m_stride (s : Shape) : s.m*s.n ≤ s.stride*s.n :=
  (m_coords s).trans (Nat.mul_le_mul_right _
    ((Nat.le_mul_of_pos_left _ s.components_range.1).trans (le_max_right ..)))

theorem limb (h : Setup s .sample u) (hz : z < 4) (le : n ≤ s.stride*s.n) :
    Region (u.heap B) 3 (s.drawBytes+s.left z) 4 n (u.base 3+s.drawBytes+s.left z) := by
  refine h.region (by decide) (Nat.add_assoc ..) (work_align ..) (by decide) ?_
  change s.drawBytes+s.left z+4*n ≤ s.drawBytes+s.workBytes
  have end_ := work_end s hz
  rw [show 4*s.n*s.stride = 4*(s.stride*s.n) by ring] at end_
  omega

theorem lower (h : Setup s .sample u) (le : n ≤ s.stride*s.n) :
    Region (u.heap B) 3 s.drawBytes 4 n (u.base 3+s.drawBytes) := by
  simpa only [Shape.left,Nat.mul_zero,Nat.zero_mul,Nat.add_zero] using
    limb (B:=B) h (z:=0) (by decide) le

theorem upper (h : Setup s .sample u) (le : n ≤ s.stride*s.n) :
    Region (u.heap B) 3 (s.drawBytes+4*(s.stride*s.n)) 4 n
      (u.base 3+s.drawBytes+4*(s.stride*s.n)) := by
  simpa only [Shape.left,Nat.mul_one,Nat.mul_assoc] using limb (B:=B) h (z:=1) (by decide) le

theorem vector (h : Setup s .sample u) :
    Region (u.heap B) 3 s.v 16 s.cells (u.base 3+s.v) := by
  refine h.region (by decide) rfl (by simp [Shape.v]) (by decide) ?_
  change s.v+16*s.cells ≤ s.drawBytes+s.workBytes
  unfold Shape.drawBytes Shape.drawStatus; omega

theorem output (h : Setup s .sample u) :
    Region (u.heap B) 6 0 8 s.coords (u.base 6) := by
  refine h.region (by decide) (Nat.add_zero _).symm rfl (by decide) ?_
  change 0+8*s.coords ≤ 8*s.coords+8; omega

theorem draw_status (h : Setup s .sample u) :
    Region (u.heap B) 3 s.drawStatus 4 1 (u.base 3+s.drawStatus) :=
  h.drawFlagWindow.region h.valid (by decide) (Nat.mul_one _).le

theorem out_status (h : Setup s .sample u) :
    Region (u.heap B) 6 s.outStatus 4 1 (u.base 6+s.outStatus) :=
  h.outFlagWindow.region h.valid (by decide) (Nat.mul_one _).le

end SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample

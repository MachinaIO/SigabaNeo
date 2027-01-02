import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Areas

/-! # Instantiating the windows from the actual allocation sizes -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver.Setup

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled Area

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


variable {m : Role} {s : Shape} {u : Buffers} {i j k z n w l : ℕ}

theorem keyWindow (h : Setup s m u) (align : i%w = 0) (le : i+l ≤ s.keyBytes) :
    Window u ⟨m.keySlot,i⟩ w l :=
  ⟨keySlot _,align,by rw [← h.keySize] at le; exact le⟩

theorem scratchWindow (h : Setup s .sample u) (align : i%w = 0)
    (le : i+l ≤ s.drawBytes+s.workBytes) : Window u ⟨3,i⟩ w l :=
  ⟨show 3 < 9 by decide,align,by rw [h.size]; exact le⟩

theorem rootsWindow (h : Setup s m u) : Window u (Area.roots s m) 8 s.row :=
  h.keyWindow rfl ((Nat.zero_add _).le.trans (row_bytes s))

theorem rowWindow (h : Setup s m u) (hi : i < s.count) (hn : 0 < n) (le : n ≤ s.dim) :
    Window u (row s m i) 8 (extent 8 s.n s.count n) := by
  refine h.keyWindow ?_ ((row_end (m:=m) s hi hn le).trans ?_)
  · rw [row_eq, Nat.mul_assoc 8 i]
    omega
  · unfold Shape.secret Shape.keyBytes Shape.bound; rw [Nat.mul_assoc 8]; omega

theorem tailWindow (h : Setup s .key u) (hi : i < s.count) :
    Window u (tail s i) 8 (extent 8 s.n s.count s.width) := by
  refine h.keyWindow ?_ ((tail_end h.shape hi).trans ?_)
  · simp only [row, row_eq]
    simp only [Nat.mul_assoc]
    omega
  · unfold Shape.secret Shape.keyBytes Shape.bound; rw [Nat.mul_assoc 8]; omega

theorem secretWindow (h : Setup s m u) (hz : z < 2) :
    Window u (secret s m z) 4 (4*s.n*(s.width*s.m)) :=
  h.keyWindow (key_align s z).1 ((secret_end s hz).trans ((gram_le s).trans
    (by unfold Shape.keyBytes; omega)))

theorem gramWindow (h : Setup s m u) (hz : z < 2) :
    Window u (gram s m z) 4 (4*s.n*(s.width*s.width)) :=
  h.keyWindow (key_align s z).2 ((gram_end s hz).trans (by unfold Shape.keyBytes; omega))

theorem tempWindow (h : Setup s .key u) : Window u temp 8 (8*s.n*(s.width*s.m)) := by
  refine ⟨by decide,rfl,?_⟩
  rw [h.size]
  change 0+8*s.n*(s.width*s.m) ≤ 8*(s.m*s.cells)
  unfold Shape.cells
  exact le_of_eq (by ring)

theorem apWindow (h : Setup s .sample u) (hi : i < s.count) :
    Window u (ap s i) 8 (8*s.n) := by
  refine h.scratchWindow ?_ ((ap_end s hi).trans ((v_le s).trans (Nat.le_add_right ..)))
  unfold Shape.ap
  rw [Nat.mul_assoc 8 i]
  omega

theorem leftWindow (h : Setup s .sample u) (hz : z < 2) (le : n ≤ s.stride) :
    Window u (left s z) 4 (4*s.n*n) := by
  refine h.scratchWindow (work_align s z) ?_
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left ((Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _).trans
    (work_end s (hz.trans (by decide)))) _

theorem rightWindow (h : Setup s .sample u) (hz : z < 2) (le : n ≤ s.stride) :
    Window u (right s z) 4 (4*s.n*n) := by
  refine h.scratchWindow (work_align s (2+z)) ?_
  rw [Nat.add_assoc]
  exact Nat.add_le_add_left ((Nat.add_le_add_left (Nat.mul_le_mul_left _ le) _).trans
    (work_end s (by omega : 2+z < 4))) _

theorem liftWindow (h : Setup s .sample u) :
    Window u (left s 0) 8 (8*s.n*(1*s.dim)) := by
  refine h.scratchWindow ?_ ?_
  · have := draw_align s; simp only [Shape.left,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]; omega
  · have le : 2*s.dim ≤ 4*s.stride := by
      have a : s.dim ≤ s.stride :=
        (Nat.le_mul_of_pos_left _ s.components_range.1).trans (le_max_right _ _)
      omega
    have lim := Nat.mul_le_mul_left (4*s.n) le
    rw [show 4*s.n*(2*s.dim) = 8*s.n*(1*s.dim) by ring,
      show 4*s.n*(4*s.stride) = 16*s.stride*s.n by ring] at lim
    have := Area.work s
    simp only [Shape.left,Nat.mul_zero,Nat.zero_mul,Nat.add_zero]; omega

theorem bottomWindow (h : Setup s .sample u) (hz : z < 2) :
    Window u (bottom s z) 4 (4*s.n*(s.width*s.components)) := by
  have hi : s.components*s.dim ≤ s.stride := le_max_right ..
  refine (h.leftWindow hz hi).offset ?_ (by simp only [Nat.mul_assoc]; exact dvd_mul_right ..)
  unfold Shape.dim
  exact le_of_eq (by ring)

theorem keyFlagWindow (h : Setup s .key u) : Window u (keyFlag s) 4 4 := by
  refine h.keyWindow ?_ (by unfold Shape.keyStatus Shape.keyBytes; omega)
  unfold Shape.keyStatus Shape.bound
  rw [row_eq]; omega

theorem drawFlagWindow (h : Setup s .sample u) : Window u (drawFlag s) 4 4 := by
  refine h.scratchWindow ?_ (by unfold Shape.drawBytes; omega)
  unfold Shape.drawStatus Shape.v; omega

theorem outFlagWindow (h : Setup s .sample u) : Window u (outFlag s) 4 4 := by
  refine ⟨show 6 < 9 by decide, ?_, ?_⟩
  · change (8*s.coords)%4 = 0; omega
  · rw [h.size]
    change s.outStatus+4 ≤ s.outStatus+8; omega

theorem coinWindow (h : Setup s m u) : Window u ⟨4,0⟩ 8 (u.size 4) :=
  ⟨by decide,rfl,by rw [h.size]; simp⟩

theorem keyTape (h : Setup s .key u) : Window u ⟨4,0⟩ 8 (8*s.keyWords) :=
  h.coinWindow.trim (by rw [h.size]; exact le_rfl)

theorem whiteTape (h : Setup s .sample u) : Window u ⟨4,0⟩ 8 (8*s.perturbWords) :=
  h.coinWindow.trim (by rw [h.size]; exact Nat.mul_le_mul_left 8 (le_max_left ..))

theorem onlineTape (h : Setup s .sample u) : Window u ⟨4,0⟩ 8 (8*s.onlineWords) :=
  h.coinWindow.trim (by rw [h.size]; exact Nat.mul_le_mul_left 8 (le_max_right ..))

end SigabaNeo.Lattices.GPU.Trapdoor.Driver.Setup

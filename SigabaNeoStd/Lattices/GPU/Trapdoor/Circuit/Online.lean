import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Gadget
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Projection
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Online

namespace SigabaNeo.Lattices.GPU.Trapdoor.NAND.SamplePlan
open SigabaNeo.Fixed SigabaNeo.Fixed.Unsigned SigabaNeo.Hardware
open Driver NatWire
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 1600000

open Store
open Sample (transformL transformR)
variable {s : Shape} {C : Context} {w : ℕ}

def online (u : Buffers) (h : s.Valid) : Kernel u (Sample.online s u) :=
  (Columns.gadgets u h).chain (Ntt.transform (transformR s true s.width s.corrections) u h)
    |>.chain (Matrix.multiply (Sample.correct s) u)
    |>.chain (Ntt.transform (transformL s false s.m s.corrections) u h)
    |>.chain (finish s u)

abbrev device (s : Shape) := pool s .sample
abbrev Image (s : Shape) (C : Context) := Frame (device s) C
abbrev width (s : Shape) := Store.offset (device s) 9
abbrev read (s : Shape) (z : BitVec (width s)) := view (device s) z
abbrev memory (s : Shape) (x : Image s C) := wires (device s) x

def burn (s : Shape) (x : Image s C) :=
  x.share (.constant 0 0) fun y _ ↦
    freeze (device s) ((memory s y).fill 4 0 (8*s.perturbWords) 255)

theorem burn_eq (s : Shape) (x : Image s C) (r : C.Input) :
    read s ((burn s x).bits r) = (read s (x.bits r)).burn s.perturbWords := by
  apply shared _ _ _ _ (fun z ↦ read s z = (read s (x.bits r)).burn s.perturbWords)
  intro D d y _ hy _
  funext k j
  rw [read,view_freeze,Ram.read_fill,memory,read_wires,hy]
  split
  · rfl
  rename_i miss
  have bound : 8*s.perturbWords ≤ (device s).size 4 :=
    Nat.mul_le_mul_left _ (le_max_left ..)
  have h : ¬(k=4 ∧ 0 ≤ j ∧ j < 0+8*s.perturbWords) := by
    rintro ⟨rfl,_,l⟩
    exact miss ⟨by decide,lt_of_lt_of_le (by simpa using l) bound⟩
  simp only [read,Bank.burn,Bank.fill,view,ite_eq_right h,ite_eq_right miss]

def install (s : Shape) (x : Image s C) (t : Word C w) :=
  freeze (device s) (((memory s x).fill 6 s.outStatus 8 0).load t
    (s.sampling.proposals*s.perturbWords) s.onlineWords)

theorem install_eq (s : Shape) (x : Image s C) (t : Word C w) (r : C.Input) :
    read s ((install s x t).bits r) =
      onlineStart s (read s (x.bits r)) (Driver.bytes (t.bits r)) := by
  funext k j
  rw [install,read,view_freeze,Ram.read_load,Ram.read_fill,memory,read_wires]
  split
  · rfl
  rename_i miss
  have bound : 8*s.onlineWords ≤ (device s).size 4 :=
    Nat.mul_le_mul_left _ (le_max_right ..)
  have h : ¬(k=4 ∧ j < 8*s.onlineWords) := by
    rintro ⟨rfl,l⟩
    exact miss ⟨by decide,l.trans_le bound⟩
  simp only [onlineStart,read,Bank.load,Bank.fill,view,ite_eq_right h,ite_eq_right miss,ite_self]

end SigabaNeo.Lattices.GPU.Trapdoor.NAND.SamplePlan

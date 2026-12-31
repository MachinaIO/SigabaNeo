import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ProposalImage
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ProposalColumns

/-!
# The image of a lifted proposal for every supported profile

The forward grid of `propose` in `cuda/mp12.cu` leaves the transformed parts of the
lifted proposal in both residue arrays. The conjugate product reads the first
`136*components` rows of each array as its right operand and the remaining
`w*components` rows as its addend, and the paired inverse grid restores the
`w*components` rows of the product. The words that it leaves are the image limbs of
every stored part of the proposal for both primes, at the component of each physical
cell. With one component the only part is the whole coordinate. With two components
part zero is the low half and part one is the high half.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.ProposalImage
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile Transform
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

noncomputable section

variable {base w : ℕ}

/-- The parts of a lifted proposal for the modulus `q`, one per component. -/
def parts (base q : ℕ) (p : Generated.Coordinates w) :
    Fin (Lifting.components base) → Generated.Coordinates w :=
  fun j => ImageProduct.part base q j.val p

/-- Both inverse buffers after the paired inverse grid: the two limbs of the image of
every stored part at its component of every physical cell. -/
def Images (base : ℕ) (lo hi : Buffer) (M : Mem) (t : Secret w)
    (p : Generated.Coordinates w) : Prop :=
  ∀ (i : Fin (w*1024)) (j : ℕ), j < Lifting.components base →
    lo.initialized M 4 (slot (Lifting.components base) i j)
      (imageLimb mainTable t (ImageProduct.part base 2013265921 j p) (Gates.cellOrder w i)) ∧
    hi.initialized M 4 (slot (Lifting.components base) i j)
      (imageLimb auxTable t (ImageProduct.part base 1811939329 j p) (Gates.cellOrder w i))

theorem Images.of_stored {lo hi : Buffer} {M : Mem} {t : Secret w}
    {p : Generated.Coordinates w}
    (a : Stored lo M mainTable t (parts base 2013265921 p))
    (d : Stored hi M auxTable t (parts base 1811939329 p)) : Images base lo hi M t p :=
  fun i j hj => ⟨a i ⟨j,hj⟩,d i ⟨j,hj⟩⟩

/-- Component zero of every cell holds both limbs of the image of the first stored
vector. -/
theorem Images.low {lo hi : Buffer} {M : Mem} {t : Secret w} {p : Generated.Coordinates w}
    (h : Images base lo hi M t p) (i : Fin (w*1024)) :
    lo.initialized M 4 (slot (Lifting.components base) i 0)
      (imageLimb mainTable t (Lifting.storedLow base 2013265921 p) (Gates.cellOrder w i)) ∧
    hi.initialized M 4 (slot (Lifting.components base) i 0)
      (imageLimb auxTable t (Lifting.storedLow base 1811939329 p) (Gates.cellOrder w i)) := by
  have e := h i 0 (ImageProduct.components_pos base)
  rwa [ImageProduct.part_zero,ImageProduct.part_zero] at e

/-- Component one of every cell of a split profile holds both limbs of the image of
the second stored vector. -/
theorem Images.high {lo hi : Buffer} {M : Mem} {t : Secret w} {p : Generated.Coordinates w}
    (h : Images base lo hi M t p) (split : ¬Lifting.components base = 1) (i : Fin (w*1024)) :
    lo.initialized M 4 (slot (Lifting.components base) i 1)
      (imageLimb mainTable t (Lifting.storedHigh base 2013265921 p) (Gates.cellOrder w i)) ∧
    hi.initialized M 4 (slot (Lifting.components base) i 1)
      (imageLimb auxTable t (Lifting.storedHigh base 1811939329 p) (Gates.cellOrder w i)) := by
  have e := h i 1 (by have := ImageProduct.components_pos base; omega)
  rwa [ImageProduct.part_one,ImageProduct.part_one] at e

/-- The word of a component of a physical cell, in the row-major form of the
transform rows. -/
theorem slot_eq (c : ℕ) (i : Fin (w*1024)) (j : ℕ) :
    slot c i j = ((i.val/1024)*c+j)*1024+i.val%1024 := rfl

/-- The conjugate product on the transformed columns of a lifted proposal, with its
lower block as the addend, and then the paired inverse grid on the product, store
both limbs of the image of every stored part. Both launches are the actual PTX
kernels, and the operands are the rows that the forward grid left. -/
theorem columns (b : Product.Batch w 136 (Lifting.components base) 2) (h : b.Ready)
    (op : b.op = .conjugate) (opR : b.opR = .direct) (acc : b.acc = true)
    {t : Secret w} {p : Generated.Coordinates w} {lo hi : Buffer} {M : Mem}
    (hT₀ : SecretWords (b.left.buf 0) b.job.prog.init mainTable t)
    (hT₁ : SecretWords (b.left.buf 1) b.job.prog.init auxTable t)
    (colLo : ImageProduct.Columns base w lo M mainTable p)
    (colHi : ImageProduct.Columns base w hi M auxTable p)
    (topLo : lo.Feeds M (b.right.buf 0) b.job.prog.init 4
      (136*Lifting.components base*1024) 0 0)
    (topHi : hi.Feeds M (b.right.buf 1) b.job.prog.init 4
      (136*Lifting.components base*1024) 0 0)
    (bottomLo : lo.Feeds M (b.add.buf 0) b.job.prog.init 4
      (w*Lifting.components base*1024) (136*Lifting.components base*1024) 0)
    (bottomHi : hi.Feeds M (b.add.buf 1) b.job.prog.init 4
      (w*Lifting.components base*1024) (136*Lifting.components base*1024) 0) :
    Maximum.Executes b.job.prog b.job.visible (fun z =>
      ∀ n : Ntt.Pair (w*Lifting.components base), n.Ready false →
      (b.dst.buf 0).Feeds z.mem n.lo.src (n.start false) 4
        (w*Lifting.components base*1024) 0 0 →
      (b.dst.buf 1).Feeds z.mem n.hi.src (n.start false) 4
        (w*Lifting.components base*1024) 0 0 →
      ∃ s, Result (Ntt.machine (w*Lifting.components base) 2 n.packed n.heap false) s ∧
        Images base n.lo.dst n.hi.dst s.mem t p) :=
  (image b h op opR acc (parts base 2013265921 p) (parts base 1811939329 p) hT₀ hT₁
    (fun u j k => colLo.top topLo u j k) (fun u j k => colHi.top topHi u j k)
    (fun i j k => colLo.bottom bottomLo i j k)
    (fun i j k => colHi.bottom bottomHi i j k)).map fun _ out n ready feedLo feedHi => by
      obtain ⟨s,run,a,d⟩ := out n ready feedLo feedHi
      exact ⟨s,run,Images.of_stored a d⟩

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.ProposalImage

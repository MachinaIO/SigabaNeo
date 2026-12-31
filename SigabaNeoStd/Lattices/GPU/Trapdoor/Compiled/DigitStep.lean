import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DigitInputs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.PlaneState

/-!
# The digit launches on the planes of a generated key

`init_digits_kernel` receives the proposal image that norm_v wrote and
leaves the digit planes of round zero. Each advance launch turns the planes
of round `k` into those of round `k+1`. Both results are stated for the
planes of `Refill.planes`, and neither mentions a circuit register. The
bound on the image follows from the generated key and the proposal bound.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery WorkLayout

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile Transform
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

noncomputable section

variable {base w : ℕ} {src draw work : Buffer} {M : Mem} {heap : List Alloc}
  {pub : Public w} {t : Secret w} {p : Generated.Coordinates w}

/-- init_digits_kernel on the image that norm_v wrote leaves the digit
planes of round zero. -/
theorem Init.step (gen : Generated base pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S base)
    (admit : (Init.launch w draw work heap).Admits (Init.kernel base w))
    (source : draw.Fits heap (16*(imageIndex w+(w*1024)))) (target : work.Fits heap (4*(2*pitch base w)))
    (aligned : draw.addr % 16 = 0) (apart : draw.slot ≠ work.slot)
    (written : ∀ i : Fin (w*1024),
      Sum.available src M (imageIndex w+i.val) (Sum.Refill.image t p (Gates.cellOrder w i)))
    (feed : src.Feeds M draw (Init.machine base w draw work heap).init 8
      (2*(w*1024)) (2*imageIndex w) (2*imageIndex w)) :
    ∃ z, Result (Init.machine base w draw work heap) z ∧
      Represents base work z.mem (Sum.Refill.planes base t p 0)
        (Gates.vectorBits 264 (Planes.unpack (Sum.Refill.planes base t p 0))) := by
  obtain ⟨f,input,eq⟩ := Init.received gen.digits admit source target aligned apart written feed
  exact Init.physical input eq (Lifting.image_bound gen hp)

/-- An advance launch on the products with the planes of round `k` leaves
the digit planes of round `k+1`. -/
theorem Advance.step (gen : Generated base pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S base)
    {f : Advance.Products} (input : Advance.Input base w work heap f) {k : ℕ}
    (products : f.ofGram t (Sum.Refill.planes base t p k)) :
    ∃ z, Result (Advance.machine base w work heap) z ∧
      Represents base work z.mem (Sum.Refill.planes base t p (k+1))
        (Gates.vectorBits 264 (Planes.unpack (Sum.Refill.planes base t p (k+1)))) :=
  Advance.physical gen input products (Lifting.image_bound gen hp)

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits

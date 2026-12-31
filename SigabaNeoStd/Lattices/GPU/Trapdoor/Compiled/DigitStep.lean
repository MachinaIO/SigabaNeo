import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DigitInputs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillModel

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

open Recovery

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile Transform
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

noncomputable section

variable {src draw work : Buffer} {M : Mem} {heap : List Alloc}
  {pub : Public 31} {t : Secret 31} {p : Generated.Coordinates 31}

/-- init_digits_kernel on the image that norm_v wrote leaves the digit
planes of round zero. -/
theorem Init.step (gen : Generated 2 pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S 2)
    (admit : (Init.launch draw work heap).Admits init_digits_kernel)
    (source : draw.Fits heap (16*(85760+31744))) (target : work.Fits heap (4*698368))
    (aligned : draw.addr % 16 = 0) (apart : draw.slot ≠ work.slot)
    (written : ∀ i : Fin (31*1024),
      Sum.available src M (85760+i.val) (Sum.Refill.image t p (Gates.cellOrder 31 i)))
    (feed : src.Feeds M draw (Init.machine draw work heap).init 8
      (2*31744) (2*85760) (2*85760)) :
    ∃ d, decodeEntry init_digitsArt = some d ∧ ∃ z, Result ((Init.launch draw work heap).prog d) z ∧
      Represents work z.mem (Sum.Refill.planes 2 t p 0)
        (Gates.vectorBits 264 (Planes.unpack (Sum.Refill.planes 2 t p 0))) := by
  obtain ⟨f,input,eq⟩ := Init.received admit source target aligned apart written feed
  exact Init.physical rfl input eq (Lifting.image_bound gen hp)

/-- An advance launch on the products with the planes of round `k` leaves
the digit planes of round `k+1`. -/
theorem Advance.step (gen : Generated 2 pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S 2)
    {f : Advance.Products} (input : Advance.Input work heap f) {k : ℕ}
    (products : f.ofGram t (Sum.Refill.planes 2 t p k)) :
    ∃ d, decodeEntry advanceArt = some d ∧ ∃ z, Result ((Advance.launch work heap).prog d) z ∧
      Represents work z.mem (Sum.Refill.planes 2 t p (k+1))
        (Gates.vectorBits 264 (Planes.unpack (Sum.Refill.planes 2 t p (k+1)))) :=
  Advance.physical rfl gen input products (Lifting.image_bound gen hp)

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits

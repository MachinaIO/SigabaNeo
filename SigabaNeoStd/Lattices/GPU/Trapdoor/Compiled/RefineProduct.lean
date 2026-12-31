import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.PlaneForward
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.PlaneProduct
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DigitStep
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixWords

/-!
# One refinement round of the digit planes

The digit planes of round `j` pass through four launches: the forward
transform grid, the product with the two cached Gram matrices, the inverse
transform grid and `advance_kernel`. Each continuation is quantified over
the admissible placements of the next launch and consumes only the words
that the preceding launch stored. The last launch leaves the digit planes
of round `j+1`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.RefineProduct
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile Transform
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

noncomputable section

/-- `advance_kernel`, placed on the two limbs that the inverse grid stored,
leaves the digit planes of the next round. -/
def Next (lo hi : Buffer) (M : Mem) (post : Buffer → Mem → Prop) :=
  ∀ (work : Buffer) (heap : List Alloc),
    (Digits.Advance.launch work heap).Admits advance_kernel →
    work.Fits heap (4*1396736) →
    lo.Feeds M work (Digits.Advance.machine work heap).init 4 349184 0 698368 →
    hi.Feeds M work (Digits.Advance.machine work heap).init 4 349184 0 1047552 →
    ∃ d, decodeEntry advanceArt = some d ∧
      ∃ z, Result ((Digits.Advance.launch work heap).prog d) z ∧
        post work z.mem

/-- The inverse transform grid on the destination of the product. -/
def Inverse (lo hi : Buffer) (M : Mem) (post : Buffer → Mem → Prop) :=
  ∀ n : Ntt.Pair 341, n.Ready false →
    lo.Feeds M n.lo.src (n.start false) 4 (341*1024) 0 0 →
    hi.Feeds M n.hi.src (n.start false) 4 (341*1024) 0 0 →
    ∃ s, Result (Ntt.machine 341 2 n.packed n.heap false) s ∧
      Next n.lo.dst n.hi.dst s.mem post

/-- The product of the cached Gram matrices and the transformed planes. -/
def Multiply (t : Secret 31) (lo hi : Buffer) (M : Mem) (post : Buffer → Mem → Prop) :=
  ∀ b : Product.Batch 31 31 11 2, b.Ready → b.op = .direct → b.opR = .direct →
    b.acc = false →
    MatrixWords (b.left.buf 0) b.job.prog.init (gramSlot t) →
    MatrixWords (b.left.buf 1) b.job.prog.init (auxiliary t) →
    lo.Feeds M (b.right.buf 0) b.job.prog.init 4 (341*1024) 0 0 →
    hi.Feeds M (b.right.buf 1) b.job.prog.init 4 (341*1024) 0 0 →
    Maximum.Executes b.job.prog b.job.visible
      (fun z => Inverse (b.dst.buf 0) (b.dst.buf 1) z.mem post)

/-- The two transformed limbs, read from the digit buffer. -/
def Forward (t : Secret 31) (src : Buffer) (M : Mem) (post : Buffer → Mem → Prop) :=
  ∀ f : Ntt.Pair (31*11), f.Ready true →
    src.Feeds M f.lo.src (f.start true) 4 (31*11*1024) 0 0 →
    src.Feeds M f.hi.src (f.start true) 4 (31*11*1024) 349184 0 →
    ∃ s, Result (Ntt.machine (31*11) 2 f.packed f.heap true) s ∧
      Multiply t f.lo.dst f.hi.dst s.mem post

variable {pub : Public 31} {t : Secret 31} {p : Generated.Coordinates 31}
  {src : Buffer} {M : Mem} {bits : BitVec (264*(31*1024))}

/-- One round of the refinement on the stored digit planes. The forward grid
runs on the buffer of the digit kernels, and every later launch receives only
the words of its predecessor and the two initialized Gram caches. -/
theorem round (gen : Generated 2 pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S 2) {j : ℕ}
    (ha : Digits.Represents src M (Sum.Refill.planes 2 t p j) bits)
    {post : Buffer → Mem → Prop}
    (consume : ∀ (work : Buffer) (N : Mem) {digits}, Digits.Represents work N
      (Sum.Refill.planes 2 t p (j+1)) digits → post work N) :
    Forward t src M post := by
  intro f ready main aux
  obtain ⟨s,run,rows⟩ := Plane.forward rfl ha ready main aux
  refine ⟨s,run,?_⟩
  intro b ok op opR acc gram₀ gram₁ link₀ link₁
  have inside (i : Fin 31) (l : Fin 11) (k : Fin 1024) :
      (i.val*11+l.val)*1024+k.val < 341*1024 := by omega
  refine (PlaneProduct.planes b ok op opR acc gram₀ gram₁
    (fun i l k => link₀.atZero (inside i l k) (rows i l k).1)
    (fun i l k => link₁.atZero (inside i l k) (rows i l k).2)).map ?_
  intro z inverse n start feed₀ feed₁
  obtain ⟨y,back,out⟩ := inverse n start feed₀ feed₁
  refine ⟨y,back,?_⟩
  intro work heap admit fits feedLo feedHi
  obtain ⟨g,input,products⟩ := PlaneProduct.advance out admit fits feedLo feedHi
  obtain ⟨d,dec,u,done,planes⟩ := Digits.Advance.step gen hp input products
  exact ⟨d,dec,u,done,consume work u.mem planes⟩

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.RefineProduct

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetRows

/-!
# Output loop addresses of the binary gadget sampler

The loop pointers address row b+3. Its first three stores use negative
displacements for rows b, b+1 and b+2. The initial branch skips the
fourth row of the preceding group.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Post
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Entry (Params Id coeff degree Active)
variable {p : Params} {t : Id p} {i n : ℕ}

/-- Start of the residue array in the work buffer, in 32-bit words. -/
def first := 698368

def residue (t : Id p) (i : ℕ) := first+coeff t+1024*i

def span := 4*(first+1024*Row.count)

def pointers (t : Id p) (b : ℕ) : SymRegs :=
  [(4523,addPtr p.draw.addr (8*Row.word t (b+3))),
   (4527,addPtr p.work.addr (4*residue t (b+3))),
   (4528,addPtr p.out.addr (8*Row.word t (b+3))),
   (4529,u b)]

theorem fits (a : Active t) (hi : i < Row.count) (hn : span ≤ n) :
    4*residue t i+4 ≤ n := by
  unfold Active degree at a
  unfold residue
  unfold span at hn
  omega

theorem unique {s : Id p} {a b : ℕ} {l : Loc} (hs : Active s) (ht : Active t)
    (fs : p.work.field 4 (residue s a) l)
    (ft : p.work.field 4 (residue t b) l) : coeff s = coeff t ∧ a = b := by
  have e := Buffer.unique fs ft
  unfold Active degree at hs ht
  unfold residue at e
  omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Post

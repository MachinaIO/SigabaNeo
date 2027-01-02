import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolvePack
import SigabaNeoStd.GPU.PTX.Block.Complete

/-! # Argument registers before the scalar device call -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient

set_option maxRecDepth 32000
set_option maxHeartbeats 7100000

variable {n m : ℕ} {a : Site} {t : Threads n m} {P : Machine (Threads n m)}
  {x y q i j k l : ℕ} {M N : Mem} {s z : Thread} {R W : Loc → Prop}

set_option exponentiation.threshold 1024


variable {r v w b f d k i₀ : ℕ}

def white (d k b f : ℕ) : Test := ⟨d,1,1,k,b,f⟩

def whiteSource (d k b f val r v w : ℕ) :=
  point 229 [(87,val),(86,b),(88,f),(205,d),(68,1),(60,2^k),(216,r),(217,v),(218,w)]

def gadgetSource (c : Test) (val r v w : ℕ) :=
  point 867 [(520,val),(519,c.bucket),(518,c.high),(547,Mac.chunk c.distance 0),
    (551,Mac.chunk c.distance 1),(563,Mac.chunk c.distance 2),(733,Mac.chunk c.left 0),
    (731,Mac.chunk c.left 1),(730,Mac.chunk c.right 0),(728,Mac.chunk c.right 1),
    (734,2^c.logWidth),(739,r),(741,v),(743,w)]

theorem unpackWhite (u : Ready .white P t) (hd : d < 2^64) :
    Preserves P t 219 blank blank M N (whiteSource d k b f i₀ r v w)
      ((white d k b f).entry .white r v w) := by
  have low : Mac.chunk d 0 = d := by unfold Mac.chunk; omega
  have mid : Mac.chunk d 1 = 0 := by unfold Mac.chunk; omega
  have top : Mac.chunk d 2 = 0 := by unfold Mac.chunk; omega
  change Preserves P t 219 blank blank M N _ (point 259 ((white d k b f).src .white r v w))
  simp only [Test.src,white,low,mid,top]
  refine protectedPath (path:=.read (.block 30 [] .stop) .stop) u.code (fun _ => Iff.rfl) ?_
  intro saved
  exact path%[rfl,rfl,rfl,kept% 96]

theorem unpackGadget (u : Ready .gadget P t) (c : Test) :
    Preserves P t 744 blank blank M N (gadgetSource c i₀ r v w)
      (point 881 (c.src .gadget r v w)) := by
  refine protectedPath (path:=.read (.block 14 [] .stop) .stop) u.code (fun _ => Iff.rfl) ?_
  intro saved
  exact path%[rfl,rfl,rfl,kept% 96]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve

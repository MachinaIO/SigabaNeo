import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformData
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformReport

/-!
# Registers and operands of four consecutive windows
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open KeyLayout
open Maximum SigabaNeo.Lattices.Trapdoor.MP12.Stream

variable {w : ℕ} {key coins : Buffer} {f : Tape} {heap : List Alloc} {i : ℕ} {T : Type}
  {P : Machine T} {t : T}

def pubRegs (key coins : Buffer) (i : ℕ) : SymRegs :=
  [(6,u key.addr),(5,u coins.addr),(11,u i),(24,addPtr key.addr (4*(16400+i)))]

def secRegs (w : ℕ) (key coins : Buffer) (i : ℕ) : SymRegs :=
  [(6,u key.addr),(5,u coins.addr),(11,u (139264+i)),
    (18,addPtr coins.addr (8*(696320+3*i))),(21,addPtr key.addr (4*(secretLo w+i)))]

def pubWindow (key coins : Buffer) (i j ptr : ℕ) : SymRegs :=
  (ptr,addPtr coins.addr (8*(5*(i+j))))::pubRegs key coins i

def secWindow (w : ℕ) (key coins : Buffer) (i j ptr : ℕ) : SymRegs :=
  (ptr,addPtr coins.addr (8*(3*(i+j))))::
    (ptr+1,addPtr coins.addr (8*(696320+3*(i+j))))::secRegs w key coins i

abbrev Runs (w : ℕ) (P : Machine T) (t : T) (key : Buffer) (f : Tape) :=
  Arrives P t (status w key) key.outside P.init (key.image 4 (values w f))

abbrev Steps (w : ℕ) (P : Machine T) (t : T) (key : Buffer) (f : Tape) :=
  Jump P t key.outside P.init (key.image 4 (values w f))

theorem testMain (x : Coin) :
    (if (coin x).toNat < (18446744072537383453 : UInt64).toNat then (1 : UInt64) else 0) =
      flag 2013265921 x false := publicTest x

theorem testShort (x : Coin) :
    (if coin x = 18446744073709551615 then (0 : UInt64) else 1) = flag 5 x false := by
  simp only [secretTest,flag,ite_not,Bool.false_eq_true,↓reduceIte]

theorem testLast (x : Coin) :
    (if coin x = 18446744073709551615 then (1 : UInt64) else 0) = flag 5 x true := by
  simp only [secretTest,flag,ite_not,↓reduceIte]

theorem Ready.mainWord (h : Ready w P t key coins f) {j : ℕ} (hi : i < 139264)
    (hj : j < 5) :
    Load (P.env t) key.outside P.init (.sp .global) 8
      (off (addPtr coins.addr (8*(5*i))) (8*j)).toNat
      (coin (Tape.window f (5*i) 5 ⟨j,hj⟩)).toNat :=
  h.read hj (by have := offsets w; omega) (by omega)

theorem Ready.smallWord (h : Ready w P t key coins f) {j a d : ℕ} (hi : i < shortCount w)
    (hj : j < 3) (he : a+d = 8*(696320+3*i+j)) :
    Load (P.env t) key.outside P.init (.sp .global) 8
      (off (addPtr coins.addr a) d).toNat
      (coin (Tape.window f (696320+3*i) 3 ⟨j,hj⟩)).toNat :=
  h.read hj (by have := offsets w; omega) he

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform

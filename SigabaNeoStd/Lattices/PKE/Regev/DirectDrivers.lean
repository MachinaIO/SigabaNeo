import SigabaNeoStd.Lattices.PKE.Regev.DirectPhases
import SigabaNeoStd.Circuit.Direct.Parser

/-! Physical NAND drivers for KeyGen and Enc. Each terminal stage first
separates the fixed suffix of one-bit samples from the variable-length
framed prefix. The two blocks share the public matrix representation. -/
namespace SigabaNeo.Lattices.PKE.Regev
open SigabaNeo.Circuit SigabaNeo.Circuit.Direct Direct.Block
open Regev.Math (dim width rows noise)
set_option autoImplicit false

/-- Read at most n bits, then pad with zeros even if other ports follow. -/
def window (offset n : Nat) := wires (append n (pins offset) (literal 0))

/-- A short oracle reply is padded before reversing each w-bit word. -/
def replyWords (n w : Nat) :=
  seq (unframe n) (seq (window 0 n) (reverseWords w))

def encTerminal (flip : Bool) (k : Nat) : Driver :=
  let m := rows k
  let d := dim k
  let w := width k
  let p := k+m*w
  let size := d*w+w
  terminal (2*size+1) fun n =>
    let len := n-3*m
    let input := seq (window 0 len) (unframe len)
    let pub := via (fun i => .input (2*k+2+2*(k+i))) (reverseWords w)
    let mu := wire (2*k+2*p+3)
    let a := seq (window len len) (replyWords len w)
    let args := seq input (pair (m*d*w) a
      (seq (window 0 len) (pair (m*w) pub mu)))
    let off := m*d*w + m*w + 1
    let data := pair off args (suffix flip m n)
    let u := via (append (m*d*w) (pins 0) (pins off)) (tMatVec m d w)
    let v := via (append (m*w) (pins (m*d*w)) (append m (pins off) (pins (off-1)))) (maskDot m w)
    seq data (seq (pair (d*w) u v) (seq (reverseWords w) (frame size)))

def keyTerminal (flip : Bool) (k : Nat) : Driver :=
  let m := rows k
  let d := dim k
  let w := width k
  let p := k+m*w
  let s := d*w
  let e := m*(noise k + noise k)
  let size := 2*p+2*s+2
  terminal size fun n =>
    let len := n-3*(s+e)
    let input := seq (window 0 len) (seq (unframe len) (window len len))
    let seed := suffix flip k (3*k)
    let a := seq (window (3*k) (len-3*k)) (replyWords (len-3*k) w)
    let fixed := seq (suffix flip (s+e) n)
      (pair s (reverseWords w) (seq (wire s) (cbd m w (noise k))))
    let data := pair (k+m*d*w) (seq input (pair k seed a)) fixed
    let b := seq (wire k) (seq (matVec m d w) (reverseWords w))
    let pk := seq (pair k (wire 0) b) (frame p)
    let sk := seq (wire (k+m*d*w)) (seq (reverseWords w) (frame s))
    seq data (pair (2*p+1) pk sk)

def encDriver (flip : Bool) (k : Nat) := encPhases k (encTerminal flip k)
def keyDriver (flip : Bool) (k : Nat) := keyPhases flip k (keyTerminal flip k)

end SigabaNeo.Lattices.PKE.Regev

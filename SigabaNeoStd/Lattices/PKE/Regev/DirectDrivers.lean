import SigabaNeoStd.Lattices.PKE.Regev.DirectPhases
import SigabaNeoStd.Circuit.Direct.Parser

/-! Physical NAND drivers for KeyGen and Enc. Each terminal stage first
separates the fixed suffix of one-bit samples from the variable-length
framed prefix. The two blocks share the public matrix representation. -/
namespace SigabaNeo.Lattices.PKE.Regev
open SigabaNeo.Circuit SigabaNeo.Circuit.Direct Direct.Block
open Regev.Math (dim width rows noise)
set_option autoImplicit false

/-- A short oracle reply is padded before reversing each w-bit word. -/
def replyWords (n w : Nat) :=
  seq (unframe n) (seq (window 0 n) (reverseWords w))

def encData (flip : Bool) (k m d w n : Nat) :=
  let p := k+m*w
  let len := n-3*m
  let input := seq (window 0 len) (unframe len)
  let pub := via (fun i => .input (2*k+2+2*(k+i))) (reverseWords w)
  let mu := wire (2*k+2*p+3)
  let a := seq (window len len) (replyWords len w)
  let args := seq input (pair (m*d*w) a
    (seq (window 0 len) (pair (m*w) pub mu)))
  let off := m*d*w + m*w + 1
  pair off args (suffix flip m n)

def encResult (m d w : Nat) :=
  let off := m*d*w + m*w + 1
  let u := via (append (m*d*w) (pins 0) (pins off)) (tMatVec m d w)
  let v := via (append (m*w) (pins (m*d*w)) (append m (pins off) (pins (off-1)))) (maskDot m w)
  seq (pair (d*w) u v) (reverseWords w)

def encTerminal (flip : Bool) (k : Nat) : Driver :=
  let m := rows k
  let d := dim k
  let w := width k
  let size := d*w+w
  terminal (2*size+1) fun n =>
    seq (encData flip k m d w n) (seq (encResult m d w) (frame size))

def keyData (flip : Bool) (k m d w eta n : Nat) :=
  let s := d*w
  let e := m*(eta+eta)
  let len := n-3*(s+e)
  let input := seq (window 0 len) (seq (unframe len) (window len len))
  let seed := suffix flip k (3*k)
  let a := seq (window (3*k) (len-3*k)) (replyWords (len-3*k) w)
  let fixed := seq (suffix flip (s+e) n)
    (pair s (reverseWords w) (seq (wire s) (cbd m w eta)))
  pair (k+m*d*w) (seq input (pair k seed a)) fixed

def keyResult (k m d w : Nat) :=
  let p := k+m*w
  let s := d*w
  let b := seq (wire k) (seq (matVec m d w) (reverseWords w))
  let pk := seq (pair k (wire 0) b) (frame p)
  let sk := seq (wire (k+m*d*w)) (seq (reverseWords w) (frame s))
  pair (2*p+1) pk sk

def keyTerminal (flip : Bool) (k : Nat) : Driver :=
  let m := rows k
  let d := dim k
  let w := width k
  let size := 2*(k+m*w)+2*(d*w)+2
  terminal size fun n => seq (keyData flip k m d w (noise k) n) (keyResult k m d w)

def encDriver (flip : Bool) (k : Nat) := encPhases k (encTerminal flip k)
def keyDriver (flip : Bool) (k : Nat) := keyPhases flip k (keyTerminal flip k)

end SigabaNeo.Lattices.PKE.Regev

import ExpLUT.InitRingOps
import ExpLUT.InitRingAnalyze

/-! Reference computation on syntax, using byte offsets from the dense
ring table and structure definitions. No dependence on a decoded body. -/

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

namespace Layout

def poly (l : Nat) := 256*l
def index (t j : Nat) := 128*t+8*j
def modulus (t : Nat) := 8*t
def psi (l t j : Nat) := 16*l+512*t+16*j
def invN (l t : Nat) := 16*l+1024*l+16*t
def inv (l d t : Nat) := 16*l+1056*l+16*(2*l*d+t)
def reciprocal (l t : Nat) := 16*l+16*(67*l+10*l*l)+8*t
def rest (l t : Nat) := reciprocal l t+16*l
def p (l : Nat) := 48*l+16*(67*l+10*l*l)+632
def gadget (l k : Nat) := p l+(2+k)*poly l
def trap (l i k j : Nat) := (3*l*i+k)*128+8*j

end Layout

namespace Codegen
open Layout

def cfg (u : Nat) := T.cell .cfg u
def q (t : Nat) := cfg (modulus t)
def mulL (x y : T) := T.op (.mulLo 64) [x,y]
def mulH (x y : T) := T.op (.mulHi 64 false) [x,y]
def plus (x y : T) := T.op (.add 64) [x,y]
def minus (x y : T) := T.op (.sub 64) [x,y]
def lt (x y : T) := T.op (.setp .lt 64 false) [x,y]
def sel (x y b : T) := T.op .selp [x,y,b]
def shr (x : T) (n : Nat) := T.op (.shr 64 false) [x,.lit n]
def rem (x y : T) := T.op (.rem 64 false) [x,y]
def red (x m : T) := minus x (sel (.lit 0) m (lt x m))
def sum (x y m : T) := red (plus y x) m
def diff (x y m : T) := red (minus (plus x m) y) m
def shoup (x w f m : T) := red (minus (mulL x w) (mulL (mulH x f) m)) m
def times (x : T) (u : Nat) (m : T) := shoup x (cfg u) (cfg (u+8)) m
def factor (w m v r : T) :=
  let x := mulL r w
  let h := mulH x v
  plus (plus h (mulL v w)) (sel (.lit 1) (.lit 0) (.op (.setp .ge 64 false) [minus x (mulL h m),m]))
def point (l t : Nat) (x y : T) :=
  let f := factor y (q t) (cfg (reciprocal l t)) (cfg (rest l t))
  red (shoup x y f (q t)) (q t)
def drop (l d t : Nat) (x r : T) :=
  let v := diff x (rem r (q t)) (q t)
  let z := sel (rem (q d) (q t)) (.lit 0) (lt (shr (q d) 1) r)
  times (red (plus v z) (q t)) (inv l d t) (q t)

def bit (x : T) (j : Nat) :=
  T.op (.and 64) [if j = 0 then x else shr x j,.lit 1]
def remaining (x m : T) : Nat → T
  | 0 => red (shr x 63) m
  | n+1 => red (.op (.bfi 64) [remaining x m n, bit x (62-n),.lit 1,.lit 63]) m
def signed (v m : T) :=
  let x := T.op (.max 64 true) [v,.op (.neg 64) [v]]
  let r := remaining x m 63
  let test := T.op (.and 1) [.op (.setp .lt 64 true) [v,.lit 0],.op (.setp .ne 64 true) [r,.lit 0]]
  sel (minus m r) r test

def ops (l : Nat) : Ops T where
  zero := .lit 0
  plus t x y := sum x y (q t)
  minus t x y := diff x y (q t)
  point := point l
  twist t j x := times x (psi l t j) (q t)
  scale t x := times x (invN l t) (q t)
  drop := drop l

def load (b : Bank) (u : Nat) : Poly T := memo 0 fun t => memo 0 fun j => T.cell b (u+index t j)

def data (l : Nat) : SetupData T where
  anchor i := load .pk (i*poly l)
  left i := load .fourth (i*poly l)
  trap i k := memo 0 fun t => memo 16 fun j => signed (.cell .third (Layout.trap l i k j)) (q t)
  gadget k := load .cfg (Layout.gadget l k)
  p := load .cfg (Layout.p l)

end Codegen

def flatten (n : Nat) (v : Poly T) : List T :=
  (List.range (16*n)).map (fun j => v (j/16) (j%16))

def reference (a : Mode) (i : Nat) : List T :=
  flatten (2*a.L) ((Codegen.data a.L).setup (Codegen.ops a.L) a.L a.rows i)

def actualTerms (c : Context) (cs : Verify.Body) : List T :=
  let g := graph c cs
  let base := c.a.destinationPort.off + c.i*c.a.stride
  (List.range (32*c.a.L)).map fun j => g.word c.dest (base+8*j)

def setupCheck (wide : Bool) (cs : Verify.Body) :=
  let a : Mode := ⟨.setup,wide⟩
  (List.range a.n).all fun i => Ring.compare (actualTerms (variant a i 0) cs) (reference a i)

end ExpLUT.InitPTX.Ring

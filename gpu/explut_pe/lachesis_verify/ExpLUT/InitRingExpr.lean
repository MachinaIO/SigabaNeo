import ExpLUT.InitRingReference
import ExpLUT.Aut

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

/-- Whole polynomials. Arguments n specify the active tower count. -/
inductive Expr where
  | repack (x : Expr)
  | zero
  | load (b : Bank) (u : Nat)
  | add (x y : Expr)
  | sub (x y : Expr)
  | mul (x y : Expr)
  | aut (k : Nat) (x : Expr)
  | digit (d : Nat) (x : Expr)
  | project (d : Nat) (x : Expr)
  | move (side shift : Nat) (x : Expr)
  | pad (x : Expr)

structure Extra (α : Type) where
  ring : Ops α
  source : Bank → Nat → Poly α
  extract : Nat → Nat → Nat → α → α
  weight : Nat → Nat → α → α
  repack : α → α
  move : Nat → Nat → Nat → Nat → α → α

def layer (n : Nat) (f : Nat → Nat → α) : Poly α :=
  memo n fun t => memo 16 (f t)

def Ops.aut (a : Ops α) (t k : Nat) (x : Vec α) :=
  let u := a.forward t x
  a.inverse t (memo 16 fun i => u (sourceSlot i 16 k))

def Expr.eval (a : Extra α) (l : Nat) : Nat → Expr → Poly α
  | n,.repack x =>
    let v := eval a l n x
    layer n fun t j => a.repack (v t j)
  | _,.zero => layer 0 fun _ _ => a.ring.zero
  | _,.load b u => a.source b u
  | n,.add x y =>
    let u := eval a l n x
    let v := eval a l n y
    layer n fun t j => a.ring.plus t (u t j) (v t j)
  | n,.sub x y =>
    let u := eval a l n x
    let v := eval a l n y
    layer n fun t j => a.ring.minus t (u t j) (v t j)
  | n,.mul x y =>
    let u := eval a l n x
    let v := eval a l n y
    memo n fun t => a.ring.mul t (u t) (v t)
  | n,.aut k x =>
    let u := eval a l n x
    memo n fun t => a.ring.aut t k (u t)
  | n,.digit d x =>
    let v := eval a l l x
    layer n fun t j => if t < l then a.extract (d/3) (d%3) t (v (d/3) j) else a.ring.zero
  | _,.project d x =>
    let v := eval a l (2*l) x
    a.ring.down l (layer (2*l) fun t j => a.weight d t (v t j))
  | n,.move side shift x =>
    let v := eval a l n x
    layer n fun t j =>
      let i := (16+j-shift)%16
      a.move side shift i t (v t i)
  | n,.pad x =>
    let v := eval a l l x
    layer n fun t j => if t < l then v t j else a.ring.zero

def Layout.weight (l d t : Nat) := 16*l+1056*l+16*(4*l*l+2*l*d+t)

namespace Codegen

def sar (x : T) (n : Nat) := T.op (.shr 64 true) [x,.lit n]
def bias (x : T) := plus x (shr (sar x 63) 54)
def pick (x : T) :=
  let r := T.op (.and 64) [x,.lit 1023]
  let parity := T.op (.and 64) [shr (bias (minus x r)) 10,.lit 1]
  let gt := T.op (.setp .gt 64 false) [r,.lit 512]
  let eq := T.op (.setp .eq 64 true) [r,.lit 512]
  let odd := T.op (.setp .eq 64 false) [parity,.lit 1]
  let b := T.op (.or 1) [gt,.op (.and 1) [eq,odd]]
  sel (.op (.or 64) [r,.lit (B-1024)]) r b

def advance (x : T) : Nat → T
  | 0 => x
  | n+1 =>
    let y := advance x n
    sar (bias (minus y (pick y))) 10

def extract (d k t : Nat) (x : T) :=
  let c := minus x (sel (q d) (.lit 0) (.op (.setp .gt 64 true) [x,shr (q d) 1]))
  let r := pick (advance c k)
  let gt := T.op (.setp .gt 64 true) [r,.lit (B-1)]
  T.clip (plus (sel (.lit 0) (q t) gt) r)

def nonwrap (side i : Nat) :=
  let r := if side = 0 then T.lit 0 else T.op (.add 32) [.lit 0,.lit 1]
  let x := sel (.reg 4) (.reg 5) (.op (.setp .eq 32 true) [r,.lit 0])
  let j := T.op (.add 32) [.op (.shl 32) [x,.lit 1],.lit i]
  let bit := if i = 0 then T.op (.and 32) [x,.lit 8] else T.op (.and 32) [j,.lit 16]
  T.op (.setp .eq 32 true) [bit,.lit 0]

def move (side _shift i t : Nat) (x : T) :=
  let b := T.op (.or 1) [nonwrap side i,.op (.setp .eq 64 true) [x,.lit 0]]
  sel x (minus (q t) x) b

def extra (l : Nat) : Extra T where
  ring := ops l
  source := load
  extract := extract
  weight d t x := times x (Layout.weight l d t) (q t)
  repack x := .combine (.low x) (.high x)
  move := move

end Codegen

def generate (l n : Nat) (x : Expr) := flatten n (x.eval (Codegen.extra l) l n)
end ExpLUT.InitPTX.Ring

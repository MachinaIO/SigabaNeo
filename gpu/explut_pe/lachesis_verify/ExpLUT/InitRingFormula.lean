import ExpLUT.InitRingExpr

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

namespace Formula
def group (e : Nat) := 1+8*(e%4)
def pk (l i : Nat) : Expr := .load .pk (i*Layout.poly l)
def ct (l i : Nat) : Expr := .load .third (i*Layout.poly l)
def key (l i : Nat) : Expr := .load .third (48+i*Layout.poly l)
def secret : Expr := .load .fourth 0
def mac (u x y : Expr) : Expr := .add (.mul x y) u

def bottom (l n a j : Nat) : Expr :=
  let w := 6*l
  if a < 2 then ct l (n+1+(4+a)*w+j)
  else
    let e := a-1
    let h := 4-e
    let m := pk l (2*n+2+(2*h+1)*w+j)
    let v := ct l (n+1+h*w+j)
    .aut (group e) (.sub m v)

def companion (l n i : Nat) : Expr :=
  let t := 3*l
  let w := 2*t
  let slots := 4*w*w
  let a := i/(2*t*w)
  let j := i/(2*t)%w
  let d := i/2%t
  let s := Expr.aut (group (a-1)) secret
  let y := Expr.digit d (bottom l n a j)
  let delta := Expr.mul (.load .cfg (Layout.p l)) y
  let adjust := if i%2 = 0 then Expr.mul s delta else delta
  let base := 2*n+2+12*w
  let b := mac (pk l (base+slots+i)) s (pk l (base+i))
  .add (ct l (n+1+6*w+i)) (.sub b adjust)

def keygen (l n i steps : Nat) : Expr :=
  let t := 3*l
  let w := 2*t
  let compressed := 36*w+4*n
  let ident := compressed+4*t
  let helper := ident+4
  let out := helper+12*w
  let y := if i = 0 then (List.range w).foldl (fun z j =>
      Expr.sub z (.mul (key l ((18*(steps-1)+16)*w+j)) (key l (out+j)))) (.repack (pk l (2*n)))
    else Expr.zero
  let y := (List.range 3).foldl (fun v h => (List.range w).foldl (fun z j =>
    let u := Expr.aut (group i) (pk l (2*n+2+2*(h+1)*w+j))
    let z := Expr.sub z (.mul u (key l (helper+(3*i+h)*w+j)))
    if j < t then mac z (.load .cfg (Layout.gadget l j))
      (key l (helper+(3*((i+4-(h+1))%4)+h)*w+j)) else z) v) y
  let y := (List.range t).foldl (fun z d =>
    let b := Expr.aut (group i) (.project d (pk l 0))
    Expr.sub z (.mul b (key l (compressed+i*t+d)))) y
  .aut (group (4-i)) (.sub y (key l (ident+i)))

def anchor (l n i : Nat) : Expr :=
  .add (ct l i) (mac (pk l (n+i)) secret (pk l i))

def message (l n : Nat) (msg : Bool) : Expr :=
  let u := Expr.add (ct l n) (mac (pk l (2*n+1)) secret (pk l (2*n)))
  .pad (if msg then .add u (.load .cfg (Layout.p l+Layout.poly l)) else u)

def helper (l n i h : Nat) : Expr :=
  let w := 6*l
  let g := Expr.load .cfg (Layout.gadget l i)
  let u := if i < 3*l then Expr.mul (.aut (group h) secret) g else g
  let b := 2*n+2+2*h*w
  .pad (.add (ct l (n+1+h*w+i)) (.sub (mac (pk l (b+w+i)) secret (pk l (b+i))) u))

def lower (l n i a : Nat) (x : Bool) : Expr :=
  let w := 6*l
  let g := Expr.load .cfg (Layout.gadget l i)
  let u := if i < 3*l then Expr.mul secret g else g
  let v := Expr.move a (2*x.toNat) u
  .pad (.add (ct l (n+1+(4+a)*w+i)) (.sub v (.mul secret (pk l (2*n+2+(8+a)*w+i)))))

def principal (c : Context) :=
  let l := c.a.L
  let n := c.a.rows+3*l
  match c.a.task with
  | .companion => companion l n c.i
  | .key => keygen l n c.i c.steps
  | .enc => anchor l n c.i
  | .setup => .zero

def inspect (c : Context) (cs : Verify.Body) :=
  let l := c.a.L
  let n := c.a.rows+3*l
  let g := graph c cs
  let loc := c.a.destinationPort.off + c.i*c.a.stride
  let run := fun (base count : Nat) (x : Expr) =>
    (((List.range (16*count)).map fun j => g.word c.dest (base+8*j)),generate l count x)
  let main := run loc (if c.a.task = .key then l else 2*l) (principal c)
  if c.a.task != .enc then [main] else
    let w := 6*l
    let block := fun idx => idx*Layout.poly l
    let msg := if c.i = 0 then [run (block n) (2*l) (message l n c.msg)] else []
    let rows := if c.i < w then (List.range 6).map fun h =>
      run (block (n+1+h*w+c.i)) (2*l) (if h < 4 then helper l n c.i h
        else lower l n c.i (h-4) (if h = 4 then c.x else c.y)) else []
    main :: (msg ++ rows)

def verify (a : Mode) (cs : Verify.Body) :=
  (List.range (variants a)).all fun j =>
    (List.range a.n).all fun i =>
      (inspect (variant a i j) cs).all fun p => Ring.compare p.1 p.2
end Formula
end ExpLUT.InitPTX.Ring

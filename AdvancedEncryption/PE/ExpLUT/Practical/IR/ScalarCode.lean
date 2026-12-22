import Init.Data.Nat.Sqrt

/-! Shared sign-magnitude Q64.64 instructions and their sequencing. The
namespace is retained for users of the modular PTX dispatcher. Both
toolchains compile these same definitions, including division by zero,
sticky errors and the signed zero convention. -/
namespace ExpLUT.LDL

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

abbrev radix : Nat := 2^64

structure Q where
  h : Fin radix
  l : Fin radix
  neg : Bool
  bad : Bool

def Q.raw (x : Nat) (neg bad : Bool) : Q :=
  ⟨⟨x/radix%radix,Nat.mod_lt _ (by decide)⟩,⟨x%radix,Nat.mod_lt _ (by decide)⟩,neg,bad⟩

def Q.abs (x : Q) := x.h.val*radix + x.l.val
def Q.num (x : Q) := if x.neg then -(x.abs : Int) else x.abs
def Q.positive (x : Q) := !x.bad && !x.neg && decide (x.abs ≠ 0)
def Q.negate (x : Q) := {x with neg := !x.neg && decide (x.abs ≠ 0)}

def checked (z : Int) (bad : Bool) : Q :=
  Q.raw z.natAbs (decide (z < 0 ∧ z.natAbs % (radix*radix) ≠ 0))
    (bad || decide (radix*radix ≤ z.natAbs))

inductive Op
  | plus | minus | times | divide | root

def computeQ (o : Op) (x y : Q) : Q :=
  let bad := x.bad || y.bad
  match o with
  | .plus => checked (x.num+y.num) bad
  | .minus => checked (x.num-y.num) bad
  | .times => checked ((x.num*y.num).tdiv (radix : Int)) bad
  | .divide => if y.abs = 0 then Q.raw (radix*radix-1) (x.neg ^^ y.neg) true
      else checked ((x.num*(radix : Int)).tdiv y.num) bad
  | .root => Q.raw (Nat.sqrt (x.abs*radix)) false (x.bad || x.neg)

structure C where
  re : Q
  im : Q

def zero := Q.raw 0 false false
def C.conj (x : C) : C := ⟨x.re,x.im.negate⟩
def C.valid (x : C) := !x.re.bad && !x.im.bad

abbrev Matrix := Nat → C
structure State where
  matrix : Matrix
  ok : Bool

/-- Store even the first invalid result, then stop. -/
def put (a : Matrix) (i : Nat) (z : C) : Matrix := fun j => if j = i then z else a j
def write (a : Matrix) (i : Nat) (z : C) : State := ⟨put a i z,z.valid⟩

def update (n i j : Nat) (a : Matrix) (b : C) : State :=
  let r := write a (i*n+j) b
  if !r.ok then r
  else if i = j then ⟨put a (i*n+j) ⟨b.re,zero⟩,true⟩
  else ⟨put r.matrix (j*n+i) b.conj,true⟩

/-- A continuation receives the result of this scalar instruction.
Call boundaries determine the order of response words and flags. -/
inductive Program (α : Type) where
  | ret (a : α)
  | call (o : Op) (x y : Q) (k : Q → Program α)

variable {α β : Type}

def seq (p : Program α) (f : α → Program β) : Program β :=
  match p with
  | .ret v => f v
  | .call o x y k => .call o x y (fun z => seq (k z) f)

def value : Program α → α
  | .ret v => v
  | .call o x y k => value (k (computeQ o x y))

theorem value_seq (p : Program α) (f : α → Program β) :
    value (seq p f) = value (f (value p)) := by
  induction p with
  | ret => rfl
  | call o x y k ih => exact ih (computeQ o x y)

end ExpLUT.LDL

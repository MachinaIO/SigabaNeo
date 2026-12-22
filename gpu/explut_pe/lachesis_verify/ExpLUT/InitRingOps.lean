import ExpLUT.InitRingTerm

/-! A forward decimation-in-frequency and inverse decimation-in-time
tower of length sixteen. Operations are abstract here, so the independent
modular formula and the symbolic circuit use the same index notation.
There is no PTX, register layout or compiled schedule in the definitions. -/

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

structure Vec (α : Type) where
  cache : Array α
  fallback : Nat → α

def Vec.atIdx (v : Vec α) (j : Nat) :=
  if h : j < v.cache.size then v.cache[j] else v.fallback j

instance : CoeFun (Vec α) (fun _ => Nat → α) := ⟨Vec.atIdx⟩

def memo (n : Nat) (f : Nat → α) : Vec α :=
  ⟨Array.ofFn (fun i : Fin n => f i.val),f⟩

@[simp] theorem memo_eq (n : Nat) (f : Nat → α) (i : Nat) : memo n f i = f i := by
  simp [Vec.atIdx,memo]

abbrev Poly (α : Type) := Vec (Vec α)

structure Ops (α : Type) where
  zero : α
  plus : Nat → α → α → α
  minus : Nat → α → α → α
  point : Nat → α → α → α
  twist : Nat → Nat → α → α
  scale : Nat → α → α
  drop : Nat → Nat → α → α → α

namespace Ops
variable {α : Type}

def level (a : Ops α) (t : Nat) (inv : Bool) (h : Nat) (v : Vec α) : Vec α :=
  memo 16 fun i =>
    let j := i%h
    let k := i/(2*h)*(2*h)+j
    let x := v k
    let y := v (k+h)
    let e := j*(16/h)
    let r := if inv then a.twist t ((32-e)%32) y else y
    if i%(2*h) < h then a.plus t x r
    else if inv then a.minus t x r else a.twist t e (a.minus t x r)

def stages (a : Ops α) (t : Nat) (inv : Bool) (hs : List Nat) (v : Vec α) : Vec α :=
  hs.foldl (fun z h => a.level t inv h z) v

def forward (a : Ops α) (t : Nat) (v : Vec α) :=
  a.stages t false [8,4,2,1] (memo 16 fun j => a.twist t j (v j))

def inverse (a : Ops α) (t : Nat) (v : Vec α) :=
  let r := a.stages t true [1,2,4,8] v
  memo 16 fun i => a.twist t ((32-i)%32) (a.scale t (r i))

def mul (a : Ops α) (t : Nat) (v w : Vec α) :=
  let l := a.forward t v
  let r := a.forward t w
  a.inverse t (memo 16 fun k => a.point t (l k) (r k))

def mac (a : Ops α) (t : Nat) (u v w : Vec α) :=
  let p := a.mul t v w
  memo 16 fun j => a.plus t (p j) (u j)

def down (a : Ops α) (l : Nat) (v : Poly α) : Poly α :=
  (List.range l).foldl (fun z d =>
    let t := 2*l-1-d
    memo (2*l) fun u => memo 16 fun j => if u < t then a.drop t u (z u j) (z t j) else z u j) v

end Ops

structure SetupData (α : Type) where
  anchor : Nat → Poly α
  left : Nat → Poly α
  trap : Nat → Nat → Poly α
  gadget : Nat → Poly α
  p : Poly α

namespace SetupData
variable {α : Type}

def acc (d : SetupData α) (a : Ops α) (m k t : Nat) : Vec α :=
  (List.range m).foldl (fun z j => a.mac t z (d.left j t) (d.trap j k t)) (memo 0 fun _ => a.zero)

def column (d : SetupData α) (a : Ops α) (m i t : Nat) : Vec α :=
  if i < m then d.left i t
  else
    let z := d.acc a m (i-m) t
    memo 16 fun j => a.minus t (d.gadget (i-m) t j) (z j)

/-- The first public anchor updated as u + p*(x - down(u)). The
difference occupies the low towers only. -/
def setup (d : SetupData α) (a : Ops α) (l m i : Nat) : Poly α :=
  let u := d.anchor i
  let v := a.down l u
  memo (2*l) fun t =>
    let y := if t < l then
      let x := d.column a m i t
      memo 16 fun j => a.minus t (x j) (v t j)
    else memo 0 fun _ => a.zero
    let z := a.mul t (d.p t) y
    memo 16 fun j => a.plus t (u t j) (z j)

end SetupData
end ExpLUT.InitPTX.Ring

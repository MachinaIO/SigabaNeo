import SigabaNeo.Trusted.Fixed.Circuit
import SigabaNeo.Trusted.Circuit.Component

/-!
# Finite NAND blocks with shared intermediate wires

A bus is indexed from the least significant bit. Fanout, permutations, padding
and public constants are wiring. A batch instantiates the same block on
different public inputs. A fold additionally routes the preceding result.
Neither routing function receives bit values. The two interpretations below
execute a block and count its physical gates, respectively.
-/
namespace SigabaNeo.Circuit.Direct
open SigabaNeo.Fixed
set_option autoImplicit false

inductive Pin where
  | input (i : Nat)
  | lit (b : Bool)
  deriving Inhabited

abbrev Bus := Nat → Bool
abbrev Route := Nat → Pin

def Pin.read (x : Bus) : Pin → Bool
  | .input i => x i
  | .lit b => b

def append {α : Type} (n : Nat) (x y : Nat → α) : Nat → α :=
  fun i => if i < n then x i else y (i-n)

def pins (offset : Nat := 0) : Route := fun i => .input (offset + i)
def literal (n : Nat) : Route := fun i => .lit (n.testBit i)

inductive Block where
  | wires (r : Route)
  | nand
  | pair (width : Nat) (a b : Block)
  | seq (a b : Block)
  | batch (n width : Nat) (route : Nat → Route) (body : Block)
  | scan (width : Nat) (cin : Bool) (first rest : Block)
  | fold (n width : Nat) (init : Block) (route : Nat → Route) (body : Block)

namespace Block

/-- Keep a computed bus as a value. Returning a bare function can cause
the evaluator to recompute an entire upstream circuit at each fanout. -/
structure Signals where
  read : Bus

def triple (a b c : Bool) : Bus :=
  fun j => if j = 0 then a else if j = 1 then b else c

def scanWord (w : Nat) (cin : Bool) (f r : Bus → Signals) (x : Bus) : BitVec (w+1) :=
  let y := BitVec.iunfoldr (fun (i : Fin w) c =>
    let z := (if i.val = 0 then f else r) (triple (x i) (x (w+i)) c)
    (z.read 1, z.read 0)) cin
  BitVec.cons y.1 y.2

def evaluate : Block → Bus → Signals
  | .wires r, x => ⟨Pin.read x ∘ r⟩
  | .nand, x => let y := !(x 0 && x 1); ⟨fun _ => y⟩
  | .pair w a b, x => ⟨append w (a.evaluate x).read (b.evaluate x).read⟩
  | .seq a b, x => b.evaluate (a.evaluate x).read
  | .batch n w r a, x =>
    let ys := Array.ofFn fun i : Fin n => a.evaluate (Pin.read x ∘ r i)
    ⟨fun j => if w = 0 then false else (ys[j/w]?.getD ⟨fun _ => false⟩).read (j%w)⟩
  | .scan w cin f r, x =>
    let y := scanWord w cin f.evaluate r.evaluate x
    ⟨y.getLsbD⟩
  | .fold n w init r a, x =>
    (List.range n).foldl (fun y i => a.evaluate (append w y.read (Pin.read x ∘ r i))) (init.evaluate x)

def run (b : Block) (x : Bus) := (b.evaluate x).read

def schedule : Block → Schedule
  | .wires _ => .cells []
  | .nand => .cells [.nand]
  | .pair _ a b | .seq a b => .plus a.schedule b.schedule
  | .batch n _ _ a => .copies n a.schedule
  | .scan w _ f r => .plus (.copies (min 1 w) f.schedule) (.copies (w-1) r.schedule)
  | .fold n _ init _ a => .plus init.schedule (.copies n a.schedule)

def work (b : Block) := b.schedule.count
theorem work_exact (b : Block) : b.work = b.schedule.expand.length := b.schedule.count_eq

def bits (w : Nat) (x : Bus) : Nat :=
  (List.range w).foldr (fun i a => (x i).toNat + 2*a) 0

def values (w : Nat) (xs : List Nat) : Bus :=
  fun i => (xs.getD (i/w) 0).testBit (i%w)

end Block
open Block

structure Kernel where
  data : Block
  valid : Option Block := none

def Kernel.work (k : Kernel) := k.data.work + (k.valid.map Block.work).getD 0

def inputs (env : String → Nat) (ps : List Port) (xs : List (List Nat)) (cs : List Bool) : Bus :=
  (ps.zip xs).foldr (fun (p,ys) tail =>
    let w := p.width.eval 0 env
    append (p.count.eval 0 env*w) (values w ys) tail) (fun i => cs.getD i false)

def outputs (env : String → Nat) (y : Bus) (offset : Nat) : List Port → List (List Nat)
  | [] => []
  | p :: ps =>
    let w := p.width.eval 0 env
    let n := p.count.eval 0 env
    ((List.range n).map fun i => bits w (fun j => y (offset+i*w+j))) ::
      outputs env y (offset+n*w) ps

end SigabaNeo.Circuit.Direct

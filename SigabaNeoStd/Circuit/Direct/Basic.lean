import SigabaNeoStd.Circuit.Words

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

def wire (i : Nat) : Block := .wires (pins i)
def constant (x : Nat) : Block := .wires (literal x)
def via (r : Route) (b : Block) : Block := .seq (.wires r) b
def bind (n : Nat) (a b : Block) : Block := .seq (.pair n a (wire 0)) b

def gate (a b : Block) : Block := .seq (.pair 1 a b) .nand
def inv (a : Block) : Block := .seq a (.via (fun _ => .input 0) .nand)
def band (a b : Block) := inv (gate a b)
def bor (a b : Block) := gate (inv a) (inv b)
def xor (a b : Block) := seq (pair 1 a b)
  (bind 1 nand (gate (gate (wire 1) (wire 0)) (gate (wire 2) (wire 0))))
def choose (s a b : Block) := gate (gate s a) (gate (inv s) b)

theorem choose_spec (s a b : Block) (x : Bus) :
    (choose s a b).run x 0 = if s.run x 0 then a.run x 0 else b.run x 0 := by
  simp only [choose, gate, inv, via, run, evaluate, Function.comp_apply, Pin.read, append]
  by_cases h : (s.evaluate x).read 0 = true <;> simp [h]

/-- The first three inputs are a, b and carry. The outputs are sum and carry. -/
def adder (first : Bool) : Block :=
  bind 1 nand <|
  bind 1 (gate (gate (wire 1) (wire 0)) (gate (wire 2) (wire 0))) <|
  if first then pair 1 (wire 0) (inv (wire 1))
  else bind 1 (gate (wire 0) (wire 4)) <|
    pair 1 (gate (gate (wire 1) (wire 0)) (gate (wire 5) (wire 0))) (gate (wire 2) (wire 0))

theorem adder_spec (x : Bus) (first : Bool) :
    ((adder first).run x 1, (adder first).run x 0) =
      BitVec.adcb (x 0) (x 1) (if first then false else x 2) := by
  cases first <;> simp [adder, bind, gate, inv, via, wire, pins, run, evaluate, Pin.read, append]
    <;> cases x 0 <;> cases x 1 <;> cases x 2 <;> rfl

def ripple (w : Nat) (cin : Bool) : Block := scan w cin (adder (!cin)) (adder false)

def add (w : Nat) := ripple w false
def sub (w : Nat) :=
  seq (pair w (wire 0) (batch w 1 (fun i => pins (w+i)) (inv (wire 0)))) (ripple w true)

theorem add_work (w : Nat) :
    (add w).work = if w = 0 then 0 else 5 + (w-1)*9 := by
  change min 1 w * 5 + (w-1)*9 = _
  split <;> omega

theorem sub_work (w : Nat) : (sub w).work = 10*w := by
  change 0 + w*1 + (min 1 w*9 + (w-1)*9) = _
  omega

theorem scan_add {w : Nat} (a b : BitVec w) (x : Bus)
    (ha : ∀ i : Fin w, x i = a.getLsbD i) (hb : ∀ i : Fin w, x (w+i) = b.getLsbD i) :
    scanWord w false (adder true).evaluate (adder false).evaluate x =
      (Net.add w).eval (a,b) := by
  rw [Net.add, Net.eval, Net.ripple_spec, Net.eval]
  unfold scanWord
  let f := fun (i : Fin w) (c : Bool) =>
    let z := (if i.val = 0 then (adder true).evaluate else (adder false).evaluate)
      (triple (x i) (x (w+i)) c)
    (z.read 1, z.read 0)
  have he : BitVec.iunfoldr f false = (BitVec.carry w a b false, a+b) := by
    apply BitVec.iunfoldr_replace (fun i => BitVec.carry i a b false) (a+b) false
    · simp [BitVec.carry, Nat.mod_one]
    intro i
    have hc : i.val = 0 → BitVec.carry i a b false = false := by
      intro h
      simp [h, BitVec.carry, Nat.mod_one]
    simp only [f, ha, hb]
    split
    · next h =>
      rw [← show false = BitVec.carry i a b false from (hc h).symm]
      rw [BitVec.carry_succ, BitVec.getElem_add i.isLt, hc h]
      exact adder_spec (triple (a.getLsbD i) (b.getLsbD i) false) true
    · rw [BitVec.carry_succ, BitVec.getElem_add i.isLt]
      exact adder_spec (triple (a.getLsbD i) (b.getLsbD i) (BitVec.carry i a b false)) false
  exact congrArg (fun y => BitVec.cons y.1 y.2) he

theorem add_exact {w : Nat} (a b : BitVec w) (x : Bus)
    (ha : ∀ i : Fin w, x i = a.getLsbD i) (hb : ∀ i : Fin w, x (w+i) = b.getLsbD i) :
    (add w).run x = (a.toNat + b.toNat).testBit := by
  change (scanWord w false (adder true).evaluate (adder false).evaluate x).getLsbD = _
  rw [scan_add a b x ha hb, ← Net.add_spec a b]
  rfl

def mask (w : Nat) := batch w 1 (fun i => append 1 (pins 0) (pins (1+i))) (band (wire 0) (wire 1))
def mux (w : Nat) := batch w 1 (fun i => append 1 (pins 0)
  (append 1 (pins (1+i)) (pins (1+w+i)))) (choose (wire 0) (wire 1) (wire 2))
def reduce (n : Nat) (init : Bool) (op : Block) :=
  fold n 1 (constant init.toNat) (fun i => pins i) op
def all (n : Nat) := reduce n true (band (wire 0) (wire 1))
def any (n : Nat) := reduce n false (bor (wire 0) (wire 1))
def eq (n : Nat) := seq (batch n 1 (fun i => append 1 (pins i) (pins (n+i)))
  (inv (xor (wire 0) (wire 1)))) (all n)
def lt (n : Nat) := seq (sub n) (inv (wire n))

/-- The first w bits of a sum or product suffice for arithmetic mod 2^w. -/
def mul (w out : Nat) : Block :=
  fold w out (constant 0) (fun i => append 1 (pins (w+i)) fun j =>
    if i ≤ j ∧ j < i+w then .input (j-i) else .lit false)
    (seq (pair out (wire 0) (seq (wire out) (mask out))) (add out))

/-- Conditional subtraction. Input is a w-bit candidate followed by q. -/
def correct (w : Nat) : Block :=
  bind (w+1) (sub w) <| via (append 1 (pins w) (append w (pins 0) (pins (w+1)))) (mux w)

/-- Restoring reduction. Read a numerator of n bits followed by a w-bit q.
The remainder is shifted in from the most significant bit. -/
def rem (n w : Nat) : Block :=
  fold n w (constant 0) (fun i => append 1 (pins (n-1-i)) (pins n))
    (via (append 1 (pins w) (append w (pins 0) (append w (pins (w+1)) (literal 0))))
      (correct (w+1)))

def bits (w : Nat) (x : Bus) : Nat :=
  (List.range w).foldr (fun i a => (x i).toNat + 2*a) 0

def values (w : Nat) (xs : List Nat) : Bus :=
  fun i => (xs.getD (i/w) 0).testBit (i%w)

end Block
end SigabaNeo.Circuit.Direct

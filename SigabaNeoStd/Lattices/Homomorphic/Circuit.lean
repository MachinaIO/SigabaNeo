import Mathlib.Algebra.Ring.Basic

/-!
# Boolean circuits

Circuits of NAND gates over input bits indexed by `ι` and the constant `1`. `Circuit.eval` evaluates a circuit
in any commutative ring with `NAND(a, b) = 1 − a·b`, which on `0/1` values is the Boolean NAND
(`Circuit.evalBool`, `Circuit.eval_bits`). Compose circuits by replacing their
input nodes with explicit NAND subcircuits (`Circuit.substitute`).
Homomorphic evaluation (`SigabaNeoStd.Lattices.Homomorphic.Eval`) evaluates them on
BGG+ encodings and Ring-GSW ciphertexts.
-/

namespace SigabaNeo.Lattices

/-- A circuit of NAND gates over inputs indexed by `ι`. -/
inductive Circuit (ι : Type*) where
  /-- An input bit. -/
  | input (i : ι)
  /-- The constant `1`. -/
  | one
  /-- `NAND(a, b)`. -/
  | nand (a b : Circuit ι)

namespace Circuit

variable {ι : Type*}

/-- Evaluation in a commutative ring, with `NAND(a, b) = 1 − a·b`. -/
def eval {R : Type*} [CommRing R] (x : ι → R) : Circuit ι → R
  | input i => x i
  | one => 1
  | nand a b => 1 - a.eval x * b.eval x

/-- Boolean evaluation. -/
def evalBool (x : ι → Bool) : Circuit ι → Bool
  | input i => x i
  | one => true
  | nand a b => !(a.evalBool x && b.evalBool x)

/-- On bits, the ring evaluation is the Boolean one. -/
theorem eval_bits {R : Type*} [CommRing R] (x : ι → Bool) (c : Circuit ι) :
    c.eval (fun i => if x i then (1 : R) else 0) = if c.evalBool x then 1 else 0 := by
  induction c with
  | input i => rfl
  | one => simp [eval, evalBool]
  | nand a b iha ihb =>
    simp only [eval, evalBool, iha, ihb]
    rcases Bool.eq_false_or_eq_true (a.evalBool x) with ha | ha <;>
      rcases Bool.eq_false_or_eq_true (b.evalBool x) with hb | hb <;> simp [ha, hb]

/-! ### NAND operations and structural substitution -/

/-- The constant `0`. -/
def zero : Circuit ι := nand one one

/-- `¬a`. -/
def not (a : Circuit ι) : Circuit ι := nand a a

/-- `if s then a else b`. -/
def mux (s a b : Circuit ι) : Circuit ι := nand (nand s a) (nand (not s) b)

@[simp] theorem evalBool_zero (x : ι → Bool) : (zero : Circuit ι).evalBool x = false := rfl

@[simp] theorem evalBool_mux (x : ι → Bool) (s a b : Circuit ι) :
    (mux s a b).evalBool x = if s.evalBool x then a.evalBool x else b.evalBool x := by
  simp only [mux, not, evalBool]
  cases s.evalBool x <;> cases a.evalBool x <;> cases b.evalBool x <;> rfl

/-- Replace every input node by its specified circuit. The shape of
the result depends only on the circuits supplied by the author. -/
def substitute {κ : Type*} (f : ι → Circuit κ) : Circuit ι → Circuit κ
  | input i => f i
  | one => one
  | nand a b => nand (a.substitute f) (b.substitute f)

@[simp] theorem evalBool_substitute {κ : Type*} (f : ι → Circuit κ) (x : κ → Bool)
    (c : Circuit ι) :
    (c.substitute f).evalBool x = c.evalBool (fun i => (f i).evalBool x) := by
  induction c <;> simp_all [substitute,evalBool]

@[simp] theorem eval_substitute {κ R : Type*} [CommRing R] (f : ι → Circuit κ)
    (x : κ → R) (c : Circuit ι) :
    (c.substitute f).eval x = c.eval (fun i => (f i).eval x) := by
  induction c <;> simp_all [substitute,eval]

end Circuit

end SigabaNeo.Lattices

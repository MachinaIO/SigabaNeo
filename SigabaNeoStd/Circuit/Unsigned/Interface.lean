import SigabaNeoStd.Circuit.Unsigned.Word

/-! The fixed interfaces for reusable integer subcircuits. All ports are unsigned
little-endian bit strings. Widths and program topology are public. -/
namespace SigabaNeo.Fixed.Unsigned
open Paper

structure Title where
  name : String
  valid : name.toList ≠ [] ∧ ∀ c ∈ name.toList, c.isAlpha = true

def unary (a : Width) : Context :=
  ⟨.vec a.n, [(.a, ℕ)], fun x => (x.toNat, ())⟩

def binary (a b : Width) : Context :=
  ⟨.pair (.vec a.n) (.vec b.n), [(.a, ℕ), (.b, ℕ)], fun x => (x.1.toNat, x.2.toNat, ())⟩

def ternary (a b c : Width) : Context :=
  ⟨.pair (.vec a.n) (.pair (.vec b.n) (.vec c.n)), [(.a, ℕ), (.b, ℕ), (.c, ℕ)],
    fun x => (x.1.toNat, x.2.1.toNat, x.2.2.toNat, ())⟩

def random (n : ℕ) : Context :=
  ⟨.vec n, [(.r, ℕ)], fun x => (x.toNat, ())⟩

variable {a b c out : Width} {n : ℕ}

def input (a : Width) : Word (unary a) a.n := ⟨.id, .var .a, fun _ => rfl⟩

def left (a b : Width) : Word (binary a b) a.n := ⟨.fst, .var .a, fun _ => rfl⟩
def right (a b : Width) : Word (binary a b) b.n := ⟨.snd, .var .b, fun _ => rfl⟩

def first (a b c : Width) : Word (ternary a b c) a.n := ⟨.fst, .var .a, fun _ => rfl⟩
def second (a b c : Width) : Word (ternary a b c) b.n := ⟨.seq .snd .fst, .var .b, fun _ => rfl⟩
def third (a b c : Width) : Word (ternary a b c) c.n := ⟨.seq .snd .snd, .var .c, fun _ => rfl⟩

def coins (n : ℕ) : Word (random n) n := ⟨.id, .var .r, fun _ => rfl⟩

def oneInput (name : Title) (out : Width) (z : Word (unary a) out.n) :
    Subcircuit [.uint a] [.uint out] where
  circuit := .bind (.circuit (t := .uint out) (.word (.wire .here)) z.net)
    (.ret (.cons (.wire .here) .nil))
  body := .basic _
  page := {
    name := name.name, identifier := name.valid, args := [.a], arity := rfl
    body := .output .s z.term
    valid := rfl
    exact := by
      intro env r
      match env with
      | .cons x .nil => exact z.exact x.data }

def twoInputs (name : Title) (out : Width) (z : Word (binary a b) out.n) :
    Subcircuit [.uint a, .uint b] [.uint out] where
  circuit := .bind (.circuit (t := .uint out)
    (.pair (.word (.wire .here)) (.word (.wire (.prev .here)))) z.net)
    (.ret (.cons (.wire .here) .nil))
  body := .basic _
  page := {
    name := name.name, identifier := name.valid, args := [.a, .b], arity := rfl
    body := .output .s z.term
    valid := rfl
    exact := by
      intro env r
      match env with
      | .cons x (.cons y .nil) => exact z.exact (x.data, y.data) }

def threeInputs (name : Title) (out : Width) (z : Word (ternary a b c) out.n) :
    Subcircuit [.uint a, .uint b, .uint c] [.uint out] where
  circuit := .bind (.circuit (t := .uint out)
    (.pair (.word (.wire .here)) (.pair (.word (.wire (.prev .here)))
      (.word (.wire (.prev (.prev .here)))))) z.net)
    (.ret (.cons (.wire .here) .nil))
  body := .basic _
  page := {
    name := name.name, identifier := name.valid, args := [.a, .b, .c], arity := rfl
    body := .output .s z.term
    valid := rfl
    exact := by
      intro env r
      match env with
      | .cons x (.cons y (.cons v .nil)) => exact z.exact (x.data, y.data, v.data) }

private def drawCircuit (n : ℕ) (out : Width) (z : Word (random (n+1)) out.n) :
    Circuit [] [.uint out] :=
  .bind (.uniformBits ⟨n+1, Nat.succ_pos _⟩)
    (.bind (.circuit (t := .uint out) (.word (.wire .here)) z.net)
      (.ret (.cons (.wire .here) .nil)))

def draw (name : Title) (n : ℕ) (out : Width) (z : Word (random (n+1)) out.n) :
    Subcircuit [] [.uint out] where
  circuit := drawCircuit n out z
  body := .basic _
  page := {
    name := name.name, identifier := name.valid, args := [], arity := rfl
    body := .output .s z.term
    valid := rfl
    exact := by
      intro x r
      let w := (BitVec.ofFin r).extractLsb' 0 (n+1)
      have h : w.toNat = r.val := by
        have hr := r.isLt
        change _ < 2 ^ (0 + (n+1)) at hr
        rw [Nat.zero_add] at hr
        simp [w, BitVec.extractLsb'_toNat, Nat.mod_eq_of_lt hr]
      change z.term.eval (r.val, ()) = (z.net.eval w).toNat
      exact (congrArg (fun i => z.term.eval (i, ())) h.symm).trans (z.exact w) }

theorem draw_coins (name : Title) (z : Word (random (n+1)) out.n) :
    (draw name n out z).circuit.coins = n+1 := Nat.zero_add _

theorem draw_run (name : Title) (z : Word (random (n+1)) out.n)
    (x : Env []) (r : BitVec (draw name n out z).circuit.coins) :
    (draw name n out z).circuit.run x r =
      .cons ⟨z.bits (r.extractLsb' 0 (n+1))⟩ .nil := rfl

end SigabaNeo.Fixed.Unsigned

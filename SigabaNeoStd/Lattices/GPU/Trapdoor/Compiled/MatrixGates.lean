import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixSuffix
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RootImage

/-!
# The word of the raw product launch on the NAND gates

The launch stores `Job.answer` at every limb, row, column and word. The NAND circuit
computes the same word with the accumulator `Gates.dot`, followed by the modular adder
when the launch accumulates. The statement covers both primes. The gates of the addend
are constrained only on the path that accumulates.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product.Job

open Cslib PtxSym Transform
open SigabaNeo.Fixed.Unsigned (U64 Context)
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

/-- The table of the prime of limb `z`. -/
def table (z : ℕ) : Table (prime z) := Roots.selected (auxiliary z)

/-- The prime of every limb is prime. -/
theorem prime_prime (z : ℕ) : (prime z).Prime := by
  unfold prime Roots.modulus
  cases auxiliary z
  · exact (inferInstance : Fact (Nat.Prime 2013265921)).out
  · exact (inferInstance : Fact (Nat.Prime 1811939329)).out

instance (z : ℕ) : Fact (prime z).Prime := ⟨prime_prime z⟩

/-- The NAND gates of limb `z`, row `i`, column `j` and word `k` carry the word `w`.
The input gates hold the canonical residues of the factors. Without `accumulate` the
accumulator alone carries `w` and the gates of the addend are free. With `accumulate`
the modular adder carries `w` for every gate that holds the addend. -/
def GateAgreement (b : Job) (v : Values) (z : Fin b.count) (i : Fin b.rows)
    (j : Fin b.cols) (k : Fin 1024) (w : ℕ) : Prop :=
  ∀ (C : Context) (r : C.Input) (x y : Fin b.inner → U64 C),
    (∀ s, Gates.Holds r (x s) ((b.xs v z i k s : ℕ) : ZMod (prime z))) →
    (∀ s, Gates.Holds r (y s) ((b.ys v z j k s : ℕ) : ZMod (prime z))) →
    (b.acc = false → (Gates.dot (prime z) b.inner x y).value r = UInt64.ofNat w) ∧
    (b.acc = true → ∀ c : U64 C,
      Gates.Holds r c ((v.v z i j k : ℕ) : ZMod (prime z)) →
      (Rns.addMod (UInt64.ofNat (prime z)) (Gates.dot (prime z) b.inner x y) c).value r =
        UInt64.ofNat w)

variable {b : Job} {v : Values}

/-- The word stored by the launch is the word carried by the NAND gates. -/
theorem Input.gates (h : b.Input v) (z : Fin b.count) (i : Fin b.rows) (j : Fin b.cols)
    (k : Fin 1024) : b.GateAgreement v z i j k (b.answer v z i j k) := by
  intro C r x y hx hy
  have xs : (fun s ↦ ((b.xs v z i k s : ℕ) : ZMod (prime z)).val) = b.xs v z i k :=
    funext fun s ↦ ZMod.val_cast_of_lt (h.x _ z.isLt _ i.isLt _ s.isLt _ k.isLt).1
  have ys : (fun s ↦ ((b.ys v z j k s : ℕ) : ZMod (prime z)).val) = b.ys v z j k :=
    funext fun s ↦ ZMod.val_cast_of_lt (h.y _ z.isLt _ s.isLt _ j.isLt _ k.isLt).1
  refine ⟨fun acc ↦ ?_,fun acc c hc ↦ ?_⟩
  · rw [result_dot (table z) h.inner_le hx hy,xs,ys]
    unfold answer
    rw [acc]
    rfl
  · rw [result_gates (table z) h.inner_le hx hy hc,xs,ys,
      ZMod.val_cast_of_lt (h.vadd acc _ z.isLt _ i.isLt _ j.isLt _ k.isLt).1]
    unfold answer
    rw [acc]
    rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product.Job

import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Transform

/-!
# The word stored by the postlude of raw_matrix_mul_kernel

Instructions 1292 to 1369 fold the four partial sums left at the CTA barrier and, when
`accumulate` is set, the addend loaded from the output buffer. The stored word is
`result`, with the addend replaced by zero on the path without `accumulate`. This file
identifies it with the residue of the dot product, with the CUDA model `Dot.run`, with
`Table.inner` over `ZMod p` and with the value of the NAND accumulator `Gates.dot`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

open Cslib PtxSym Transform Finset
open SigabaNeo.Fixed.Unsigned (U64 Context)

variable {p m : ℕ} {x y : Fin m → ℕ} {v : ℕ}

/-- The word written by thread row `0`: the four partial sums plus the addend `v`, which
is zero when the kernel does not accumulate. -/
def result (p : ℕ) {m : ℕ} (x y : Fin m → ℕ) (v : ℕ) : ℕ :=
  (Dot.slice p x y 0 + Dot.slice p x y 1 + Dot.slice p x y 2 + Dot.slice p x y 3 + v) % p

/-- The stored word is the residue of the dot product plus the addend. -/
theorem result_eq (hp : 1 < p) (hp' : p < 2 ^ 31) (hm : m ≤ 196)
    (hx : ∀ j, x j < p) (hy : ∀ j, y j < p) (v : ℕ) :
    result p x y v = ((∑ j, x j * y j) + v) % p := by
  rw [← Dot.sum_slices]
  simp only [result, Dot.slice_eq hp hp' hm hx hy, sum_range_succ, sum_range_zero,
    Nat.zero_add]
  exact ((((Nat.mod_modEq _ p).add (Nat.mod_modEq _ p)).add (Nat.mod_modEq _ p)).add
    (Nat.mod_modEq _ p)).add_right v

/-- The stored word is canonical. -/
theorem result_lt (hp : 0 < p) (x y : Fin m → ℕ) (v : ℕ) : result p x y v < p :=
  Nat.mod_lt _ hp

/-- With a canonical addend the stored word is the output of the CUDA model. -/
theorem result_run (hp : 1 < p) (hp' : p < 2 ^ 31) (hm : m ≤ 196)
    (hx : ∀ j, x j < p) (hy : ∀ j, y j < p) (hv : v < p) :
    result p x y v = Dot.run p x y v := by
  rw [result_eq hp hp' hm hx hy, Dot.run_eq_mod hp hp' hm hx hy hv]

/-- Without `accumulate` the stored word is the folded product of the CUDA model. -/
theorem result_product (hp : 1 < p) (hp' : p < 2 ^ 31) (hm : m ≤ 196)
    (hx : ∀ j, x j < p) (hy : ∀ j, y j < p) :
    result p x y 0 = Dot.product p x y := by
  rw [result_eq hp hp' hm hx hy, Dot.product_eq hp hp' hm hx hy, Nat.add_zero]

/-- The postlude on both settings of `accumulate`. -/
theorem result_select (hp : 1 < p) (hp' : p < 2 ^ 31) (hm : m ≤ 196)
    (hx : ∀ j, x j < p) (hy : ∀ j, y j < p) (hv : v < p) (acc : Bool) :
    result p x y (if acc then v else 0) =
      if acc then Dot.run p x y v else Dot.product p x y := by
  cases acc
  · rw [ite_eq_right Bool.false_ne_true, ite_eq_right Bool.false_ne_true]
    exact result_product hp hp' hm hx hy
  · rw [ite_eq_left rfl, ite_eq_left rfl]
    exact result_run hp hp' hm hx hy hv

/-- The stored word is the dot product plus the addend in `ZMod p`. -/
theorem result_cast (hp : 1 < p) (hp' : p < 2 ^ 31) (hm : m ≤ 196)
    (hx : ∀ j, x j < p) (hy : ∀ j, y j < p) (v : ℕ) :
    (result p x y v : ZMod p) = (∑ j, (x j : ZMod p) * y j) + v := by
  rw [result_eq hp hp' hm hx hy, ZMod.natCast_mod]
  push_cast
  rfl

/-! ## Matrix arithmetic over `ZMod p` -/

section Field
variable [Fact p.Prime] (t : Table p)

include t in
/-- On the canonical words of field elements the stored word is `Table.inner`. -/
theorem result_inner (hm : m ≤ 196) (x y : Fin m → ZMod p) (a : ZMod p) :
    result p (fun i ↦ (x i).val) (fun i ↦ (y i).val) a.val = (Table.inner x y a).val := by
  rw [t.inner_val hm, result_run (by have := t.valid; omega) t.small hm
    (fun i ↦ (x i).val_lt) (fun i ↦ (y i).val_lt) a.val_lt]

include t in
/-- The stored word is the canonical word of the dot product plus the addend. -/
theorem result_val (hm : m ≤ 196) (x y : Fin m → ZMod p) (a : ZMod p) :
    result p (fun i ↦ (x i).val) (fun i ↦ (y i).val) a.val = ((∑ i, x i * y i) + a).val := by
  rw [result_inner t hm, t.inner_eq hm]

include t in
/-- Without `accumulate` the stored word is the canonical word of the dot product. -/
theorem result_plain (hm : m ≤ 196) (x y : Fin m → ZMod p) :
    result p (fun i ↦ (x i).val) (fun i ↦ (y i).val) 0 = (∑ i, x i * y i).val := by
  simpa only [ZMod.val_zero, add_zero] using result_val t hm x y 0

/-! ## The NAND accumulator -/

variable {C : Context} {r : C.Input} {a b : Fin m → U64 C} {c : U64 C}
  {f g : Fin m → ZMod p} {e : ZMod p}

include t in
/-- The NAND accumulator followed by the modular adder carries the stored word. -/
theorem result_gates (hm : m ≤ 196) (hx : ∀ i, Gates.Holds r (a i) (f i))
    (hy : ∀ i, Gates.Holds r (b i) (g i)) (hc : Gates.Holds r c e) :
    (Rns.addMod (UInt64.ofNat p) (Gates.dot p m a b) c).value r =
      UInt64.ofNat (result p (fun i ↦ (f i).val) (fun i ↦ (g i).val) e.val) := by
  rw [result_val t hm]
  exact Gates.plus t (Gates.dot_eq t hx hy) hc

include t in
/-- Without `accumulate` the NAND accumulator alone carries the stored word. -/
theorem result_dot (hm : m ≤ 196) (hx : ∀ i, Gates.Holds r (a i) (f i))
    (hy : ∀ i, Gates.Holds r (b i) (g i)) :
    (Gates.dot p m a b).value r =
      UInt64.ofNat (result p (fun i ↦ (f i).val) (fun i ↦ (g i).val) 0) := by
  rw [result_plain t hm]
  exact Gates.dot_eq t hx hy

end Field

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Product

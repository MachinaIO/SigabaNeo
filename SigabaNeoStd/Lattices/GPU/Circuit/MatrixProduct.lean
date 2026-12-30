import SigabaNeoStd.Lattices.GPU.Circuit.Instructions
import SigabaNeoStd.Lattices.GPU.Run.MulRun

/-! Both paths of the mxx word matrix product. The number of terms is public.
Zero selects the gadget column. Positive lengths select the strided negacyclic sum. -/
namespace SigabaNeo.Lattices.GPU.WordOps
open Fixed.Unsigned (Word U64 Context)
open PtxSym

structure Product where
  shape : MulShape
  terms : ℕ
  m0 : UInt64
  r0 : UInt64
  m1 : UInt64
  r1 : UInt64

namespace Product

variable {n na ns : ℕ} {C : Context}

def params (p : Product) (n : ℕ) : List UInt64 :=
  [UInt64.ofNat n, UInt64.ofNat p.shape.e, UInt64.ofNat (2^p.shape.e - 1), UInt64.ofNat p.terms,
    UInt64.ofNat p.shape.A, UInt64.ofNat p.shape.R, UInt64.ofNat p.shape.J, p.m0, p.r0, p.m1, p.r1]

def Valid (p : Product) (n na ns : ℕ) : Prop :=
  n < 2^32 ∧ 8*na + 8*ns + 8*n + 11*8 + (68*1024*1024 + 72) < 2^47 ∧
  if p.terms = 0 then ∀ k < n, k / 2^11 / 12 < ns else
    p.terms ≤ 1024 ∧ 0 < p.shape.e ∧ p.shape.e ≤ 11 ∧ p.shape.A < 2^26 ∧
    p.shape.R < 2^26 ∧ p.shape.J < 2^26 ∧
    (∀ k < n, ∀ t < p.terms, p.shape.word k + 2 * wrapIdx (p.shape.coeff k) t < na) ∧
    ∀ k < n, ∀ t < p.terms, p.shape.bit k + t < ns

def accumulate (a s : Wires C) (m : UInt64) (i j k : ℕ) : ℕ → U64 C
  | 0 => .lit 0
  | t+1 =>
    let v := a (i + 2 * wrapIdx k t)
    let u := if k < t then (Word.lit m).sub v else v
    (u.mul (s (j+t))).add (accumulate a s m i j k t)

theorem accumulate_value (a s : Wires C) (x : C.Input) (m : UInt64) (i j k t : ℕ) :
    (accumulate a s m i j k t).value x =
    mulAcc (fun l => (a l).value x) (fun l => (s l).value x) m i j k t := by
  induction t with
  | zero => exact Word.value_lit 0 x
  | succ t ih =>
    by_cases h : k < t <;>
      simp only [accumulate, mulAcc, mulTerm, h, ↓reduceIte, Word.value_add, Word.value_sub,
        Word.value_mul, Word.value_lit, ih]

def product (p : Product) (a s : Wires C) (k : ℕ) : U64 C :=
  let m := pick k p.m0 p.m1
  let r := pick k p.r0 p.r1
  let z := accumulate a s (shl64 m 16) (p.shape.word k) (p.shape.bit k) (p.shape.coeff k) p.terms
  z.sub ((z.high (.lit r)).mul (.lit m))

theorem product_value (p : Product) (a s : Wires C) (x : C.Input) (k : ℕ) :
    (p.product a s k).value x = mulWord p.shape p.terms p.m0 p.r0 p.m1 p.r1
      (fun l => (a l).value x) (fun l => (s l).value x) k := by
  simp only [product, Word.value_sub, Word.value_mul, Word.value_lit, value_hi, accumulate_value]
  rfl

def gadget (side : U64 C) (s : Wires C) (k : ℕ) : U64 C :=
  let t := k / 2^11 % 12
  let first : UInt64 := if UInt64.ofNat k &&& 2046 = 0 then 1 else 0
  let b := (s (k / 2^11 / 12)).bitAnd (bitOr side (.lit first))
  let own := (side.add (.lit 1)).add (.lit (maskBit 63 t))
  let odd := UInt64.ofNat k + 1 + maskBit 3640 t
  shl ((b.bitAnd own).bitAnd (.lit odd)) (powBits t)

theorem gadget_value (side : U64 C) (s : Wires C) (x : C.Input) (k : ℕ) :
    (gadget side s k).value x = gadWord (side.value x) (fun l => (s l).value x) k := by
  simp only [gadget, Word.value_bitAnd, value_bitOr, Word.value_add, Word.value_lit, value_shl]
  unfold gadWord
  have h : (if UInt64.ofNat k &&& 2046 = 0 then (1 : UInt64) else 0) =
      (if (if UInt64.ofNat k &&& UInt64.ofNat 2046 = UInt64.ofNat 0 then (1 : UInt64)
          else 0) = 0 then UInt64.ofNat 0 else UInt64.ofNat 1) := by
    change (if UInt64.ofNat k &&& 2046 = 0 then (1 : UInt64) else 0) =
      (if (if UInt64.ofNat k &&& 2046 = 0 then (1 : UInt64) else 0) = 0 then 0 else 1)
    split <;> decide
  rw [h]
  rfl

end Product

variable {n na ns : ℕ}

def matrixMul (p : Product) (hn : 0 < n) (ha : 0 < na) (hs : 0 < ns) :=
  binaryCircuit ⟨"MatrixMul", by decide⟩ ha hs hn fun a s k =>
    if p.terms = 0 then Product.gadget (a 0) s k else p.product a s k

def matrixMulGPU (p : Product) (hn : 0 < n) (ha : 0 < na) (hs : 0 < ns) :=
  binaryKernel ha hs hn matrixMulArt (p.params n) fun a s k =>
    if p.terms = 0 then gadWord (a 0) s k else mulWord p.shape p.terms p.m0 p.r0 p.m1 p.r1 a s k

theorem matrixMul_correct (p : Product) (hn : 0 < n) (ha : 0 < na) (hs : 0 < ns)
    (hp : p.Valid n na ns) : (matrixMulGPU p hn ha hs).Correct (matrixMul p hn ha hs) := by
  obtain ⟨h, hsize, hp⟩ := hp
  refine binary_correct matrixMul_ptx_decoded hsize ?_ ?_
  · intro a h₀ h₁
    by_cases ht : p.terms = 0
    · simp only [Product.params, ht, ↓reduceIte] at hp ⊢
      exact gad_terminates hn h _ _ _ _ _ _ _ _ _ ha hp a h₀ h₁
    · simp only [ht, ↓reduceIte] at hp ⊢
      obtain ⟨hlt, he, he', hA, hR, hJ, hv, hw⟩ := hp
      exact mul_terminates p.shape hn h (Nat.pos_of_ne_zero ht) hlt he he' hA hR hJ
        p.m0 p.r0 p.m1 p.r1 hv hw a h₀ h₁
  · intro C a s x k _
    split
    · exact Product.gadget_value _ _ _ _
    · exact Product.product_value _ _ _ _ _

end SigabaNeo.Lattices.GPU.WordOps

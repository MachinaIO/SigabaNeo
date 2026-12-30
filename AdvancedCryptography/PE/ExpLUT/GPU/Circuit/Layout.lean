import PE.ExpLUT.GPU.Circuit.Packing
import SigabaNeoStd.Lattices.Automorphism.Basis

namespace AdvancedCryptography.ExpLUT.GPU
open SigabaNeo SigabaNeo.Lattices
open Fixed Cslib Encode
open Fixed.Unsigned (Word Context Flag)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

/-! The two logical preimage inputs are the MSK (including the MPK)
and the evaluated 2 by 2K matrix. The enumeration of every product and
sum type below fixes the serialization order. In particular the output
interleaves short and gadget coordinates within each block. -/

structure Preimage where
  d : RingSpec
  address : ℕ
  mb : ℕ
  layers : ℕ
  box : ℕ
  radius : ℕ
  positive : 0 < box
  bound : 2^box ≤ d.q
  inner : 2*radius < 2^box

namespace Preimage

instance width_ne_zero (d : RingSpec) : NeZero d.k := NeZero.of_pos d.positive

variable (p : Preimage)

abbrev Row := Fin (2^p.address)
abbrev Small := Fin p.mb
abbrev Helper := Fin p.address × Fin 2
abbrev Digit := Fin p.d.k
abbrev Col := Fin 2 × p.Digit
abbrev Tensor := Fin 2 × p.Col × p.Digit
abbrev Beta := p.Small ⊕ p.Digit
abbrev Tail := (p.Row × p.Helper × p.Col) ⊕ p.Col
abbrev Short := (p.Row × p.Small) ⊕ p.Tail
abbrev Gadget := p.Row × p.Digit
abbrev Key := (p.Row × p.Beta) ⊕ p.Tail
abbrev Evaluated := Fin 2 × p.Col
abbrev Master :=
  (Fin 2 × p.Beta) ⊕ (p.Helper × p.Evaluated) ⊕ (Fin p.layers × p.Col) ⊕ p.Evaluated ⊕
  (Fin p.layers × p.Tensor × p.Evaluated) ⊕ (Fin p.address × p.Tensor × p.Evaluated) ⊕
  Fin 2 ⊕ (p.Small × p.Digit)

instance shortEq : DecidableEq p.Short :=
  @instDecidableEqSum _ _ inferInstance inferInstance

instance keyEq : DecidableEq p.Key :=
  @instDecidableEqSum _ _ inferInstance inferInstance

instance masterEq : DecidableEq p.Master :=
  @instDecidableEqSum _ _ inferInstance
    (@instDecidableEqSum _ _ inferInstance
      (@instDecidableEqSum _ _ inferInstance
        (@instDecidableEqSum _ _ inferInstance
          (@instDecidableEqSum _ _ inferInstance
            (@instDecidableEqSum _ _ inferInstance
              (@instDecidableEqSum _ _ inferInstance inferInstance))))))

abbrev inputWidth := p.d.port p.Master
abbrev evalWidth := p.d.port p.Evaluated
abbrev resultWidth := p.d.port p.Key
abbrev ports := [Ty.uint p.inputWidth, Ty.uint p.evalWidth]
abbrev results := [Ty.uint p.resultWidth]

def sourceB (w : p.Small) : p.Master := .inl (0,.inl w)
def sourceH (h : p.Helper) (c : p.Col) : p.Master := .inr (.inl (h,0,c))
def sourceD : p.Master := .inr (.inr (.inr (.inr (.inr (.inr (.inl 0))))))
def sourceT (w : p.Small) (c : p.Digit) : p.Master :=
  .inr (.inr (.inr (.inr (.inr (.inr (.inr (w,c)))))))

def bits := p.box*p.d.size p.Short

theorem bits_pos : 0 < p.bits := by
  unfold bits RingSpec.size
  rw [Enum.length_eq_card]
  exact Nat.mul_pos p.positive (Nat.mul_pos Fintype.card_pos p.d.pos)

def exponent (i : p.Row) := gGen p.d.degree (2^p.address) ^ i.val

def shift (i : p.Row) (h : p.Helper) : p.Row :=
  let e := if h.2 = 0 then 2^h.1.val else 2^p.address - 2^h.1.val
  ⟨(i.val+e)%(2^p.address),Nat.mod_lt _ (by positivity)⟩

/-- One definition of the public row layout for both host data and NAND wires. -/
structure Operations (α : Type*) where
  zero : α
  constant : ℕ → α
  minus : α → α → α
  sigma : ℕ → α → α

def host : Operations p.d.Poly := ⟨0,Nat.cast,(· - ·),aut p.d.degree⟩
def nets {C : Context} : Operations (p.d.PolyNet C) :=
  ⟨p.d.zeroPoly,p.d.constPoly,p.d.subPoly,p.d.signed⟩

variable {α : Type*}

def target (op : Operations α) (m : p.Master → α) (i : p.Row) :=
  if i = 0 then m p.sourceD else op.zero

def matrix (op : Operations α) (m : p.Master → α) (f : p.Evaluated → α) (i : p.Row) :
    p.Short → α
  | .inl (j,w) => if i = j then op.sigma (p.exponent j) (m (p.sourceB w)) else op.zero
  | .inr (.inl (j,h,c)) =>
    op.minus (if i = j then op.sigma (p.exponent j) (m (p.sourceH h c)) else op.zero)
      (if i = p.shift j h then (if 0 = c.1 then op.constant (2^c.2.val) else op.zero) else op.zero)
  | .inr (.inr c) => if i = 0 then f (0,c) else op.zero

def trap (op : Operations α) (m : p.Master → α) (i : p.Row) (w : p.Small) (c : p.Digit) :=
  op.sigma (p.exponent i) (m (p.sourceT w c))

def assemble (x : p.Short → α) (z : p.Gadget → α) : p.Key → α
  | .inl (i,.inl w) => x (.inl (i,w))
  | .inl (i,.inr j) => z (i,j)
  | .inr t => x (.inr t)

variable {C : Context} {r : C.Input}
    {mw : p.Master → p.d.PolyNet C} {fw : p.Evaluated → p.d.PolyNet C}
    {m : p.Master → p.d.Poly} {f : p.Evaluated → p.d.Poly}

theorem target_eval (hm : ∀ j, p.d.Encodes r (mw j) (m j)) (i : p.Row) :
    p.d.Encodes r (p.target p.nets mw i) (p.target p.host m i) := by
  unfold target
  split
  · exact hm _
  · exact p.d.zeroPoly_eval r

theorem matrix_eval (hm : ∀ j, p.d.Encodes r (mw j) (m j))
    (hf : ∀ j, p.d.Encodes r (fw j) (f j)) (i : p.Row) (v : p.Short) :
    p.d.Encodes r (p.matrix p.nets mw fw i v) (p.matrix p.host m f i v) := by
  rcases v with ⟨j,w⟩|⟨j,h,c⟩|c
  · simp only [matrix]
    split
    · exact p.d.signed_eval _ (hm _)
    · exact p.d.zeroPoly_eval r
  · simp only [matrix,nets,host]
    apply RingSpec.Encodes.sub
    · split
      · exact p.d.signed_eval _ (hm _)
      · exact p.d.zeroPoly_eval r
    · split_ifs <;> first | exact p.d.zeroPoly_eval r | exact p.d.constPoly_eval _ _
  · simp only [matrix]
    split
    · exact hf _
    · exact p.d.zeroPoly_eval r

theorem trap_eval (hm : ∀ j, p.d.Encodes r (mw j) (m j)) (i : p.Row) (w : p.Small) (c : p.Digit) :
    p.d.Encodes r (p.trap p.nets mw i w c) (p.trap p.host m i w c) :=
  p.d.signed_eval _ (hm _)

end Preimage

end AdvancedCryptography.ExpLUT.GPU

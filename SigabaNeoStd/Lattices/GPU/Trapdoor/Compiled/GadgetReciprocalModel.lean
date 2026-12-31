import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionFPSteps
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionConvertWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Arithmetic

/-!
# Register words of the directed reciprocals in gadget_kernel

The gadget kernel computes the pair `Double.PTX.denominator a b` twice. Instructions 197
to 216 compute it for the lift, with the public factors `normAt 2 30` and `1`.
Instructions 2666 to 2678 compute it for a digit, with the factors in registers 2256 and
2260. Both blocks convert a factor below `2^64` as a two-word integer whose high word is
zero, so they share the scaled high word `carry`. This file names the register words,
identifies them with the words of `Double.PTX.splitWord` and `Double.PTX.denominator`,
and shows that every binary64 instruction on them is specified and has an exact result.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Reciprocal
open Lachesis Lachesis.Float SigabaNeo.Lattices.GPU.Trapdoor
open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst (convertOp convertDown
  convertUp)
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 2048

variable {a b n : ℕ}

/-- The binary64 word of `2^64`, the immediate that scales the high word. -/
abbrev scale64 : ℕ := 4895412794951729152

/-- The binary64 word of one, the numerator of both reciprocals. -/
abbrev oneWord : ℕ := 4607182418800017408

/-- The public factor of the lift, the immediate of instruction 200. -/
abbrev liftNorm : ℕ := 1537228672809129301

/-- The lift factor is the squared norm of the radix-two gadget vector with 31 entries. -/
theorem liftNorm_eq : Geometric.normAt 2 30 = liftNorm := by decide

theorem liftNorm_pos : 0 < liftNorm ∧ liftNorm < 2^64 := by decide

/-- The zero high word, converted in mode `m` and scaled by `2^64`. -/
def carry (m : Mode) : ℕ := (PTX.alu .mul .rn).apply [fromWord m 0,scale64]

/-- A factor below `2^64`, converted in mode `m` as a two-word integer. -/
def wide (m : Mode) (n : ℕ) : ℕ := (PTX.alu .add m).apply [carry m,fromWord m n]

/-- The product of the two converted factors, rounded in mode `m`. -/
def product (m : Mode) (a b : ℕ) : ℕ := (PTX.alu .mul m).apply [wide m a,wide m b]

/-- The lower and the upper reciprocal of the product of the two factors. -/
def pair (a b : ℕ) : ℕ × ℕ :=
  ((PTX.alu .div .rm).apply [oneWord,product .rp a b],
   (PTX.alu .div .rp).apply [oneWord,product .rm a b])

theorem pair_fst (a b : ℕ) :
    (PTX.alu .div .rm).apply [oneWord,product .rp a b] = (pair a b).1 := rfl

theorem pair_snd (a b : ℕ) :
    (PTX.alu .div .rp).apply [oneWord,product .rm a b] = (pair a b).2 := rfl

/-- The conversion with a zero high word is the two-word conversion of the model. -/
theorem wide_eq (m : Mode) (hn : n < 2^64) : wide m n = splitWord m n := by
  simp only [wide,carry,splitWord,Nat.div_eq_of_lt hn,Nat.mod_eq_of_lt hn]

/-- The register pair is the denominator pair of the model. -/
theorem pair_eq (ha : a < 2^64) (hb : b < 2^64) : pair a b = denominator a b := by
  simp only [pair,product,denominator,wide_eq _ ha,wide_eq _ hb]

theorem carry_lt (m : Mode) : carry m < 2^64 := alu_lt _ _ _

theorem wide_lt (m : Mode) (n : ℕ) : wide m n < 2^64 := alu_lt _ _ _

theorem product_lt (m : Mode) (a b : ℕ) : product m a b < 2^64 := alu_lt _ _ _

theorem pair_lt (a b : ℕ) : (pair a b).1 < 2^64 ∧ (pair a b).2 < 2^64 :=
  ⟨alu_lt _ _ _,alu_lt _ _ _⟩

/-- Both scaled high words are exact. -/
theorem carry_exact : Exact (carry .rm) ∧ Exact (carry .rp) := by
  have z : (0:ℕ) < 2^64 := by decide
  have h := fromWord_eq z
  have ds := (Span.int z).rnd
  have t : Span 0 64 ((2:ℝ)^64) := Or.inr (by norm_num)
  have c : Represents false scale64 ((2:ℝ)^((64:ℕ):ℤ)) :=
    ⟨2^52,12,by decide +kernel,by norm_num⟩
  exact ⟨⟨_,_,scale_pow h.1 c (by
      rw [zpow_natCast]
      exact (ds.1.prod t).range (by decide) (by decide))⟩,
    ⟨_,_,scale_pow h.2 c (by
      rw [zpow_natCast]
      exact (ds.2.prod t).range (by decide) (by decide))⟩⟩

/-- The two conversions of a word are specified and both two-word sums are exact. -/
structure Split (n : ℕ) : Prop where
  down : (convertOp .rm).unspec [n] = none
  up : (convertOp .rp).unspec [n] = none
  downLt : fromWord .rm n < 2^64
  upLt : fromWord .rp n < 2^64
  lower : Exact (wide .rm n)
  upper : Exact (wide .rp n)

theorem split (hn : n < 2^64) : Split n := by
  obtain ⟨d₁,d₂,-,-⟩ := convertDown hn
  obtain ⟨u₁,u₂,-,-⟩ := convertUp hn
  have p := splitWord_eq (hn.trans (by decide))
  refine ⟨d₁,u₁,d₂,u₂,?_,?_⟩
  · rw [wide_eq _ hn]
    exact ⟨_,_,p.1⟩
  · rw [wide_eq _ hn]
    exact ⟨_,_,p.2⟩

/-- Both directed products and both directed reciprocals are exact. -/
structure Words (a b : ℕ) : Prop where
  first : Split a
  second : Split b
  lowProduct : Exact (product .rm a b)
  highProduct : Exact (product .rp a b)
  lower : Exact (pair a b).1
  upper : Exact (pair a b).2

theorem words (ha : 0 < a ∧ a < 2^64) (hb : 0 < b ∧ b < 2^64) : Words a b := by
  have a' : a < 2^128 := ha.2.trans (by decide)
  have b' : b < 2^128 := hb.2.trans (by decide)
  have al := splitWord_eq a'
  have bl := splitWord_eq b'
  have l := (Span.split a').1.prod (Span.split b').1
  have u := (Span.split a').2.prod (Span.split b').2
  have ml := (mul al.1 bl.1 (l.range (by decide) (by decide))).1
  have mu := (mul al.2 bl.2 (u.range (by decide) (by decide))).2
  obtain ⟨e,-,-⟩ := denominator_eq ⟨ha.1,a'⟩ ⟨hb.1,b'⟩
  refine ⟨split ha.2,split hb.2,?_,?_,?_,?_⟩
  · rw [product,wide_eq _ ha.2,wide_eq _ hb.2]
    exact ⟨_,_,ml⟩
  · rw [product,wide_eq _ ha.2,wide_eq _ hb.2]
    exact ⟨_,_,mu⟩
  · rw [pair_eq ha.2 hb.2]
    exact ⟨_,_,e.1⟩
  · rw [pair_eq ha.2 hb.2]
    exact ⟨_,_,e.2⟩

/-- The register pair reads the two outward reciprocals of the factored denominator, the
same endpoints that `Double.PTX.gadget` multiplies with the squared distance. -/
theorem pair_spec (ha : 0 < a ∧ a < 2^64) (hb : 0 < b ∧ b < 2^64) :
    let l := down (Double.split down a * Double.split down b)
    let u := up (Double.split up a * Double.split up b)
    Pair (pair a b) (down (1/u),up (1/l)) ∧
      Span 260 4 (down (1/u)) ∧ Span 260 4 (up (1/l)) := by
  rw [pair_eq ha.2 hb.2]
  exact denominator_eq ⟨ha.1,ha.2.trans (by decide)⟩ ⟨hb.1,hb.2.trans (by decide)⟩

/-- The scalar filter input built from the register pair is the input of the model. -/
theorem gadget_eq {d k : ℕ} (ha : a < 2^64) (hb : b < 2^64) :
    let r := based (splitWord .rm d) (splitWord .rp d) k
    ((PTX.alu .mul .rm).apply [r.1,(pair a b).1],(PTX.alu .mul .rp).apply [r.2,(pair a b).2]) =
      PTX.gadget d a b k := by
  rw [pair_eq ha hb]
  rfl

open SigabaNeo.Lattices.GPU.Trapdoor.Gates.Binary in
/-- The public constants of the arithmetic circuit carry the same two reciprocals. -/
theorem public_eq {C : SigabaNeo.Fixed.Unsigned.Context} (ha : 0 < a ∧ a < 2^64)
    (hb : 0 < b ∧ b < 2^64) (r : C.Input) :
    let l := down (Double.split down a * Double.split down b)
    let u := up (Double.split up a * Double.split up b)
    Has r (publicValue (C := C) (pair a b).1) (down (1/u)) ∧
      Has r (publicValue (C := C) (pair a b).2) (up (1/l)) := by
  obtain ⟨cw,p,q⟩ := pair_spec ha hb
  exact ⟨publicValue_eq cw.1 (p.range (by decide) (by decide)) r,
    publicValue_eq cw.2 (q.range (by decide) (by decide)) r⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Reciprocal

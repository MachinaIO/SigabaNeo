import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillRoute
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillBlock
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Columns
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionSquares
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Cost

/-!
# The refinement words as the mathematical acceptance interval

The raw `Input` of the refill launch only describes memory. `Model` adds
the invariant kept between launches: the saved accumulator is the exact
sum after the previous round and the saved tail is its contraction.
`Partials` says that the eleven columns hold the tile sums of the dot
products with the current digit planes. Under both, the new accumulator
is the exact sum of round `k`, the operand is its Q32.224 word, and the
two endpoints are `Decision.interval` at `k`. The compiled operand drops
exactly 64 low bits, so the digit base must have `Decision.shift b = 0`.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

open DecisionFirst (Request)
open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile
open SigabaNeo.Fixed.Unsigned (Context)
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix

set_option maxRecDepth 8192
set_option exponentiation.threshold 1024

noncomputable section

variable {key draw work : Buffer} {k : ℕ} {heap : List Alloc} {a : Request} {f : Data}
variable {b w : ℕ} {pub : Public w} {t : Secret w} {p : Generated.Coordinates w}

/-- The integer image `Xᵀ p` of a proposal. -/
abbrev image (t : Secret w) (p : Generated.Coordinates w) : Gates.DigitVector w :=
  (flatFin (rowX t))ᵀ *ᵥ p

/-- The eleven digit planes entering the dot products of round `k`. -/
abbrev planes (b : ℕ) (t : Secret w) (p : Generated.Coordinates w) (k : ℕ) :=
  Planes.state (flatFin (rowX t)) (Decision.shift b) (image t p) k

/-- What the previous launches leave for round `k`. The first launch did
not saturate, and the workspace holds the exact sum and the tail of
round `k-1`. The key holds the Gram row bound. -/
structure Model (b : ℕ) (t : Secret w) (p : Generated.Coordinates w) (k : ℕ) (f : Data)
    (a : Request) : Prop where
  base : Decision.shift b = 0
  first : Decision.word (Gates.leading b t p) < 64 * 2^224
  row : a.row = rowBound (flatFin (rowX t))
  sum : BitVec.ofNat 352 f.sum = Gates.accumulated b t p (k-1)
  tail : f.tail = tailWord (Decision.word (Gates.leading b t p)) (rowBound (flatFin (rowX t))) (k-1)

/-- The output of the dot kernel: each of the 124 physical tiles of column
`j` holds its part of the product of the image with plane `j` of round `k`. -/
def Partials (b : ℕ) (t : Secret w) (p : Generated.Coordinates w) (k : ℕ) (f : Data) : Prop :=
  ∀ j < 11, ∀ i < 124, f.parts j i = tile (fun c => image t p c * planes b t p k j c) i

/-- A sharper form of `Decision.interval_fits`: the upper endpoint leaves
24 spare bits, as required before the cutoff routine is entered. -/
theorem interval_hi_lt {n m : ℕ} {X : Integral m n} {scale : ℕ} {p : ZV m}
    (hr : rowBound X ≤ 2^35) (hs : scale ≤ 30) (hn : n ≤ 2^16)
    (hd : Decision.firstTerm (scaledImage (realM X) scale (realV p)) ≤ 64)
    {k : ℕ} (hk : k ≤ 224) : (Decision.interval X scale p k).hi < 2^232 := by
  obtain ⟨hl,-,-,-⟩ := Decision.interval_spec hr hs hn hd hk
  have hc := (Decision.cost_bounds hr p scale).2
  have hn0 : 0 ≤ Decision.firstTerm (scaledImage (realM X) scale (realV p)) :=
    div_nonneg (sq_nonneg' _) (by positivity)
  have bound (c : ℕ) (x : ℕ) (h : Decision.value x ≤ c) : x ≤ c * 2^224 := by
    have h' : (x:ℝ) ≤ c * 2^224 := (div_le_iff₀ (by positivity)).mp h
    exact_mod_cast h'
  have hlo := bound 128 _ (by push_cast; linarith)
  have hw := bound 64 _ (by push_cast; exact (Decision.value_word hn0).trans hd)
  have ht := Decision.tail_le hr
    (Decision.word (Decision.firstTerm (scaledImage (realM X) scale (realV p)))) k
  have sum (u l y : ℕ) (hu : u - 256 ≤ (128:ℕ) * 2^224) (hl : l ≤ (64:ℕ) * 2^224)
      (hy : y ≤ l + 2) : u + y + 256 < 2^232 := by omega
  exact sum _ _ _ hlo hw ht

section Generated

variable (gen : Generated b pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b)
include gen hp

theorem product_le (k j : ℕ) (c : Fin (flatRows (Fin w) 1024)) :
    |image t p c * planes b t p k j c| ≤ 2^100 := by
  have hv := Gates.image_fits (Lifting.image_bound gen hp) c
  have ha := (Planes.fits_state (rowBound_le gen) (Decision.shift_le b)
    (Lifting.image_bound gen hp) k).plane j c
  rw [abs_mul]
  exact (mul_le_mul hv ha (abs_nonneg _) (by norm_num)).trans (by norm_num)

/-- The block reduction of column `j` is the dot product with plane `j`. -/
theorem Input.column (h : Input key draw work k heap f a) (hw : w ≤ 31)
    (parts : Partials b t p k f) {j : ℕ} (hj : j < 11) :
    Reduction.block (f.parts j) = image t p ⬝ᵥ planes b t p k j := by
  have e : f.parts j = tile (fun c => image t p c * planes b t p k j c) := by
    funext i
    by_cases hi : i < 124
    · exact parts j hj i hi
    · rw [h.pad j i (by omega),tile,Reduction.pairSum,ite_eq_right]
      unfold Reduction.tileCount
      omega
  rw [e]
  exact Reduction.sum_order (Gates.cellOrder w) _ (by omega) (product_le gen hp k j)

/-- The eleven shifted reductions add the dot product with the unpacked iterate. -/
theorem Input.columns (h : Input key draw work k heap f a) (hw : w ≤ 31)
    (parts : Partials b t p k f) :
    ∑ j ∈ Finset.range 11, Reduction.block (f.parts j) * 2^(24*j) =
      image t p ⬝ᵥ Planes.unpack (planes b t p k) := by
  rw [Finset.sum_congr rfl fun j hj => by
    rw [h.column gen hp hw parts (Finset.mem_range.mp hj)]]
  simp only [dotProduct,Planes.unpack,Planes.planeSum,Finset.sum_mul,Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => mul_assoc _ _ _

end Generated

theorem Input.acc_cast (h : Input key draw work k heap f a) :
    (f.acc 11 : ℤ) =
      (f.sum + ∑ j ∈ Finset.range 11, Reduction.block (f.parts j) * 2^(24*j)) % 2^352 := by
  rw [Data.acc,h.total_eq]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))

theorem Input.acc_lt (h : Input key draw work k heap f a) : f.acc 11 < 2^352 := by
  have e := h.acc_cast
  have lt := Int.emod_lt_of_pos
    (f.sum + ∑ j ∈ Finset.range 11, Reduction.block (f.parts j) * 2^(24*j))
    (by norm_num : (0:ℤ) < 2^352)
  omega

/-- The accumulator of round `k`, from any proof that the eleven shifted
reductions represent the dot product modulo `2^352`. -/
theorem Model.accumulated_of_dot (m : Model b t p k f a) (h : Input key draw work k heap f a)
    (dot : BitVec.ofInt 352 (∑ j ∈ Finset.range 11, Reduction.block (f.parts j) * 2^(24*j)) =
      BitVec.ofInt 352 (image t p ⬝ᵥ Planes.unpack (planes b t p k))) :
    BitVec.ofNat 352 (f.acc 11) = Gates.accumulated b t p k := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by have := h.round.1; omega⟩
  have sum := m.sum
  rw [Nat.add_sub_cancel] at sum
  have mod (x : ℤ) : BitVec.ofInt 352 (x % 2^352) = BitVec.ofInt 352 x := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_ofInt,BitVec.toNat_ofInt]
    congr 1
    exact Int.emod_emod_of_dvd _ (dvd_refl _)
  rw [← BitVec.ofInt_natCast,h.acc_cast,mod,BitVec.ofInt_add,BitVec.ofInt_natCast,sum,dot,
    Gates.accumulated,← BitVec.ofInt_add]
  simp only [Gates.accumulated,Accumulator.exactSum]
  rw [Finset.sum_range_succ _ (j+1)]

section Generated

variable (gen : Generated b pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b)
include gen hp

/-- The accumulator of round `k` from the tile partials of the dot kernel. -/
theorem Model.accumulated (m : Model b t p k f a) (h : Input key draw work k heap f a)
    (hw : w ≤ 31) (parts : Partials b t p k f) :
    BitVec.ofNat 352 (f.acc 11) = Gates.accumulated b t p k :=
  m.accumulated_of_dot h (congrArg _ (h.columns gen hp hw parts))

/-- The same from the circuit register that the dot kernel is proved to compute. -/
theorem Model.accumulated_of_inner {C : Context} {r : C.Input} {v : Gates.VectorReg C 80 w}
    {y : Gates.VectorReg C 264 w} (m : Model b t p k f a) (h : Input key draw work k heap f a)
    (hv : v.bits r = Gates.vectorBits 80 (image t p))
    (hy : y.bits r = Gates.iterationBits b t p k)
    (dot : (Gates.inner v y).bits r =
      BitVec.ofInt 352 (∑ j ∈ Finset.range 11, Reduction.block (f.parts j) * 2^(24*j))) :
    BitVec.ofNat 352 (f.acc 11) = Gates.accumulated b t p k := by
  have hm := Lifting.image_bound gen hp
  exact m.accumulated_of_dot h (dot.symm.trans (Gates.inner_eq hv hy (Gates.image_fits hm)
    (Planes.fits_state (rowBound_le gen) (Decision.shift_le b) hm k).value))

/-- The eleven words after the last update are the signed buffer of the model. -/
theorem Input.acc_buffer (h : Input key draw work k heap f a)
    (acc : BitVec.ofNat 352 (f.acc 11) = Gates.accumulated b t p k) :
    (f.acc 11 : ℤ) = Accumulator.buffer b (flatFin (rowX t)) p k := by
  have e := congrArg BitVec.toNat acc
  rw [BitVec.toNat_ofNat,Nat.mod_eq_of_lt h.acc_lt,Gates.accumulated,BitVec.toNat_ofInt] at e
  rw [Accumulator.buffer_eq (Lifting.column_generated gen) (coordinates_le gen) (rowBound_le gen)
    (Lifting.proposal_bound hp) (Lifting.image_bound gen hp),e]
  exact Int.toNat_of_nonneg (Int.emod_nonneg _ (by norm_num))

/-- The comparison operand is the Q32.224 floor of the partial cost. -/
theorem Model.operand_eq (m : Model b t p k f a) (h : Input key draw work k heap f a)
    (acc : BitVec.ofNat 352 (f.acc 11) = Gates.accumulated b t p k) :
    operand (f.acc 11) = Decision.word (Gates.costAt b t p k) := by
  have hz : 0 ≤ Gates.costAt b t p k :=
    Gates.costAt_nonneg gen (Gates.leading_le t p m.first) h.round.2
  refine Eq.trans ?_ (Accumulator.read_eq (Lifting.column_generated gen) (coordinates_le gen)
    (rowBound_le gen) (Lifting.proposal_bound hp) (Lifting.image_bound gen hp) h.round.2 hz)
  rw [Accumulator.read,Accumulator.readWord,← h.acc_buffer gen hp acc,Int.toNat_natCast,m.base]
  rfl

omit gen hp in
/-- The contracted tail of round `k`. Round one already used the doubled bound. -/
theorem Model.span_eq (m : Model b t p k f a) (h : Input key draw work k heap f a) :
    span f a =
      tailWord (Decision.word (Gates.leading b t p)) (rowBound (flatFin (rowX t))) k := by
  obtain ⟨j,rfl⟩ : ∃ j, k = j+1 := ⟨k-1,by have := h.round.1; omega⟩
  rw [span,m.tail,m.row]
  rfl

/-- Both compiled endpoints are those of the mathematical test at round `k`. -/
theorem Model.interval_eq (m : Model b t p k f a) (h : Input key draw work k heap f a)
    (acc : BitVec.ofNat 352 (f.acc 11) = Gates.accumulated b t p k) :
    interval (f.acc 11) f a = Decision.interval (flatFin (rowX t)) (Decision.shift b) p k := by
  have word := m.operand_eq gen hp h acc
  have tail := m.span_eq h
  unfold interval lower upper
  rw [word,tail]
  exact rfl

/-- The upper endpoint is below `2^232`, as the compiled filter requires. -/
theorem Model.upper_lt (m : Model b t p k f a) (h : Input key draw work k heap f a)
    (acc : BitVec.ofNat 352 (f.acc 11) = Gates.accumulated b t p k) :
    upper (f.acc 11) f a < 2^232 := by
  have e : upper (f.acc 11) f a =
      (Decision.interval (flatFin (rowX t)) (Decision.shift b) p k).hi :=
    congrArg Decision.Bounds.hi (m.interval_eq gen hp h acc)
  exact e.trans_lt (interval_hi_lt (rowBound_le gen) (Decision.shift_le b) (coordinates_le gen)
    (Gates.leading_le t p m.first) h.round.2)

omit gen hp in
/-- An undecided round saves its accumulator and tail, which is the
invariant expected by the next launch. -/
theorem Model.next (m : Model b t p k f a) (h : Input key draw work k heap f a)
    (acc : BitVec.ofNat 352 (f.acc 11) = Gates.accumulated b t p k) {g : Data}
    (sum : g.sum = f.acc 11) (tail : g.tail = span f a) : Model b t p (k+1) g a :=
  ⟨m.base,m.first,m.row,by rw [sum,Nat.add_sub_cancel]; exact acc,
    by rw [tail,Nat.add_sub_cancel]; exact m.span_eq h⟩

/-- Functional correctness of the refill operands for an admissible input. -/
theorem Model.sound (m : Model b t p k f a) (h : Input key draw work k heap f a)
    (hw : w ≤ 31) (parts : Partials b t p k f) :
    BitVec.ofNat 352 (f.acc 11) = Gates.accumulated b t p k ∧
    operand (f.acc 11) = Decision.word (Gates.costAt b t p k) ∧
    interval (f.acc 11) f a = Decision.interval (flatFin (rowX t)) (Decision.shift b) p k ∧
    upper (f.acc 11) f a < 2^232 := by
  have acc := m.accumulated gen hp h hw parts
  exact ⟨acc,m.operand_eq gen hp h acc,m.interval_eq gen hp h acc,m.upper_lt gen hp h acc⟩

end Generated

/-- The workspace saved by an undecided first launch in base two is the
invariant of round one. -/
theorem Model.start (gen : Generated 2 pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S 2) {v : ℤ}
    (hv : v = ∑ i, (image t p i) ^ 2) (row : a.row = rowBound (flatFin (rowX t)))
    (first : DecisionFirst.initialWord v < 64 * 2^224)
    (sum : f.sum = v.toNat * 2^208)
    (tail : f.tail = tailWord (DecisionFirst.initialWord v) a.row 0) : Model 2 t p 1 f a := by
  have word := DecisionFirst.squares_word gen hp hv
  have hn := DecisionFirst.squares_nonneg hv
  refine ⟨rfl,?_,row,?_,?_⟩
  · rw [← word]
    exact first
  · rw [sum,← DecisionFirst.squares_accumulated gen hp hv,← BitVec.ofInt_natCast]
    congr 1
    push_cast
    rw [Int.toNat_of_nonneg hn]
  · rw [tail,row,← word]
    rfl

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill

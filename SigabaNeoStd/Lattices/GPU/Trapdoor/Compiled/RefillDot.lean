import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillDotHandoff

/-!
# From the dot launch to the input and the model of the next refinement

For an honest image and honest digit planes of round `k`, the dot launch
leaves exactly the tile sums that `Partials` asks for. Together with the
saved accumulator and tail of round `k-1` and a legal handoff of memory,
the next refill launch receives a raw `Input`, its `Model` and its
`Partials`. Nothing is assumed about a value written by either launch.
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

/-- The tile sums of the eleven products with the planes of round `k`. -/
def dotParts (b : ℕ) (t : Secret w) (p : Generated.Coordinates w) (k j : ℕ) : ℕ → ℤ :=
  tile (fun c => image t p c * planes b t p k j c)

theorem partials_dot (sum tail : ℕ) : Partials b t p k ⟨sum,tail,dotParts b t p k⟩ :=
  fun _ _ _ _ => rfl

/-- The model only constrains the saved accumulator and tail. -/
theorem Model.congr (m : Model b t p k f a) {g : Data} (sum : g.sum = f.sum)
    (tail : g.tail = f.tail) : Model b t p k g a :=
  ⟨m.base,m.first,m.row,by rw [sum]; exact m.sum,by rw [tail]; exact m.tail⟩

theorem Model.radius (gen : Generated b pub t) (m : Model b t p k f a) : a.row ≤ 2^35 := by
  rw [m.row]
  exact rowBound_le gen

theorem Model.limit (gen : Generated b pub t) (m : Model b t p k f a) : f.tail < 2^256 := by
  have le := Decision.tail_le (rowBound_le gen) (Decision.word (Gates.leading b t p)) (k-1)
  have first := m.first
  rw [m.tail]
  have top : (64:ℕ) * 2^224 + 2 ≤ 2^256 := by norm_num
  omega

section Generated

variable (gen : Generated b pub t) (hp : ∀ i, |(p i : ℝ)| ≤ 8*S b)
include gen hp

/-- The physical columns left by the dot launch are the partials of round `k`. -/
theorem Dot.columns (hw : w = 31) {x : Dot.Data} (h : Dot.Input 2 31 draw work heap x)
    (hx : ∀ i : Fin (w*1024), x.image i.val = image t p (Gates.cellOrder w i))
    {bits : BitVec (264*(w*1024))}
    (ha : Digits.Represents 2 work (Dot.machine 2 31 draw work heap).init (planes b t p k) bits)
    {z : State (Dot.Id 31)}
    (go : Output (Dot.machine 2 31 draw work heap) (Dot.writes 2 31 work) (Dot.memory 2 31 work x) z) :
    (∀ j < 11, ∀ i < 124, available work z.mem (349184+(124*j+i)) (dotParts b t p k j i)) ∧
    (∀ j i, 124 ≤ i → dotParts b t p k j i = 0) ∧ ∀ j i, |dotParts b t p k j i| ≤ 2^108 := by
  subst w
  exact ⟨fun _ hj => Dot.column h (Gates.image_fits (Lifting.image_bound gen hp)) hx ha go hj,
    fun j i hi => tile_zero (w := 31) (fun c => image t p c * planes b t p k j c) (k := i) hi,
    fun j i => Reduction.partial_bound (fun c => product_le gen hp k j (Gates.cellOrder 31 c)) i⟩

/-- The eleven shifted reductions are the 352-bit inner product register. -/
theorem Input.inner (h : Input key draw work k heap f a) (hw : w ≤ 31)
    (parts : Partials b t p k f) {C : Context} {r : C.Input} {v : Gates.VectorReg C 80 w}
    {y : Gates.VectorReg C 264 w} (hv : v.bits r = Gates.vectorBits 80 (image t p))
    (hy : y.bits r = Gates.iterationBits b t p k) :
    (Gates.inner v y).bits r =
      BitVec.ofInt 352 (∑ j ∈ Finset.range 11, Reduction.block (f.parts j) * 2^(24*j)) := by
  have hm := Lifting.image_bound gen hp
  rw [h.columns gen hp hw parts]
  exact Gates.inner_eq hv hy (Gates.image_fits hm)
    (Planes.fits_state (rowBound_le gen) (Decision.shift_le b) hm k).value

/-- The dot launch of round `k` followed by a legal refill launch. The
previous model `m` may come from `Model.start` or `Model.next`. The
refill receives its raw input, the model with the new partials, and
therefore the mathematical accumulator, operand and interval. -/
theorem fromDot (hw : w = 31) {x : Dot.Data} (h : Dot.Input 2 31 draw work heap x)
    (hx : ∀ i : Fin (w*1024), x.image i.val = image t p (Gates.cellOrder w i))
    {bits : BitVec (264*(w*1024))}
    (ha : Digits.Represents 2 work (Dot.machine 2 31 draw work heap).init (planes b t p k) bits)
    (distinct : key.slot ≠ work.slot) {g : Data} (m : Model b t p k g a) (acc : g.sum < 2^352)
    (saved : Resume key draw work (Dot.machine 2 31 draw work heap).init g.sum g.tail a) :
    ∃ d, decodeEntry dotArt = some d ∧ ∃ z, Result ((Dot.launch 31 draw work heap).prog d) z ∧
    Resume key draw work z.mem g.sum g.tail a ∧
    (∀ j < 11, ∀ i < 124, available work z.mem (349184+(124*j+i)) (dotParts b t p k j i)) ∧
    ∀ next, Carries key draw work z.mem (machine key draw work k next).init →
      Launch key draw work k next →
      let f := Data.mk g.sum g.tail (dotParts b t p k)
      Input key draw work k next f a ∧ Model b t p k f a ∧ Partials b t p k f ∧
      BitVec.ofNat 352 (f.acc 11) = Gates.accumulated b t p k ∧
      operand (f.acc 11) = Decision.word (Gates.costAt b t p k) ∧
      interval (f.acc 11) f a = Decision.interval (flatFin (rowX t)) (Decision.shift b) p k ∧
      upper (f.acc 11) f a < 2^232 ∧
      ∀ e : Data, e.sum = f.acc 11 → e.tail = span f a →
        Model b t p (k+1) e a ∧ e.sum < 2^352 := by
  obtain ⟨z,go⟩ := Dot.execute h
  obtain ⟨arrived,pad,small⟩ := Dot.columns gen hp hw h hx ha go
  have kept := saved.afterDot go h.apart distinct
  refine ⟨_,dot_ptx_decoded,z,go.finished,kept,arrived,?_⟩
  intro next same legal f
  have model : Model b t p k f a := m.congr rfl rfl
  have input : Input key draw work k next f a :=
    legal.input (kept.carry same)
      (fun j hj i hi => same.partial (by omega) (arrived j hj i hi)) pad small
      (m.radius gen) acc (m.limit gen)
  have parts : Partials b t p k f := partials_dot g.sum g.tail
  obtain ⟨sum,word,ends,top⟩ := model.sound gen hp input hw.le parts
  refine ⟨input,model,parts,sum,word,ends,top,fun e hs ht => ⟨model.next input sum hs ht,?_⟩⟩
  rw [hs]
  exact input.acc_lt

end Generated

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill

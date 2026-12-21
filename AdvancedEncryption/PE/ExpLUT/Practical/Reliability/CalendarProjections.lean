import PE.ExpLUT.Practical.Reliability.CalendarProducts
import PE.ExpLUT.Practical.PackedEvalChecks

/-! Public and online DC projections, anchor differences in coefficient order and helper differences in slot order. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
namespace Block
open PackedRing
set_option maxRecDepth 3700

variable (K : PK calendar) (q : PackedEval.Query)

def primary : Half → PolyQ := fun j => dc calendar (K.1 0 firstColumn) j

def dcBlock (X : Memory) := projectTile (some 0) 30 X

theorem dc_block {X : Memory} {u : Big calendar}
    (hx : Enc true (PackedRing.read true X 0) u) (j : Half) :
    Enc false (PackedRing.read false (dcBlock X) j) (dc calendar u j) := by
  have h := hx.projectBatch (f := 0) (w := 30) (d := j.val) (by decide) j.isLt
  simp only [PackedRing.flatten,zero_mul,zero_add] at h
  exact h

def publicDC := twoPass false false (dcBlock (raw true (K.1 0)))

theorem offline_dc : Many (publicDC K) (primary K) :=
  fun j => (dc_block (raw_eq true (K.1 0) firstColumn) j).launch

theorem emitted {big : Bool} {c : ℕ} {b : Fin c → Buffer} {i : Fin c}
    {v : Model big} (h : Spectrum big (b i) v) :
    Spectrum big (PackedRing.read big (allocated big b) i.val) v := by
  apply Spectrum.store
  rw [dite_eq_left i.isLt]
  exact h

def anchorInput := allocated true (PackedEval.anchorSlots K q)
def decodedAnchors := twoPass true true (anchorInput K q)

theorem from_producer (j : Fin calendar.mB) :
    Enc true (PackedRing.read true (decodedAnchors K q) j) ((PackedEval.ciphertext K q).1 j) := by
  apply Spectrum.launch
  exact emitted (b := PackedEval.anchorSlots K q) (i := j) ((PackedEval.producer K q).anchor j)

def fromSlots (A : Fin calendar.mB → Big calendar) :=
  twoPass true true (slots true A)

theorem from_slots (A : Fin calendar.mB → Big calendar) (j : Fin calendar.mB) :
    Enc true (PackedRing.read true (fromSlots A) j) (A j) := (slots_eq true A j).launch

/-- The subtractions on projected ciphertext anchors happen before
the forward transform, unlike the helper subtraction. -/
def anchorBlock :=
  twoPass false false (op false true 0
    (projectTile none 1 (decodedAnchors K q)) (projectTile none 1 (fromSlots (K.1 1))))

def cipherDC :=
  twoPass false false (op false true 0 (dcBlock (decodedAnchors K q)) (dcBlock (fromSlots (K.1 1))))

theorem coefficient_delta {X Y : Memory} {x y : Model false} {p : ℕ}
    (hx : Enc false (PackedRing.read false X p) x)
    (hy : Enc false (PackedRing.read false Y p) y) :
    Enc false (PackedRing.read false (op false true 0 X Y) p) (x-y) := by
  rw [op,← unary_eq,opSlots]
  apply Enc.store
  change Enc false (PackedRing.sub (PackedRing.read false X p) (PackedRing.read false Y p)) _
  intro m hm i
  have h := (hx m hm i).minus (hy m hm i) (valid hm)
  change PackedRing.Rep m _ (PackedRing.cast false hm (x i-y i))
  rw [map_sub]
  exact h

theorem online_dc : Many (cipherDC K q) (deltaD K (PackedEval.ciphertext K q)) :=
  fun j => (coefficient_delta (dc_block (from_producer K q firstColumn) j)
    (dc_block (from_slots (K.1 1) firstColumn) j)).launch

theorem online_anchors : Many (anchorBlock K q) (deltaA K (PackedEval.ciphertext K q)) :=
  fun j => (coefficient_delta (from_producer K q j).downBatch
    (from_slots (K.1 1) j).downBatch).launch

#print axioms online_dc
#print axioms online_anchors
#print axioms from_producer
end Block

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

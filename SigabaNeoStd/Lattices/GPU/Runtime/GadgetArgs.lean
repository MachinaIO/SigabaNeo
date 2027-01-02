import SigabaNeoStd.Lattices.GPU.Runtime.MatrixTerms
import SigabaNeoStd.Lattices.GPU.Runtime.MatrixStart

namespace SigabaNeo.Lattices.GPU.Runtime.MatrixMul.Gadget
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {f : Gadget} {P : Machine (v.call (.gadget f)).Id}
  {L : PtxHeapLayout 2 1} {R W : Loc → Prop} {M : Mem}
  {t : (v.call (.gadget f)).Id} {i k j b x : ℕ}

/-! A gadget column is selected by the side, the message bit, the basis
coordinate and the CRT limb. A selected entry is the indicated power of the
runtime base. -/

def side (f : Gadget) (v : Input) := (v.left (.gadget f)).get 0%2
def tower (v : Input) (i : ℕ) := v.row i/v.terms
def digit (v : Input) (i : ℕ) := v.row i%v.terms
def groupIndex (v : Input) (i : ℕ) := tower v i/v.s.limbs
def msgIndex (v : Input) (i : ℕ) := groupIndex v i/2*v.s.cols+v.col i
def message (f : Gadget) (v : Input) (i : ℕ) := (v.right (.gadget f)).get (msgIndex v i)
def skip (f : Gadget) (v : Input) (i : ℕ) :=
  decide (f.message v i%2 ≠ 1) || decide (groupIndex v i%2 = f.side v)
def active (f : Gadget) (v : Input) (i : ℕ) :=
  if f.skip v i then false
  else if f.side v = 0 ∧ v.s.j i ≠ 0 then false
  else decide (tower v i%v.s.limbs = v.s.limb i)
def root (f : Gadget) (v : Input) (i : ℕ) := f.base (v.s.limb i)%B
def value (f : Gadget) (v : Input) (i : ℕ) :=
  if f.active v i then f.root v i ^ digit v i % v.s.q i else 0

def regs (f : Gadget) (v : Input) (L : PtxHeapLayout 2 1) (i : ℕ) :=
  [(38,i),(40,v.s.count),(46,(v.call (.gadget f)).step),(31,f.side v),(42,neg64 v.s.cols),
   (43,plus (low v.s.limbs 3) 12)] ++ v.shared L
def cycle (f : Gadget) (v : Input) (L : PtxHeapLayout 2 1) : Cycle :=
  ⟨46,1013,314,263,f.regs v L⟩

theorem msgIndex_lt (h : Valid v (.gadget f)) (hi : i < v.s.count) :
    msgIndex v i < (v.right (.gadget f)).count := by
  have le := Nat.le_sub_one_of_lt (h.row hi)
  have b : groupIndex v i/2 < v.groups :=
    Nat.lt_succ_of_le (Nat.div_le_div_right
      (Nat.div_le_div_right (Nat.div_le_div_right le)))
  exact Coord.pack b (h.col i)

def rawPoly (v : Input) (i : ℕ) := divWord i v.s.stride (inverse v.s.stride)
def rawRow (v : Input) (i : ℕ) := divWord (rawPoly v i) v.s.cols (inverse v.s.cols)
def rawTower (v : Input) (i : ℕ) := divWord (rawRow v i) v.terms (inverse v.terms)
def rawSection (v : Input) (i : ℕ) := divWord (rawTower v i) v.s.limbs (inverse v.s.limbs)
def rawIndex (v : Input) (i : ℕ) :=
  plus (remAdd (rawPoly v i) v.s.cols) (low (shr (rawSection v i) 1) v.s.cols)

theorem poly_eq (h : Valid v (.gadget f)) (hi : i < v.s.count) :
    rawPoly v i = v.poly i := div_eq (h.small hi) h.shape.stride h.shape.small.2.2.2.2.1
theorem row_eq (h : Valid v (.gadget f)) (hi : i < v.s.count) :
    rawRow v i = v.row i := by
  rw [rawRow,poly_eq h hi]
  exact div_eq ((h.poly hi).trans h.shape.small.2.2.2.2.2) h.shape.cols h.shape.small.2.1
theorem tower_eq (h : Valid v (.gadget f)) (hi : i < v.s.count) :
    rawTower v i = tower v i := by
  rw [rawTower,row_eq h hi]
  exact div_eq ((h.row hi).trans h.shape.small.1) h.terms h.limitTerms
theorem tower_lt (h : Valid v (.gadget f)) (hi : i < v.s.count) : tower v i < B :=
  (Nat.div_le_self ..).trans_lt ((h.row hi).trans h.shape.small.1)
theorem groupIndex_eq (h : Valid v (.gadget f)) (hi : i < v.s.count) :
    rawSection v i = groupIndex v i := by
  rw [rawSection,tower_eq h hi]
  exact div_eq (tower_lt h hi) h.shape.limbs h.shape.small.2.2.2.1
theorem msgIndex_eq (h : Valid v (.gadget f)) (hi : i < v.s.count) :
    rawIndex v i = msgIndex v i := by
  have b : groupIndex v i < B := (Nat.div_le_self ..).trans_lt (tower_lt h hi)
  rw [rawIndex,poly_eq h hi,groupIndex_eq h hi,shr_eq b (by decide),pow_one,
    remAdd_eq ((h.poly hi).trans h.shape.small.2.2.2.2.2) h.shape.cols h.shape.small.2.1,
    plus_eq,low_eq,Nat.add_mod_mod,Nat.add_comm]
  exact Nat.mod_eq_of_lt ((msgIndex_lt h hi).trans h.right)

end SigabaNeo.Lattices.GPU.Runtime.MatrixMul.Gadget

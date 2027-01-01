import SigabaNeoStd.Lattices.GPU.Run.Raw.Matrix
import SigabaNeoStd.GPU.PTX.Grid.Geometry

namespace SigabaNeo.Lattices.GPU.Concat
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

open Raw

inductive Axis where
  | rows
  | columns
  | diagonal
  deriving DecidableEq

/-- One upstream copy batch. Each operand contributes one entry per limb,
and one y-coordinate is used for each polynomial in the larger window. -/
structure Param where
  axis : Axis
  a : Bool → Dim
  degree : ℕ
  limbs : ℕ
  width : ℕ
  modulus : ℕ → UInt64
  rows : ∀ b, 0 < (a b).rows
  cols : ∀ b, 0 < (a b).cols
  sameRows : axis = .columns → (a false).rows = (a true).rows
  sameCols : axis = .rows → (a false).cols = (a true).cols
  hd : 0 < degree
  hl : 0 < limbs
  hw : width = 4 ∨ width = 8
  gxMax : degree ≤ (2^31-1)*256
  gyMax : ∀ b, (a b).polys ≤ 65535
  gzMax : 2*limbs ≤ 16

namespace Param

variable (p : Param)

def dst : Dim :=
  ⟨(p.a false).rows + if p.axis = .columns then 0 else (p.a true).rows,
   (p.a false).cols + if p.axis = .rows then 0 else (p.a true).cols⟩

def startR (b : Bool) := if b && p.axis != .columns then (p.a false).rows else 0
def startC (b : Bool) := if b && p.axis != .rows then (p.a false).cols else 0

def translate (b : Bool) (v : Cell) : Cell :=
  {v with row := p.startR b + v.row, col := p.startC b + v.col}

def untranslate (b : Bool) (v : Cell) : Cell :=
  {v with row := v.row - p.startR b, col := v.col - p.startC b}

def owner (v : Cell) : Option Bool :=
  if v.row < (p.a false).rows ∧ v.col < (p.a false).cols then some false
  else if p.startR true ≤ v.row ∧ p.startC true ≤ v.col then some true
  else none

abbrev count (b : Bool) := (p.a b).size p.limbs p.degree
abbrev total := p.dst.size p.limbs p.degree
abbrev inside (b : Bool) := (p.a b).contains p.limbs p.degree
abbrev valid := p.dst.contains p.limbs p.degree

theorem count_pos (b : Bool) : 0 < p.count b :=
  Nat.mul_pos (Nat.mul_pos p.hl (Nat.mul_pos (p.rows b) (p.cols b))) p.hd

theorem total_pos : 0 < p.total :=
  Nat.mul_pos (Nat.mul_pos p.hl (Nat.mul_pos (Nat.add_pos_left (p.rows false) _)
    (Nat.add_pos_left (p.cols false) _))) p.hd

theorem rEnd : p.startR true + (p.a true).rows = p.dst.rows := by
  simp [startR,dst]
  split_ifs <;> first | omega | simp_all [p.sameRows]

theorem cEnd : p.startC true + (p.a true).cols = p.dst.cols := by
  simp [startC,dst]
  split_ifs <;> first | omega | simp_all [p.sameCols]

variable {p} {b : Bool} {v : Cell}

theorem translate_valid (h : p.inside b v) : p.valid (p.translate b v) := by
  refine ⟨h.1,?_,?_,h.2.2.2⟩
  · cases b
    · simp [translate,startR,dst];have := h.2.1;omega
    · rw [← p.rEnd]
      exact Nat.add_lt_add_left h.2.1 _
  · cases b
    · simp [translate,startC,dst];have := h.2.2.1;omega
    · rw [← p.cEnd]
      exact Nat.add_lt_add_left h.2.2.1 _

theorem owner_translate (h : p.inside b v) : p.owner (p.translate b v) = some b := by
  cases b with
  | false => simp [owner,translate,startR,startC,h.2.1,h.2.2.1]
  | true =>
    have outside : ¬(p.startR true+v.row < (p.a false).rows ∧
        p.startC true+v.col < (p.a false).cols) := by
      cases he : p.axis <;> simp [startR,startC,he]
    simp [owner,translate,outside]

theorem untranslate_translate (p : Param) (b : Bool) (v : Cell) :
    p.untranslate b (p.translate b v) = v := by simp [untranslate,translate]

theorem owned (hv : p.valid v) (h : p.owner v = some b) :
    p.inside b (p.untranslate b v) ∧ p.translate b (p.untranslate b v) = v := by
  unfold owner at h
  split at h
  · rename_i h0
    cases h
    simp [inside,Dim.contains,untranslate,translate,startR,startC,hv.1,hv.2.2.2,h0.1,h0.2]
  · split at h
    · rename_i h1
      cases h
      have hr := hv.2.1
      have hc := hv.2.2.1
      rw [← p.rEnd] at hr
      rw [← p.cEnd] at hc
      refine ⟨⟨hv.1,?_,?_,hv.2.2.2⟩,?_⟩
      · change v.row - p.startR true < _
        omega
      · change v.col - p.startC true < _
        omega
      · simp [translate,untranslate,Nat.add_sub_of_le h1.1,Nat.add_sub_of_le h1.2]
    · cases h

theorem gap (hv : p.valid v) (h : p.owner v = none) : p.axis = .diagonal := by
  have hr := hv.2.1
  have hc := hv.2.2.1
  cases he : p.axis
  · simp [dst,he] at hc
    simp [owner,startR,startC,he,hc] at h
    split_ifs at h;omega
  · simp [dst,he] at hr
    simp [owner,startR,startC,he,hr] at h
    split_ifs at h;omega
  · rfl

def get (p : Param) {α : Type*} (zero : α) (f : Bool → ℕ → α) (i : ℕ) : α :=
  let v := p.dst.decode p.degree i
  match p.owner v with
  | none => zero
  | some b => f b ((p.a b).encode p.degree (p.untranslate b v))

theorem get_hit {α : Type*} (zero : α) (f : Bool → ℕ → α) (h : p.inside b v) :
    p.get zero f (p.dst.encode p.degree (p.translate b v)) =
      f b ((p.a b).encode p.degree v) := by
  simp only [get,Dim.decode_encode (translate_valid h),owner_translate h,untranslate_translate]

end Param

end SigabaNeo.Lattices.GPU.Concat

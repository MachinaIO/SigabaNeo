import SigabaNeoStd.Lattices.GPU.Circuit.Switching.Forward

namespace SigabaNeo.Lattices.GPU.Switching
open Fixed Hardware PtxSym PtxSym.Block
open Fixed.Unsigned (Word U64 Context)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {C : Context}

variable {m : Mode} {p : Param m} {r : C.Input} {i j c : ℕ}


namespace Dimensions

def quadLen (p : Dimensions m) := match m with
  | .up _ => 0
  | .down _ => 8192*(3*p.l)

theorem src_pos (p : Dimensions m) : 0 < p.srcLen := by
  have := p.pos
  cases m <;> simp only [srcLen,Mode.srcRows] <;> omega

theorem out_pos (p : Dimensions m) : 0 < p.outLen := by
  rw [out_eq]
  exact Nat.mul_pos p.grid_pos (by decide)

theorem quad_pos {add : Bool} (p : Dimensions (.down add)) : 0 < p.quadLen := by
  have := p.pos
  simp only [quadLen];omega

theorem tab_pos (p : Dimensions m) : 0 < p.tabLen := by
  have := p.pos
  have := p.enough
  cases m <;> simp only [tabLen,Mode.tables,Mode.cols] at * <;> omega

end Dimensions

namespace Gates

abbrev Source (C : Context) (p : Dimensions m) := Word C (64*p.srcLen)
abbrev Quad (C : Context) (p : Dimensions m) := Word C (64*p.quadLen)

def original (p : Dimensions m) (a : Word C (64*p.srcLen+64*p.quadLen)) (i : ℕ) :=
  (a.slice (64*p.quadLen) (64*p.srcLen)).atWord i

def addend (p : Dimensions m) (a : Word C (64*p.srcLen+64*p.quadLen)) (i : ℕ) :=
  (a.slice 0 (64*p.quadLen)).atWord i

def finalize (p : Dimensions m) (t : Tables C) (a : Tiles C p.grid)
    (b : Word C (64*p.srcLen+64*p.quadLen)) (i : ℕ) :=
  p.finishGate t (original p b) (addend p b) (Tile.line.owner i) (Tile.line.index i)
    (lookup a .line i)

def result (p : Dimensions m) (t : Tables C) (src : Source C p) (base : Quad C p) :
    Word C (64*p.outLen) :=
  (forward p t src.atWord).shareThree (src.cat base) t.bus fun a b y =>
    Word.collect (finalize p (t.move y) a b) p.outLen

def inputs (p : Dimensions m) (src : Source C p) (base : Quad C p) (r : C.Input) : Data :=
  ⟨Unsigned.wordAt (src.bits r),Unsigned.wordAt (base.bits r)⟩

theorem result_bits {t : Tables C} (ht : t.Agrees p r) (src : Source C p.toDimensions)
    (base : Quad C p.toDimensions) :
    packWords p.outLen (p.output (inputs p.toDimensions src base r)) =
      (result p.toDimensions t src base).bits r := by
  let x := inputs p.toDimensions src base r
  symm
  unfold result
  apply Word.shareThree_eq
  intro D z a b y ha hb hy
  have prior : Packed p.grid (p.localFwd x) (enabled p.toDimensions) (a.bits z) := by
    rw [ha]
    exact forward_bits ht src.atWord x (fun _ => Word.value_atWord _ _ _)
  have hm := ht.move hy
  rw [Word.bits_cat] at hb
  have hs (k : ℕ) : (original p.toDimensions b k).value z = x.src k := by
    rw [original,Word.value_atWord,Word.bits_slice,hb,
      BitVec.extractLsb'_append_eq_of_le le_rfl,Nat.sub_self,BitVec.extractLsb'_eq_self]
    rfl
  have hq (k : ℕ) : (addend p.toDimensions b k).value z = x.quad k := by
    rw [addend,Word.value_atWord,Word.bits_slice,hb,BitVec.extractLsb'_append_eq_right]
    rfl
  symm
  apply packWords_eq_collect
  intro i hi
  have bound : Tile.line.owner i < p.grid := by
    rw [p.tiles]
    exact Tile.line.owner_lt hi
  exact (p.finishGate_value hm _ _ x hs hq _ _ _
    (fun on => prior.lookup_value .line i bound on)).symm

end Gates

end SigabaNeo.Lattices.GPU.Switching

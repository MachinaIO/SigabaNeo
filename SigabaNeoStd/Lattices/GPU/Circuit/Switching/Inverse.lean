import SigabaNeoStd.Lattices.GPU.Circuit.Switching.Stage

namespace SigabaNeo.Lattices.GPU.Switching
open Fixed Hardware PtxSym PtxSym.Block
open Fixed.Unsigned (Word U64 Context)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {C : Context}

variable {m : Mode} {p : Param m} {r : C.Input} {i j c : ℕ}


namespace Gates

/-! Each global phase binds the whole preceding snapshot once. The
row/column permutation is only wiring on the circuit side. -/

variable {t : Tables C}

def localInverse (p : Dimensions m) (t : Tables C) (src : Wires C) : Tiles C (4*p.rows) :=
  Word.collectBlocks (fun c =>
    transform t (p.invLimb c) true c Tile.line.levels
      (Word.collect (p.prepareGate t src c) 2048)) (4*p.rows)

theorem localInverse_bits (ht : t.Agrees p r) (src : Wires C) (x : Data)
    (hs : ∀ i, (src i).value r = x.src i) :
    Packed (4*p.rows) (p.localInv x) (fun _ => True) ((localInverse p.toDimensions t src).bits r) := by
  refine packed ?_
  intro c _ _
  exact transform_bits ht _ _ _ _ (packWords_eq_collect (fun i _ =>
    (p.prepareGate_value ht src x hs c i).symm))

def gatherInverse (p : Dimensions m) (t : Tables C) (a : Tiles C (4*p.rows)) (c : ℕ) : TileWord C :=
  transform t (p.invLimb c) true c Tile.column.levels (Word.collect
    (fun i => lookup a .line (Tile.column.word c i)) 2048)

def coefficients (p : Dimensions m) (t : Tables C) (a : Tiles C (4*p.rows)) (c : ℕ) : TileWord C :=
  t.keep (gatherInverse p t a c) fun u b =>
    Word.collect (fun i => p.untwistGate u c i (b.atWord i)) 2048

def inverse (p : Dimensions m) (t : Tables C) (src : Wires C) : Tiles C (4*p.rows) :=
  t.keep (localInverse p t src) fun u a =>
    Word.collectBlocks (coefficients p u a) (4*p.rows)

theorem coeff_bits {x : Data} {a : Tiles C (4*p.rows)}
    (ht : t.Agrees p r) (h : Packed (4*p.rows) (p.localInv x) (fun _ => True) (a.bits r))
    (hc : c < 4*p.rows) :
    packWords 2048 (p.coeff x c) = (coefficients p.toDimensions t a c).bits r := by
  have inv : packWords 2048 (p.outerInv x c) = (gatherInverse p.toDimensions t a c).bits r := by
    refine transform_bits ht _ _ _ _ (packWords_eq_collect ?_)
    intro i hi
    exact (h.lookup_value .line (Tile.column.word c i)
      (Tile.line.owner_lt (Tile.column.word_lt hc hi)) trivial).symm
  unfold coefficients
  apply Tables.keep_bits (pred := fun w => packWords 2048 (p.coeff x c) = w) ht
  intro D u b z hu hb
  apply packWords_eq_collect
  intro i hi
  rw [p.untwistGate_value hu,Word.value_atWord]
  rw [← hb,← inv,read_packWords _ _ hi];rfl

theorem inverse_bits (ht : t.Agrees p r) (src : Wires C) (x : Data)
    (hs : ∀ i, (src i).value r = x.src i) :
    Packed (4*p.rows) (p.coeff x) (fun _ => True) ((inverse p.toDimensions t src).bits r) := by
  unfold inverse
  apply Tables.keep_bits (pred := Packed (4*p.rows) (p.coeff x) (fun _ => True)) ht
  intro D u a z hu ha
  have h := localInverse_bits ht src x hs
  rw [ha] at h
  exact packed (fun _ hc _ => coeff_bits hu h hc)

end Gates

end SigabaNeo.Lattices.GPU.Switching

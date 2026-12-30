import SigabaNeoStd.Lattices.GPU.Circuit.Switching.Inverse

namespace SigabaNeo.Lattices.GPU.Switching
open Fixed Hardware PtxSym PtxSym.Block
open Fixed.Unsigned (Word U64 Context)

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

variable {C : Context}

variable {m : Mode} {p : Param m} {r : C.Input} {i j c : ℕ}


namespace Gates

variable {t : Tables C}

def enabled (p : Dimensions m) (c : ℕ) := ¬p.skip c

def outerForward (p : Dimensions m) (t : Tables C) (a : Tiles C (4*p.rows)) (c : ℕ) : TileWord C :=
  if p.skip c then .constant _ 0 else
    transform t (p.col c) false c Tile.column.levels.reverse (Word.collect
      (fun i => p.twistGate t c i (lookup a .column (Tile.column.word (p.readBlock c) i))) 2048)

def expanded (p : Dimensions m) (t : Tables C) (src : Wires C) : Tiles C p.grid :=
  t.keep (inverse p t src) fun u a =>
    Word.collectBlocks (outerForward p u a) p.grid

def localForward (p : Dimensions m) (t : Tables C) (a : Tiles C p.grid) (c : ℕ) : TileWord C :=
  if p.skip c then .constant _ 0 else
    transform t (p.col c) false c Tile.line.levels.reverse (Word.collect
      (fun i => lookup a .column (Tile.line.word c i)) 2048)

def forward (p : Dimensions m) (t : Tables C) (src : Wires C) : Tiles C p.grid :=
  t.keep (expanded p t src) fun u a =>
    Word.collectBlocks (localForward p u a) p.grid

theorem outerForward_bits (ht : t.Agrees p r) {a : Tiles C (4*p.rows)} {x : Data}
    (h : Packed (4*p.rows) (p.coeff x) (fun _ => True) (a.bits r))
    (hc : c < p.grid) (on : enabled p.toDimensions c) :
    packWords 2048 (p.outerFwd x c) = (outerForward p.toDimensions t a c).bits r := by
  rw [outerForward,ite_eq_right on]
  let d : Fin p.grid := ⟨c,hc⟩
  refine transform_bits ht _ _ _ _ (packWords_eq_collect ?_)
  intro i hi
  have read := h.lookup_value .column (Tile.column.word (p.readBlock c) i)
    (Tile.column.owner_lt (Tile.column.word_lt (p.read_lt d) hi)) trivial
  exact ((p.twistGate_value ht d i _).trans (congrArg (p.twist c i) read)).symm

theorem expanded_bits (ht : t.Agrees p r) (src : Wires C) (x : Data)
    (hs : ∀ i, (src i).value r = x.src i) :
    Packed p.grid (p.outerFwd x) (enabled p.toDimensions) ((expanded p.toDimensions t src).bits r) := by
  unfold expanded
  apply Tables.keep_bits (pred := Packed p.grid (p.outerFwd x) (enabled p.toDimensions)) ht
  intro D u a z hu ha
  have h := inverse_bits ht src x hs
  rw [ha] at h
  exact packed (fun _ hc on => outerForward_bits hu h hc on)

theorem localForward_bits (ht : t.Agrees p r) {a : Tiles C p.grid} {x : Data}
    (h : Packed p.grid (p.outerFwd x) (enabled p.toDimensions) (a.bits r))
    (hc : c < p.grid) (on : enabled p.toDimensions c) :
    packWords 2048 (p.localFwd x c) = (localForward p.toDimensions t a c).bits r := by
  rw [localForward,ite_eq_right on]
  let d : Fin p.grid := ⟨c,hc⟩
  refine transform_bits ht _ _ _ _ (packWords_eq_collect ?_)
  intro i hi
  have bound : Tile.column.owner (Tile.line.word c i) < p.grid := by
    rw [p.tiles]
    exact Tile.column.owner_lt (p.out_lt d .line hi)
  exact (h.lookup_value .column (Tile.line.word c i) bound
    (fun z => on ((p.skip_word d .line hi).mp z))).symm

theorem forward_bits (ht : t.Agrees p r) (src : Wires C) (x : Data)
    (hs : ∀ i, (src i).value r = x.src i) :
    Packed p.grid (p.localFwd x) (enabled p.toDimensions) ((forward p.toDimensions t src).bits r) := by
  unfold forward
  apply Tables.keep_bits (pred := Packed p.grid (p.localFwd x) (enabled p.toDimensions)) ht
  intro D u a z hu ha
  have h := expanded_bits ht src x hs
  rw [ha] at h
  exact packed (fun _ hc on => localForward_bits hu h hc on)

end Gates

end SigabaNeo.Lattices.GPU.Switching

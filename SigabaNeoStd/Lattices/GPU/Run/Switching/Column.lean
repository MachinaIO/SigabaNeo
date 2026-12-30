import SigabaNeoStd.Lattices.GPU.Run.Switching.Line

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


namespace Column

def row (j r : ℕ) := shrw 32 (Line.number j r) 5
def high (j r : ℕ) := shl32 (row j r) 7
def lo (j : ℕ) := low32 (u j &&& 31)
def col (c j : ℕ) := u (32*(c%4)+j%32)

def index (b : Pass) (j r : ℕ) :=
  let z := row j r
  if b = .s8 then low32 (z*66+lo j)
  else
    let top := shrw 32 (Line.number j r) (u (10-b.shift))
    let bottom := low32 (z &&& u (2^(5-b.shift)-1))
    let a := insert32 top bottom (6-b.shift) (26+b.shift)
    low32 (a*33+lo j)

def ptr (b : Pass) (j r : ℕ) := low32 (1024 + shl32 (index b j r) 3)

def root (b : Pass) (inv : Bool) (c j r : ℕ) :=
  let mask := low32 (high j r &&& u (2^(12-b.shift)-128))
  let base := col c j
  let off := if b = .s8 then base else
    if inv then low32 (base ||| mask) else low32 (base + mask)
  if b = .s13 then off else shl32 off (u b.shift)

set_option maxRecDepth 65000 in
set_option maxHeartbeats 12000000 in
theorem addr (b : Pass) (hb : b.tile = .column) (r : Fin 4) (j : Fin 256) :
    (low32 (ptr b j r)).toNat = addressOf b.tile (b.place (j.val+256*r.val) 0) ∧
    (low32 (off (ptr b j r) (264*(b.half/32)))).toNat =
      addressOf b.tile (b.place (j.val+256*r.val) 1) := by
  revert r j
  cases b <;> cases hb <;> decide +kernel

set_option maxRecDepth 65000 in
set_option maxHeartbeats 30000000 in
private theorem root_fin (b : Pass) (hb : b.tile = .column)
    (c : Fin 4) (r : Fin 4) (j : Fin 256) :
    root b true c j r = u (b.root c (j.val+256*r.val)) ∧
    root b false c j r = u (b.root c (j.val+256*r.val)) := by
  revert c r j
  cases b <;> cases hb <;> decide +kernel

theorem root_eq (b : Pass) (hb : b.tile = .column) (inv : Bool)
    (c : ℕ) (r : Fin 4) (j : Fin 256) :
    root b inv c j r = u (b.root c (j.val+256*r.val)) := by
  have h := root_fin b hb ⟨c%4,by omega⟩ r j
  simp only [root,col,Pass.root,hb,Tile.pos,Nat.mod_mod] at h ⊢
  cases inv
  · exact h.2
  · exact h.1

end Column

end SigabaNeo.Lattices.GPU.Switching

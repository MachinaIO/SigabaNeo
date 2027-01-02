import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionFirst
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionRefillDefs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WarpRead
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WarpReuse
import SigabaNeoStd.Lattices.GPU.Trapdoor.Fixed

/-! # Persistent per-lane registers of the two decision loops -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open PtxSym.Block.Warp Pass

set_option maxRecDepth 28672
set_option maxHeartbeats 6500000


inductive Mode
  | first
  | refill

def Mode.atSite {α : Type} (m : Mode) (a b : α) : α :=
  match m with
  | .first => a
  | .refill => b

def Mode.code (m : Mode) := m.atSite decision_first_kernel.body decision_refill_kernel.body

structure Context where
  mode : Mode
  work : ℕ
  count : ℕ
  scale : ℕ

def accumulator (r x : ℕ) : Saved :=
  (List.range 11).map fun k => (r-k,fun i => if i = 0 then u (Fixed.word x k) else 0)

def Mode.controls (m : Mode) (work count : ℕ) : Saved :=
  m.atSite
    [(2,fun _ => 1835008),(6,fun _ => 1835008),(7,fun _ => 1835116),
     (8,fun _ => 1835148),(9,fun _ => 262152),(48,fun _ => u count)]
    [(4,fun _ => u work),(5,fun _ => 1835008),(6,fun _ => 1835116),
     (7,fun _ => 1835148),(8,fun _ => 1835180),(9,fun _ => 1835204),
     (10,fun _ => 1835228),(11,u),(13,fun _ => 262216),(33,fun _ => 1835072),
     (44,fun _ => 262152)]

def Mode.fixedFrame (m : Mode) (work count : ℕ) : Saved :=
  [(m.atSite 50 34,u),(m.atSite 52 36,fun _ => 256),
   (m.atSite 53 37,fun i => low32 (u i &&& 31)),
   (m.atSite 57 41,fun i => low32 (1024 + low32 (shrw 32 (u i) 1 &&& 2147483632))),
   (m.atSite 59 43,fun i => low32 (1024 + shl32 (u i) 4))] ++ m.controls work count

def Mode.frame (m : Mode) (work count j x : ℕ) : Saved :=
  (m.atSite 71 45,fun _ => u j) ::
    (accumulator (m.atSite 70 24) x ++ m.fixedFrame work count)

def Mode.finalFrame (m : Mode) (work count j x : ℕ) : Saved :=
  m.atSite [(216,u)] [] ++ m.frame work count j x

def Mode.partials (m : Mode) := m.atSite (pair 105 73 75) (pair 89 47 49)
def Mode.subtotal (m : Mode) := m.atSite (pair 207 206 210) (pair 191 179 183)
def Mode.totals (m : Mode) := m.atSite (pair 224 221 222) (pair 207 193 194)
def Mode.result (m : Mode) := m.atSite (pair 286 218 219) (pair 269 190 191)


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

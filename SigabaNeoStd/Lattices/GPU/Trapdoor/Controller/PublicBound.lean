import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Public
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Windows
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetRow

/-! # The canonical residues read by public gadget subtraction -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


variable {s : Shape} {t : Modulus} {i r k j : ℕ} {a b d : Span} {u : Buffers}

/-- The block for each coefficient of a strided public output row. -/
theorem public_result
    (v : (publicProduct s i t a b d r k s.count).Part u 0 r)
    (B : Bank) (hj : j < r*s.n) :
    let q := publicProduct s i t a b d r k s.count
    Bank.word (q.execute u 0 r B) d.slot (d.start+8*Subtract.slot s j) 8 < t.p := by
  let q := publicProduct s i t a b d r k s.count
  let p := q.plan u 0 r
  let row := j/s.n
  let x := j%s.n
  have hn : 0 < s.n := v.n.1
  have hr : row < r := (Nat.div_lt_iff_lt_mul hn).mpr hj
  have hx : x < s.n := Nat.mod_lt _ hn
  have g : x/64 < p.tiles := by change x/64 < (s.n+63)/64; omega
  have lt := Coordinates.bound g hr
  let c : p.Index := ⟨p.tiles*row+x/64,by
    change _ < p.tiles*r*1
    rw [Nat.mul_one]; exact lt⟩
  have cx : p.start c = 64*(x/64) := congrArg (64 * ·) (Coordinates.low g row)
  have cy : p.poly c = row := by
    change (p.tiles*row+x/64)/p.tiles%r+0 = row
    rw [Coordinates.high g,Nat.mod_eq_of_lt hr,Nat.add_zero]
  have live : x%64 < p.extent c := by
    change x%64 < min 64 (s.n-p.start c)
    rw [cx]; omega
  have lim := v.canonical B rfl c live
  change Bank.word (q.execute u 0 r B) d.slot
    (d.start+8*s.n*s.count*p.poly c+8*p.start c+8*(x%64)) 8 < t.p at lim
  have addr : d.start+8*s.n*s.count*p.poly c+8*p.start c+8*(x%64) =
      d.start+8*Subtract.slot s j := by
    rw [cy,cx,Nat.add_assoc _ (8*_),← Nat.mul_add,Nat.div_add_mod]
    unfold row x Subtract.slot; ring
  rw [addr] at lim
  exact lim

end SigabaNeo.Lattices.GPU.Trapdoor.Driver

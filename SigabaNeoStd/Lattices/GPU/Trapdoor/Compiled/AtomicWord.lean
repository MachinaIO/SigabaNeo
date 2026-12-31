import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Memory
import SigabaNeoStd.GPU.PTX.Block.Maximum

/-!
# Memory layout of 32-bit and 64-bit atomic maxima
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Buffer
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 255000

open Maximum

def maximum (p : Buffer) (w i : ℕ) (hw : w = 4 ∨ w = 8) : Word where
  n := w
  width := hw
  locs := (List.range w).map fun j => .heap p.slot (p.offset+w*i+j)
  size := by simp
  unique := List.nodup_range.map fun _ _ h => Nat.add_left_cancel (Loc.heap.inj h).2

variable {p : Buffer} {w i : ℕ} {hw : w = 4 ∨ w = 8}

theorem maximum_owns (l : Loc) : (p.maximum w i hw).owns l ↔ p.field w i l := by
  change l ∈ (List.range w).map (fun j => Loc.heap p.slot (p.offset+w*i+j)) ↔
    ∃ j < w, l = Loc.heap p.slot (p.offset+w*i+j)
  simp [eq_comm]

theorem maximum_has (m : Mem) (v : ℕ) : (p.maximum w i hw).Has m v ↔ p.initialized m w i v := by
  constructor
  · rintro ⟨b,h⟩
    refine ⟨b,fun j hj => h j _ ?_⟩
    simp only [maximum,List.getElem?_map,List.getElem?_range hj,Option.map_some]
  · rintro ⟨b,h⟩
    refine ⟨b,fun j l hj => ?_⟩
    have lt : j < w := by simpa [maximum] using (List.getElem?_eq_some_iff.mp hj).1
    simp only [maximum,List.getElem?_map,List.getElem?_range lt,
      Option.map_some,Option.some.injEq] at hj
    rw [← hj]
    exact h j lt

theorem atomicAddress {e : Env Reg Loc} {sp : Win} {a : ℕ} {ls : List Loc}
    (h : e.elems sp w 1 a = some [ls]) : e.bytes sp w w a = some ls := by
  simp only [Env.elems,show List.range 1 = [0] by rfl,List.mapM_cons,List.mapM_nil,
    Nat.zero_mul,Nat.add_zero,Nat.mul_one] at h
  unfold Env.bytes
  simpa [Option.bind_eq_some_iff] using h

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Buffer

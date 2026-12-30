import SigabaNeoStd.Lattices.GPU.Run.Raw.Width
import SigabaNeoStd.Lattices.GPU.Run.Concat.Divide

namespace SigabaNeo.Lattices.GPU.Concat
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

open Raw

variable {p : Param} {P : Machine (Id p)} {t : Id p} {L : Layout}
  {f : Data} {s : Thread} {N : Mem} {j : ℕ}

def readRegs (t : Id p) (L : Layout) : SymRegs :=
  (48,if p.width = 4 then 1 else 0)::(46,addressOf t L false)::coordRegs t

def readValue (t : Id p) (L : Layout) (f : Data) : SymRegs :=
  (49,value t f)::readRegs t L

def writeRegs (t : Id p) (L : Layout) (f : Data) : SymRegs :=
  [(61,if p.width = 4 then 1 else 0),(59,addressOf t L true),(49,value t f)]

def fields (t : Id p) (L : Layout) (dest : Bool) :=
  [u (p.width*p.colsFor dest (z t)*p.degree),u (p.base L dest (z t)),u (p.width*p.degree),
   u p.width,u p.width]

theorem source (D : Device p P L f) (h : Abs s 37 (coordRegs t)) :
    ∃ a, LaneOf P t f s a blank ∧ Abs a 49 (readRegs t L) := by
  exact straight h (D.codeEq t) (D.window t) 12 (fields t L false) (readRegs t L) rfl
    ⟨param_word D t false 1 (by decide),param_word D t false 0 (by decide),
     param_word D t false 2 (by decide),param_word D t false 3 (by decide),
     param_width D t false,congrArg some (eqWidth p.hw),by live⟩

theorem destination (D : Device p P L f) (h : Abs s 54 (readValue t L f)) :
    ∃ a, LaneOf P t f s a blank ∧ Abs a 66 (writeRegs t L f) := by
  exact straight h (D.codeEq t) (D.window t) 12 (fields t L true) (writeRegs t L f) rfl
    ⟨param_word D t true 1 (by decide),param_word D t true 0 (by decide),
     param_word D t true 2 (by decide),param_word D t true 3 (by decide),
     param_width D t true,congrArg some (eqWidth p.hw),by live⟩

theorem read (D : Device p P L f) (ha : Active t) (h : Abs s 49 (readRegs t L)) :
    ∃ a, LaneOf P t f s a blank ∧ Abs a 54 (readValue t L f) := by
  have rd := input D ha
  refine widthBranch (flag := 48) (σ := readValue t L f) h (D.codeEq t) p.hw
    rfl rfl rfl rfl (fun _ h => h.elim) ?_ ?_ <;>
    intro hw a ha <;> rw [hw] at rd <;>
    exact straight ha (D.codeEq t) (D.window t) 1 [value t f] (readValue t L f) rfl ⟨rd,by live⟩

theorem write (D : Device p P L f) (ha : Active t) (h : Abs s 66 (writeRegs t L f)) :
    ∃ a, LaneOf P t f s a (writes t) ∧ Abs a 71 [] := by
  have wr := output D ha
  have eq : written [chunk t] = writes t := by
    funext l
    simp [written,blank,writes,chunk,ha]
  have ok : ∀ l, written [chunk t] l → ¬Block.ro 1 l := eq.symm ▸ free t
  rw [← eq]
  refine widthBranch (flag := 61) (σ := []) h (D.codeEq t) p.hw
    rfl rfl rfl rfl ok ?_ ?_ <;> intro hw a ha <;> rw [hw] at wr <;>
    exact block ha (D.codeEq t) (D.window t) 1 [] [chunk t] [] rfl ok ⟨wr,trivial⟩

end SigabaNeo.Lattices.GPU.Concat

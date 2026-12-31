import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttStageRoots.Words
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttHeader
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttResident

/-!
# Thread ownership before the first barrier and after the last barrier
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open Transform

noncomputable section

variable {p : ℕ} [Fact p.Prime]

/-- The four coefficients handled by one thread before and after the passes. -/
def dataWrites (c g : ℕ) :=
  [slot c g,slot c (g+256),slot c (g+512),slot c (g+768)]

def outputWrites (v : Buffer) (y g : ℕ) :=
  [v.field 4 (y*1024+g),v.field 4 (y*1024+(g+256)),
   v.field 4 (y*1024+(g+512)),v.field 4 (y*1024+(g+768))]

def firstValues (tab : Table p) (f : Bool) (x : ℕ → ZMod p) (i : ℕ) :=
  if f then Table.times (x i) (tab.entry true i) else x i

def lastValues (tab : Table p) (f : Bool) (x : ℕ → ZMod p) (i : ℕ) :=
  if f then x i else Table.times (Table.times (x i) tab.scale) (tab.entry false i)

def viewBase (z : ℕ) := u (262144+48*z+808)
def tablesBase (z : ℕ) := u (262144+8*z+1536)

/-- Registers that remain live through all five passes, including the row
and the column quotient and remainder in the view descriptor. -/
def tailRegs (f : Bool) (b : Ports) (z y g : ℕ) : SymRegs :=
  if f then
    [(19,viewBase z),(68,u y),(73,0),(75,u g),(89,u (1024+4*g)),
     (91,u (1024+4*(g+256))),(92,u (1024+4*(g+512))),(93,u (1024+4*(g+768)))]
  else
    [(13,tablesBase z),(15,u b.powers.addr),(17,u b.shoup.addr),(20,viewBase z),
     (69,u y),(74,0),(76,u g),(95,u (g+256)),(113,u (g+512)),
     (127,u (1024+4*(g+512))),(130,u (g+768)),(144,u (1024+4*(g+768)))]

/-- No global input coefficients are needed after the first barrier. -/
def outputReads (b : Ports) (f : Bool) (c : ℕ) (l : Loc) :=
  fixedInputs b f l ∨ bank c l

/-- Per-lane loads and shared stores are disjoint even for an in-place transform. -/
theorem slot_free {b : Ports} {f : Bool} {c i y : ℕ} {l : Loc} (h : slot c i l) :
    ¬source b f y l := by
  rintro (a|a|a)
  · exact StageRoots.apart (b := b) (f := f) h (.inl a)
  · exact StageRoots.apart h (.inr a)
  · obtain ⟨_,_,rfl⟩ := h
    obtain ⟨_,_,_,_,e⟩ := a
    cases e

theorem single_free {b : Ports} {f : Bool} {c i y : ℕ} (l : Loc)
    (h : written [slot c i] l) : ¬source b f y l := h.elim slot_free False.elim

theorem fixed_source {b : Ports} {f : Bool} {y : ℕ} (l : Loc) (h : fixedInputs b f l) :
    source b f y l := h.imp_right Or.inl

theorem read_fixed {e : Env Reg Loc} {I M : Mem} {c : ℕ} {sp : Win} {w a v : ℕ}
    {b : Ports} {f : Bool} (same : ∀ l, fixedInputs b f l → I l = M l)
    (h : Load e (fixedInputs b f) I sp w a v) :
    Load e (outputReads b f c) M sp w a v :=
  h.transport (fun _ k => .inl k) same

theorem output_free {b : Ports} {f : Bool} {c j : ℕ} {l : Loc}
    (free : ∀ l, rowBytes b.dst j l → ¬fixedInputs b f l)
    (h : rowBytes b.dst j l) : ¬outputReads b f c l := by
  rintro (fix | ⟨_,_,_,_,eq⟩)
  · exact free l h fix
  · obtain ⟨_,_,_,_,rfl⟩ := h
    cases eq

theorem output_cell_free {b : Ports} {f : Bool} {c j i : ℕ} {l : Loc}
    (free : ∀ l, rowBytes b.dst j l → ¬fixedInputs b f l)
    (hi : i < 1024) (h : b.dst.field 4 (j*1024+i) l) : ¬outputReads b f c l :=
  output_free free ⟨i,hi,h⟩

theorem firstSlot {g : ℕ} (hg : g < 256) : slotWord (u 1024) (u g) = u (1024+4*g) :=
  slotWord_eq (by omega)

theorem nextSlot {a : UInt64} {n m : ℕ} (h : a = u (1024+4*n)) (hn : n < 768)
    (hm : m = n+256) : low32 (a + shl32 256 2) = u (1024+4*m) := by
  subst h hm
  rw [show shl32 256 2 = u 1024 from rfl,add_u (by omega)]
  exact congrArg u (by omega)

/-- The four stores of a thread as one write set. -/
theorem writes_eq (c g : ℕ) :
    (fun l => written [slot c g] l ∨ written [slot c (g+256)] l ∨
      written [slot c (g+512)] l ∨ written [slot c (g+768)] l) =
      written (dataWrites c g) := by
  funext l
  simp only [written,dataWrites,blank,or_false]

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

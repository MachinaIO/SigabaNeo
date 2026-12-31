import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttDevice
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Grid

/-!
# Grid coordinates and launch registers of the two compiled transforms
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open Transform

variable {rows count packed : ℕ} {heap : List Alloc} {f : Bool}

abbrev machine (rows count packed : ℕ) (heap : List Alloc) (f : Bool) :=
  (launch rows count packed heap).prog (kernel f)

abbrev Group (rows count : ℕ) := Fin (1*rows*count)
def limb (c : Group rows count) := c.val / (1*rows)
def poly (c : Group rows count) := c.val % rows

theorem rows_pos (c : Group rows count) : 0 < rows := by
  by_contra! h
  have b := c.isLt
  simp [show rows = 0 by omega] at b

theorem poly_lt (c : Group rows count) : poly c < rows := Nat.mod_lt _ (rows_pos c)

theorem limb_lt (c : Group rows count) : limb c < count := by
  rw [limb,Nat.div_lt_iff_lt_mul (by simpa using rows_pos c),Nat.mul_comm count]
  exact c.isLt

theorem coordinates {c d : Group rows count} (h : limb c = limb d) (v : poly c = poly d) :
    c = d := by
  simp only [limb,Nat.one_mul] at h
  apply Fin.ext
  have hc := Nat.div_add_mod c.val rows
  rw [h,show c.val % rows = d.val % rows from v] at hc
  exact hc.symm.trans (Nat.div_add_mod d.val rows)

def start (z y g : ℕ) : SymRegs := [(0,u z),(1,u y),(2,0),(3,u g),(4,256)]

def special : List Lachesis.PTX.SReg :=
  [.ctaid .z,.ctaid .y,.ctaid .x,.tid .x,.ntid .x]

theorem kernel_special (f : Bool) : (kernel f).sregs = special := by cases f <;> rfl

theorem first (h : (launch rows count packed heap).Admits (kernel f))
    (t : Id rows count) :
    Abs (((machine rows count packed heap f).env t).start) 0
      (start (limb t.1) (poly t.1) t.2.val) := by
  have hy := (poly_lt t.1).trans_le h.1.2.1
  have hz := (limb_lt t.1).trans_le h.1.2.2
  change poly t.1 < 65535 at hy
  change limb t.1 < 65535 at hz
  have spec := kernel_special f
  unfold machine
  generalize kernel f = d at spec ⊢
  rcases d with ⟨body,regs,vars,e,dirs,p,q,g⟩
  change regs = _ at spec
  subst regs
  refine ⟨rfl,rfl,?_⟩
  intro r v a
  match r with
  | 0 =>
    have eq : u (limb t.1) = v := Option.some.inj a
    rw [← eq,toNat_ofNat_lt (by omega)]
    rfl
  | 1 =>
    have eq : u (poly t.1) = v := Option.some.inj a
    rw [← eq,toNat_ofNat_lt (by omega),poly]
    conv_rhs => rw [← Nat.div_one t.1.val]
    rfl
  | 2 =>
    have eq : (0 : UInt64) = v := Option.some.inj a
    rw [← eq]
    exact congrArg some (Nat.mod_one t.1.val)
  | 3 =>
    have eq : u t.2.val = v := Option.some.inj a
    rw [← eq,toNat_ofNat_lt (by omega)]
    conv_rhs => rw [← Nat.mod_eq_of_lt t.2.isLt]
    rfl
  | 4 =>
    have eq : (256 : UInt64) = v := Option.some.inj a
    rw [← eq]
    rfl
  | _+5 => cases a

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

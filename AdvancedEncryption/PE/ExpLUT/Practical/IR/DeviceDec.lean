import PE.ExpLUT.Practical.IR.Contraction

/-! Per-operation simulation of the five decryption nodes, including a change of representation at the two packed intermediate values. -/
namespace AdvancedEncryption.ExpLUT.Practical.IR
open Cslib SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open ExpLUTIR
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
noncomputable section
variable {p : Params}

namespace Tiles
open Reliability.CalendarTape.Block
open PackedRing (Memory)
set_option maxRecDepth 3000

/-- The extended ciphertext and phase have packed NTT layouts. The
stage boundary still takes the original encoded key and ciphertext. -/
def model : ExpLUTIR.Model where
  leaf
    | .vec .narrow .key | .phase => Memory
    | t => (concrete calendar).leaf t

def relates : (t : Ty) → Value calendar t → model.Value t → Prop
  | .pair a b, x,y => relates a x.1 y.1 ∧ relates b x.2 y.2
  | .phase, x,y => One y x.coeffs
  | .vec .narrow .key, x,y => Many y x
  | .pk, x,y => x = y
  | .key, x,y => x = y
  | .ct, x,y => x = y
  | .predicate, x,y => x = y
  | .publicRows, x,y => x = y
  | .cipherRow, x,y => x = y
  | .bit, x,y => x = y
  | .unit, _,_ => True
  | _, _,_ => False

def relation : Represents (concrete calendar) model where
  atType := relates
  unit := by trivial
  pair := by intros; rfl

def dispatch : Interpreter model
  | .evalPK, x => some (evalPublic x.1 x.2)
  | .evalCT, x => some (evaluate x.1 x.2.1 x.2.2).2
  | .extendCT, x => some (slots false (expanded x.1 x.2.1 x.2.2.1 x.2.2.2))
  | .inner, x => some (contract x.1 x.2.1 x.2.2.2 (slots false x.2.2.1))
  | .decode, z => some (testBit z)
  | _, _ => none

variable (c : Config calendar) (w : List Bool)

theorem ok_evalPK : Refines relation (interpret c w) dispatch .evalPK := by
  rintro ⟨K,F⟩ ⟨L,G⟩ ⟨rfl,rfl⟩
  exact .some rfl

theorem ok_evalCT : Refines relation (interpret c w) dispatch .evalCT := by
  rintro ⟨K,C,F⟩ ⟨L,D,G⟩ ⟨rfl,rfl,rfl⟩
  exact .some rfl

theorem ok_extend : Refines relation (interpret c w) dispatch .extendCT := by
  rintro ⟨K,C,U,V⟩ ⟨L,D,X,Y⟩ ⟨rfl,rfl,rfl,rfl⟩
  exact .some (slots_many (expanded K C U V))

theorem ok_inner : Refines relation (interpret c w) dispatch .inner := by
  rintro ⟨K,C,k,Z⟩ ⟨L,D,l,Y⟩ ⟨rfl,rfl,rfl,h⟩
  exact .some (contract_ok K C h (slots_many k))

theorem ok_decode : Refines relation (interpret c w) dispatch .decode := by
  intro x y h
  exact .some (recover (v:=x) (z:=y) h).symm

theorem implements {o : Op} (h : o ∈ (ExpLUTIR.program .dec).ops) :
    Refines relation (interpret c w) dispatch o := by
  simp only [ExpLUTIR.program,ExpLUTIR.dec,Graph.ops,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl
  · exact ok_evalPK c w
  · exact ok_evalCT c w
  · exact ok_extend c w
  · exact ok_inner c w
  · exact ok_decode c w

theorem result (K : PK calendar) (C : CT calendar) (k : Key calendar) (F : FinitePE.BP calendar) :
    call (s:=.dec) dispatch (ExpLUTIR.program .dec) ((K,k,C),F) =
      some (decrypt c.fit K F k C) := by
  have h : relation.atType (ExpLUTIR.Stage.dec.input) ((K,k,C),F) ((K,k,C),F) :=
    ⟨⟨rfl,rfl,rfl⟩,rfl⟩
  have eq := call_refines (s:=.dec) (ExpLUTIR.program .dec) (interpret c []) dispatch h
    (fun _ => implements c [])
  change Option.Rel Eq (execute c .dec ((K,k,C),F) []) _ at eq
  rw [dec_exact] at eq
  have collapse {α : Type} {a b : Option α} (e : Option.Rel Eq a b) : b = a := by
    cases e with
    | none => rfl
    | some he => exact congrArg some he.symm
  exact collapse eq

end Tiles

end
end AdvancedEncryption.ExpLUT.Practical.IR

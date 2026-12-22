import PE.ExpLUT.Practical.CircuitUniformPass
import PE.ExpLUT.Practical.CircuitUniformCut
/-! Recover the two separate vectors of the original BP codec from a
row-oriented stream, with no change to its external representation. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Depth
open CoinLoader.Gates Cslib Turing SigabaNeo SigabaNeo.Encode
set_option maxHeartbeats 1800000
set_option maxRecDepth 6000
open Batch FinitePE
open SigabaNeo.Tape.Reject (msbBits length_msbBits)
variable {i j m n a b z u v t r : ℕ} {s : Mem}

open ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet ExpLUTSaved.Uniform.EncNet
open ExpLUTSaved.Uniform.DecNet
open Compact SigabaNeo.Lattices
variable {p : Params} {S : Type} {G H : Ctx S} {α β : Type}
variable (h : FinitePE.Fits p)

def atDepth (p : Params) (t : ℕ) : Params := {p with tMax := t}
abbrev ProgramAt (p : Params) (t : ℕ) := BP (atDepth p t)

def readRow (F : ProgramAt p t) (i : Fin t) : Row p :=
  if l : i.val < F.depth then (F.read ⟨_,l⟩,F.table ⟨_,l⟩) else blank h

namespace View
variable (V : View p α)
def external (t : ℕ) := V.code.pair (bpCode (atDepth p t))
def headBits (x : List Bool) := cut x 0 V.code.bits
def depthBits (t : ℕ) (x : List Bool) := cut x V.code.bits (t+1)
def rowSize (p : Params) := ((field p.w).vec p.W).bits
def getCol (t i : ℕ) (x : List Bool) :=
  cut x (V.code.bits+(t+1)+i*(p.ell+1)) (p.ell+1)
def getRow (t i : ℕ) (x : List Bool) :=
  cut x (V.code.bits+(t+1)+t*(p.ell+1)+i*rowSize p) (rowSize p)

def aCode (p : Params) (t : ℕ) := (finCode (p.ell+1)).vec t
def bCode (p : Params) (t : ℕ) := ((finCode (p.w+1)).vec p.W).vec t

theorem size_eq (t : ℕ) : (external V t).bits = (scan h V).size t := by
  change V.code.bits + (t+1+((aCode p t).bits+(bCode p t).bits)) =
    V.code.bits+(t+1)+t*(p.ell+1)+t*rowSize p
  rw [aCode,bCode,field_len,field_len]
  change V.code.bits+(t+1+(t*(p.ell+1)+t*rowSize p)) = _
  omega

structure Parts (t : ℕ) (x : List Bool) (a : α) (F : ProgramAt p t) : Prop where
  head : V.headBits x = V.code.code.enc a
  depth : V.depthBits t x = msbBits (t+1) F.depth
  reads : ∀ i : Fin t, V.getCol t i x = (field p.ell).code.enc (readRow h F i).1
  rows : ∀ i : Fin t, V.getRow t i x = ((field p.w).vec p.W).code.enc (readRow h F i).2

theorem vec_cast {n k : ℕ} (f : Fin n → Fin k) :
    ((field k).vec n).code.enc f =
      ((finCode (k+1)).vec n).code.enc (fun j => (f j).castSucc) := by
  let l := Enum.list (α := Fin n)
  change (l.map f).flatMap (field k).code.enc =
    (l.map (fun j => (f j).castSucc)).flatMap (finCode (k+1)).code.enc
  rw [List.flatMap_map,List.flatMap_map]
  rfl

theorem parts (a : α) (F : ProgramAt p t) :
    Parts h V t ((external V t).code.enc (a,F)) a F := by
  let x := V.code.code.enc a
  let d := msbBits (t+1) F.depth
  let r := (aCode p t).code.enc (fields F).2.1
  let w := (bCode p t).code.enc (fields F).2.2
  have l : x.length = V.code.bits := V.code.code.length _
  have k : d.length = t+1 := length_msbBits _ _
  have m : r.length = t*(p.ell+1) :=
    ((aCode p t).code.length _).trans (field_len _)
  change Parts h V t (x ++ (d ++ (r ++ w))) a F
  constructor
  · exact cut_first _ _ l
  · unfold depthBits
    rw [←Nat.add_zero V.code.bits,cut_rest _ _ l,cut_first _ _ k]
  · intro i
    unfold getCol
    rw [Nat.add_assoc,cut_rest _ _ l,cut_rest _ _ k]
    have q := Nat.mul_le_mul_right (p.ell+1) i.isLt
    rw [Nat.succ_mul] at q
    have e : cut (r ++ w) (i.val*(p.ell+1)) (p.ell+1) = cut r (i.val*(p.ell+1)) (p.ell+1) := by
      simp only [cut,List.drop_append_of_le_length (show i.val*(p.ell+1) ≤ r.length by omega),
        List.take_append_of_le_length (show p.ell+1 ≤ (r.drop (i.val*(p.ell+1))).length by
          rw [List.length_drop]; omega)]
    rw [e]
    refine (block (finCode (p.ell+1)) (fields F).2.1 i).trans ?_
    by_cases b : i.val < F.depth <;> simp only [readRow,fields,b,↓reduceDIte] <;> rfl
  · intro i
    unfold getRow
    rw [Nat.add_assoc,Nat.add_assoc,cut_rest _ _ l,cut_rest _ _ k,cut_rest _ _ m]
    refine (block ((finCode (p.w+1)).vec p.W) (fields F).2.2 i).trans ?_
    rw [vec_cast]
    apply congrArg
    funext j
    by_cases b : i.val < F.depth <;> simp only [readRow,fields,b,↓reduceDIte] <;> rfl

end View
end ExpLUTSaved.Uniform.Depth

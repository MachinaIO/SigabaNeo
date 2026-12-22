import PE.ExpLUT.Practical.CircuitUniformKeyGrowth
import PE.ExpLUT.Practical.CircuitUniformAssembler

/-! The assembler's output language consists of a coin count and a maximum
cell index, followed by individually addressed primitive gates. No callable
values are part of either tape format. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.Assembler
open Cslib Turing Turing.MultiTapeTM SigabaNeo
set_option maxHeartbeats 600000
set_option maxRecDepth 5000

open CoinLoader.Gates ExpLUTSaved.Recipe
variable {r m n u : ℕ}

def lit : Option Bool → List Bool
  | none => [false,false]
  | some b => [true,b]

def truth (a : Table) := [a.ff,a.ft,a.tf,a.tt]

def ref (a : Source r) := lit a.literal ++ unary a.addr.val

def rhs (a : Source r) (f : Table) := truth f ++ lit a.literal ++ unary a.addr.val

inductive Cmd (r : ℕ) where
  | start
  | copy (i : Fin (r+1))
  | check (i : Fin (r+1))
  | load (a : Source r)
  | combine (b : Source r) (f : Table)
  | save (i : Fin (r+1))
  | guard (a : Source r)
  | emit (a : Source r)

def Cmd.bits : Cmd r → List Bool
  | .start => Op.start.tag
  | .copy i => Op.copy.tag ++ unary i.val
  | .check i => Op.check.tag ++ unary i.val
  | .load a => Op.load.tag ++ ref a
  | .combine a f => Op.combine.tag ++ rhs a f
  | .save i => Op.save.tag ++ unary i.val
  | .guard a => Op.guard.tag ++ ref a
  | .emit a => Op.emit.tag ++ ref a

def Cmd.gate : Cmd r → Gate (r+1)
  | .start => ⟨0,fun _ _ _ => {acc := true}⟩
  | .copy i => ⟨i,fun _ b _ =>
       {acc := b.isSome,consume := true,write := some (some (b.getD false))}⟩
  | .check i => ⟨i,fun a b _ => {acc := a,write := some (some (a && b.isNone))}⟩
  | .load a | .guard a => Recipe.load a
  | .combine b f => ⟨b.addr,fun a _ d => ⟨f.apply a (b.read d),false,none,none⟩⟩
  | .save i => ⟨i,fun b _ _ => ⟨b,false,some (some b),none⟩⟩
  | .emit a => emitIf a

structure Dump where
  coins : ℕ
  radius : ℕ
  commands : List (Cmd radius)

def Dump.bits (x : Dump) := unary x.coins ++ unary x.radius ++ x.commands.flatMap Cmd.bits
def Dump.gates (x : Dump) := x.commands.map Cmd.gate

def index (r i : ℕ) : Fin (r+1) := ⟨min i r,by omega⟩

@[simp] theorem index_eq (i : Fin (r+1)) : index r i.val = i :=
  Fin.ext (min_eq_left (by omega))

def reader (r m n : ℕ) : List (Cmd r) :=
  (List.range' m n).map (fun i => Cmd.copy (index r i)) ++ [.check (index r (m+n))]

def triple (i : Step r) : List (Cmd r) :=
  [.load i.a,.combine i.b i.fn,.save i.dst]

def dump (b : File m n u) : Dump :=
  ⟨m,width m n u,.start :: (reader _ m n ++ b.steps.flatMap triple ++
    .guard b.guard :: b.outputs.map Cmd.emit)⟩

private theorem reader_eq (h : m+n ≤ r) :
    (Cmd.start :: reader r m n).map Cmd.gate = ExpLUTSaved.EncNet.readAll h := by
  have e (j : ℕ) (hj : m+j ≤ r) :
      (Cmd.start :: (List.range' m j).map (fun i => Cmd.copy (index r i))).map Cmd.gate =
        ExpLUTSaved.EncNet.copy m r j hj := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [List.range'_concat,one_mul,List.map_append,←List.cons_append,List.map_append,
        ih (by omega),ExpLUTSaved.EncNet.copy]
      simp only [List.map_singleton,Cmd.gate,index,min_eq_left (by omega : m+j ≤ r)]
  rw [reader,←List.cons_append,List.map_append,e n h,ExpLUTSaved.EncNet.readAll]
  simp only [List.map_singleton,Cmd.gate,index,min_eq_left h]

theorem dump_gates (b : File m n u) : (dump b).gates = expand b := by
  have h : m+n ≤ width m n u := by unfold width; omega
  unfold Dump.gates dump expand
  dsimp only
  rw [←List.cons_append,←List.cons_append,List.map_append,List.map_append,reader_eq h,
    List.append_assoc,List.map_flatMap,List.map_cons,List.map_map]
  rfl

def row (i : Step r) : List Bool := true :: (ref i.a ++ rhs i.b i.fn)
def printRef (a : Source r) : List Bool := true :: ref a

def source (b : File m n u) :=
  unary m ++ unary (width m n u) ++ unary n ++ b.steps.flatMap row ++
    (false :: ref b.guard) ++ b.outputs.flatMap printRef ++ [false]

theorem fresh {s : Stage} {x : Image} (v : x.Realizes s) :
    x.file.steps.map (fun i => i.dst.val) =
      List.range' (x.coins+x.inputs+1) x.file.steps.length := by
  obtain ⟨_,_,rfl,h⟩ := v
  exact h.fresh

end ExpLUTSaved.Uniform.Assembler

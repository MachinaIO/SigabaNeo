import SigabaNeoStd.Circuit.Examples.FixedSubmission
import SigabaNeoStd.Circuit.Examples.Fixed
import SigabaNeoStd.Circuit.Bridge

namespace SigabaNeo.Fixed.Test
open SigabaNeo.Fixed

def byte : Width := ⟨8, by decide⟩

example : Subcircuit [.uint byte, .uint byte] [.uint byte.next] := Standard.add byte
example : (Standard.add one).work = 5 := rfl
example : (Standard.add byte).work = 68 := rfl
example : (Standard.sub byte).work = 90 := rfl
example : (Standard.mul byte).work = 1236 := rfl
example : (Example.mix byte).circuit.work = 145 := rfl
example : (Example.mix byte).circuit.coins = 1 := rfl
example : Examples.shared.coins = 1 ∧ Examples.fresh.coins = 2 := ⟨rfl, rfl⟩
example : (Circuit.parallel (Standard.add byte).circuit (Standard.add byte).circuit).work = 136 := rfl
example : (Circuit.parallel (Standard.add byte).circuit (Standard.add byte).circuit).span = 68 := rfl

def bitNot : Circuit [.bit] [.bit] :=
  .bind (.circuit (.bit (.wire .here)) (.seq Net.inv .word) (t := .bit))
    (.ret (.cons (.wire .here) .nil))

example : (Circuit.loop (10^30) bitNot).work = 10^30 := rfl
example : ((Circuit.loop 3 bitNot).run (.cons (Val.flag true) .nil) 0).get .here =
    Val.flag false := rfl

-- Exercise both the concrete script and the compact clock. The empty
-- circuit must halt even though it consumes no bits and emits nothing.
def scriptOutput {Γ Δ : List Ty} (g : Circuit Γ Δ) (bits : List Bool) : List Bool :=
  (Compilation.eval (bs:=bits) {} g.program.script).out

def wide : Width := ⟨128,by decide⟩

def empty : Circuit [] [] := .ret .nil

def pairNot := bitNot.parallel bitNot

def addition (w : Width) := (Standard.add w).circuit

def addBits (w : Width) (a b : Nat) : List Bool :=
  word (BitVec.ofNat w.n a) ++ word (BitVec.ofNat w.n b)

#guard empty.program.time == 1
#guard scriptOutput empty [] == []
#guard bitNot.program.time == 12
#guard pairNot.program.time == 25
#guard (Circuit.loop 3 bitNot).program.time == 44
#guard scriptOutput pairNot [true] == [false,false]
#guard scriptOutput (Circuit.loop 3 bitNot) [false] == [true]
#guard scriptOutput Examples.shared [true] == [true,true]
#guard scriptOutput Examples.fresh [false,true] == [false,true]
#guard scriptOutput (Examples.shared.parallel Examples.fresh) [true,false,true] ==
  [true,true,false,true]
#guard scriptOutput (addition one) [true,true] == [false,true]
#guard (addition byte).program.gates.length == 68
#guard (addition byte).program.time == 18467
#guard scriptOutput (addition byte) (addBits byte 255 1) == word (256#9)

-- The 256 input bits of this addition require only 1148 NAND writes.
-- Test all 129 result wires without constructing a five-million-step run.
#guard (addition wide).program.gates.length == 1148
#guard (addition wide).program.time == 5209787
#guard (addition wide).program.eval (addBits wide (2^128-1) 1) == word (BitVec.ofNat 129 (2^128))

example {Γ Δ : List Ty} (g : Circuit Γ Δ) : g.compiled.compiled.law = g.law :=
  g.compiled.compiled_law.trans g.compiled_law

example {Γ Δ : List Ty} (g : Circuit Γ Δ) :
    g.compiled.compiled.work = g.program.time * g.compiled.stepWork :=
  g.compiled.compiled_work

example {Γ Δ : List Ty} (m : Machine Γ Δ) :
    m.compiled.work ≤ m.time * Simulation.stepBound (Nat.card m.State) m.tapes
      (Simulation.total Γ + m.coins) m.time (Simulation.total Δ) :=
  m.compiled_work_le

example {Γ Δ : List Ty} (g : Circuit Γ Δ) : g.program.gates.length = g.work :=
  g.program_gates

-- A certificate cannot silently change the computed value or its cost.
#check_failure (rfl : (Standard.add byte).work = 67)
#check_failure (rfl : (Net.add 1).eval (1#1, 1#1) = 0#2)
#check_failure (fun (x : Bool → Bool) ↦ (x : Net .bit .bit))

end SigabaNeo.Fixed.Test

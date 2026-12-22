import ExpLUT.InitBanks

/-! Compile an input-independent lane schedule. The compiler consumes the
actual instruction array. It emits register arithmetic, indexed word copies,
and predicated data operations. Branches depending on coefficients have to
rejoin after one load or a load and a subtraction. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Verify

structure State where
  pc : Nat
  r : Tags
  live : Array Bool

inductive Act where
  | nop
  | alu (op : AluOp) (d : Nat) (xs : List (Src Reg))
  | param (d : Nat) (b : Bank)
  | read (d : Nat) (b : Bank) (u : Nat)
  | narrow (d : Nat) (b : Bank) (u : Nat) (high : Option Nat)
  | write (d : Nat) (b : Bank) (u : Nat)
  | load (d v : Nat)
  | save (d v : Nat) (high : Option Nat)
  | dual (d e v : Nat)
  | skip (flag d : Nat) (b : Bank) (u : Nat) (sub : Option Nat)
  deriving Repr

structure Step where
  next : State
  cost : Nat
  act : Act

def State.goto (s : State) (pc : Nat) : Step := ⟨{s with pc},1,.nop⟩
def State.dst (s : State) (d : Nat) (t : Tag) (a : Act) : Step :=
  ⟨⟨s.pc+1,s.r.setIfInBounds d (some t),s.live⟩,1,a⟩

def slot (c : Context) (s : State) (p : Nat) (off : Int) : Option Nat :=
  match get s.r p with
  | some (.num x) =>
    let v := x+off.toNat-786432
    if 0 ≤ off ∧ 786432+v = x+off.toNat ∧ v%8 = 0 ∧ v+8 ≤ c.a.bytes then some v else none
  | _ => none

def addr (c : Context) (s : State) (p : Nat) (off : Int) : Option (Bank × Nat) :=
  match get s.r p with
  | some (.ptr b k) =>
    let u := k+off.toNat
    if 0 ≤ off ∧ c.valid b u then some (b,u) else none
  | _ => none

def aluStep (s : State) (op : AluOp) (d : Nat) (xs : List (Src Reg)) : Option Step :=
  match xs.mapM (operand s.r) with
  | some ts =>
    if xs.length = op.arity ∧ safe op ts then some (s.dst d (special op ts) (.alu op d xs))
    else none
  | _ => none

def loadStep (c : Context) (s : State) (p : Nat) (off : Int) (d : Nat) : Option Step :=
  match slot c s p off with
  | some v => if s.live[v/8]? = some true then some (s.dst d .data (.load d v)) else none
  | _ => none

def saveStep (c : Context) (s : State) (p : Nat) (off : Int) (d : Nat) (h : Option Nat) : Option Step :=
  match slot c s p off with
  | some v =>
    if (get s.r d).isSome && (match h with | none => true | some e => (get s.r e).isSome)
    then some ⟨⟨s.pc+1,s.r,s.live.setIfInBounds (v/8) true⟩,1,.save d v h⟩ else none
  | _ => none

def dualStep (c : Context) (s : State) (p : Nat) (off : Int) (d e : Nat) : Option Step :=
  match slot c s p off with
  | some v =>
    if v%16 = 0 ∧ v+16 ≤ c.a.bytes ∧ c.a ≠ ⟨.setup,false⟩ ∧ (get s.r d).isSome ∧ (get s.r e).isSome
    then some ⟨⟨s.pc+1,s.r,(s.live.setIfInBounds (v/8) true).setIfInBounds ((v+8)/8) true⟩,
               1,.dual d e v⟩ else none
  | _ => none

def readStep (c : Context) (s : State) (p : Nat) (off : Int) (d : Nat) : Option Step :=
  match addr c s p off with
  | some (b,u) => if c.canRead b u then some (s.dst d (role c b u) (.read d b u)) else none
  | _ => none

def narrowStep (c : Context) (s : State) (p : Nat) (off : Int) (d : Nat) (h : Option Nat) : Option Step :=
  match addr c s p off with
  | some (b,u) =>
    let t := if c.a.task = .key ∧ b = .third ∧ u = 0 then Tag.num c.steps else .data
    let r := s.r.setIfInBounds d (some t)
    let r' := match h with | some e => r.setIfInBounds e (some .data) | none => r
    if c.canRead b u then some ⟨⟨s.pc+1,r',s.live⟩,1,.narrow d b u h⟩ else none
  | _ => none

def writeStep (c : Context) (s : State) (p : Nat) (off : Int) (d : Nat) : Option Step :=
  match addr c s p off with
  | some (b,u) =>
    if c.owned b u && (get s.r d).isSome then some ⟨{s with pc := s.pc+1},1,.write d b u⟩ else none
  | _ => none

abbrev Body := Array (Guard Reg × Instr Reg)

def bypass (c : Context) (cs : Body) (s : State) (flag pc : Nat) : Option Step :=
  match cs[s.pc+1]? with
  | some (none,.ld .weak (.sp .global) 8 [d] (.disp p 64 off)) =>
    match addr c s p off with
    | some (b,u) =>
      if c.canRead b u then
        if pc = s.pc+2 ∧ (get s.r d).isSome then
          some ⟨⟨pc,s.r.setIfInBounds d (some .data),s.live⟩,2,.skip flag d b u none⟩
        else match cs[s.pc+2]? with
          | some (none,.alu (.sub 64) e [.reg d',.reg e']) =>
            if pc = s.pc+3 ∧ d' = d ∧ e' = e ∧ d ≠ e ∧ (get s.r e).isSome then
              some ⟨⟨pc,(s.r.setIfInBounds d none).setIfInBounds e (some .data),s.live⟩,
                    3,.skip flag d b u (some e)⟩
            else none
          | _ => none
      else none
    | _ => none
  | _ => none

def testStep (c : Context) (cs : Body) (s : State) (flag pc : Nat) : Option Step :=
  match get s.r flag with
  | some (.num x) => some (s.goto (if x = 0 then s.pc+1 else pc))
  | some _ => bypass c cs s flag pc
  | none => none

def decodeStep (c : Context) (cs : Body) (s : State) : Guard Reg × Instr Reg → Option Step
  | (none,.alu op d xs) => aluStep s op d xs
  | (none,.ld .weak (.sp .param) 8 [d] (.imm 262160)) =>
      some (s.dst d (.ptr .third 0) (.param d .third))
  | (none,.ld .weak (.sp .param) 8 [d] (.imm 262168)) =>
      some (s.dst d (.ptr .fourth 0) (.param d .fourth))
  | (none,.ld .weak (.sp .local) 8 [d] (.disp p 64 off)) => loadStep c s p off d
  | (none,.st .weak (.sp .local) 8 (.disp p 64 off) [.reg d]) => saveStep c s p off d none
  | (none,.st .weak (.sp .local) 8 (.disp p 64 off) [.reg d,.reg e]) => dualStep c s p off d e
  | (none,.st .weak (.sp .local) 4 (.disp p 64 off) [.reg d,.reg e]) => saveStep c s p off d (some e)
  | (none,.ld .weak (.sp .global) 8 [d] (.disp p 64 off)) => readStep c s p off d
  | (none,.ld .weak (.sp .global) 4 [d] (.disp p 64 off)) => narrowStep c s p off d none
  | (none,.ld .weak (.sp .global) 4 [d,e] (.disp p 64 off)) => narrowStep c s p off d (some e)
  | (none,.st .weak (.sp .global) 8 (.disp p 64 off) [.reg d]) => writeStep c s p off d
  | (none,.bra pc) => some (s.goto pc)
  | (some (d,true),.bra pc) => testStep c cs s d pc
  | _ => none

inductive Result where
  | pass (used : Nat)
  | fail (pc used : Nat)
  deriving Repr

def inspect (c : Context) (cs : Body) : Nat → State → Nat → Result
  | 0,s,k => .fail s.pc k
  | n+1,s,k =>
    match cs[s.pc]? with
    | some (none,.exit) => .pass (k+1)
    | some line =>
      match decodeStep c cs s line with
      | some z => inspect c cs n z.next (k+z.cost)
      | none => .fail s.pc k
    | none => .fail s.pc k

end Verify
end ExpLUT.InitPTX

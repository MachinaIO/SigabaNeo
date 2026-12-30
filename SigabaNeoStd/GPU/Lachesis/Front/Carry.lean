import SigabaNeoStd.GPU.Lachesis.Front.Kit

/-!
# Unsigned extended-precision operations

PTX ISA §9.7.2. CC.CF is one implicit register per thread. Use a private
register number for it throughout the entry. A read with no defining write
remains an uninitialized register read. The clients here use call-free code.
-/
namespace Lachesis.Front

private def carryRegister : DM Reg := do
  match (← get).carry with
  | some r => pure r
  | none =>
    let r ← freshReg
    modify fun st => { st with carry := some r }
    pure r

/-- `add.cc`, `addc`, `sub.cc`, `subc`, `mad.{lo,hi}.cc`, `madc.{lo,hi}` at
32 bits. Capture both operands before writing CC or the result. For multiply-add
the selected 32-bit half is taken before either addition. The 64-bit comparison
in the subtraction includes the incoming borrow even if this makes 2^32. -/
def carry32 (subtract carryIn : Bool) (productHigh : Option Bool) : Form := do
  let carryOut ← if carryIn then flag "cc" else pure true
  let t ← ty ["u32"]
  let d ← dst t
  let (a, b) := (← src t, ← src t)
  let (pre, x, y) ← match productHigh with
    | none => pure ([], a, b)
    | some hi => do
      let c ← src t
      let z ← freshReg
      pure ([Instr.alu (if hi then .mulHi 32 false else .mulLo 32) z [a, b]], Src.reg z, c)
  let cc ← carryRegister
  let (l, r, s) := (← freshReg, ← freshReg, ← freshReg)
  pure (.ins (pre ++
    [.alu (.cvt 64 32 false) l [x], .alu (.cvt 64 32 false) r [y]] ++
    (if carryIn then [.alu (.add 64) r [.reg r, .reg cc]] else []) ++
    [.alu (if subtract then .sub 64 else .add 64) s [.reg l, .reg r]] ++
    (if carryOut then
      [if subtract then .alu (.setp .lt 64 false) cc [.reg l, .reg r]
       else .alu (.setp .ge 64 false) cc [.reg s, .imm (2 ^ 32)]]
     else []) ++
    [.alu (.cvt 32 64 false) d [.reg s]]))

end Lachesis.Front

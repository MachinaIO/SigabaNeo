import SigabaNeoStd.GPU.Lachesis.Front.Kit

/-!
# Extended-precision operations

PTX ISA §9.7.2. CC.CF is one implicit register per thread. Use a private
register number for it throughout the entry. A read with no defining write
remains an uninitialized register read. Direct calls clobber it on entry and return.
-/
namespace Lachesis.Front

def carryRegister : DM Reg := do
  match (← get).carry with
  | some r => pure r
  | none =>
    let r ← freshReg
    modify fun st => { st with carry := some r }
    pure r

/-- For `add.cc`, `addc`, `sub.cc` and `subc`, PTX §9.7.2 uses the same
flag for signed and unsigned operands. In a mixed chain such as the
one emitted for 128-bit division, `addc 0, 0` reads 1 after a subtraction
that did not borrow. Store the carry bit and use its complement as the
borrow into `subc`. Zero-extension lets the subtrahend reach 2^w.
For unsigned multiply-add, select the requested half before adding. -/
def carryOp (subtract carryIn : Bool) (productHigh : Option Bool) : Form := do
  let carryOut ← if carryIn then flag "cc" else pure true
  let t ← ty (if productHigh.isSome then ["u32"] else ["u32", "s32", "u64", "s64"])
  let w := t.width
  let wide := 2*w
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
    [.alu (.cvt wide w false) l [x], .alu (.cvt wide w false) r [y]] ++
    (if !carryIn then [] else if subtract then
       [.alu (.sub wide) s [.imm 1, .reg cc], .alu (.add wide) r [.reg r, .reg s]]
     else [.alu (.add wide) r [.reg r, .reg cc]]) ++
    [.alu (if subtract then .sub wide else .add wide) s [.reg l, .reg r]] ++
    (if carryOut then
      [if subtract then .alu (.setp .ge wide false) cc [.reg l, .reg r]
       else .alu (.setp .ge wide false) cc [.reg s, .imm (2 ^ w)]]
     else []) ++
    [.alu (.cvt w wide false) d [.reg s]]))

end Lachesis.Front

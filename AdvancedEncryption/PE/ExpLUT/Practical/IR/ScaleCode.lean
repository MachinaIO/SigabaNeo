import PE.ExpLUT.Practical.IR.RootCode

/-! The preimage scale computation and the once-per-setup table are executable scalar PEIR programs. -/
namespace ExpLUT.LDL

set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 4096

set_option linter.unusedSimpArgs true


structure Factors where
  diagonal : Q
  alpha : Q
  bottom : Q
  cross : Q

/-- The same short-circuit order as Scale::init. -/
def initScale (s r g : Q) : Program (Option Factors) :=
  if s.positive && r.positive && g.positive then
    .call .times s s fun ss =>
    .call .times r r fun rr =>
    .call .minus ss rr fun b =>
    .call .times g g fun gg =>
    .call .minus b gg fun d =>
    if d.positive then
      .call .root d zero fun h =>
      .call .divide gg.negate h fun x =>
      .call .times gg gg fun m =>
      .call .divide m d fun q =>
      .call .plus gg q fun a =>
      .ret (if a.bad || x.bad then none else some ⟨b,a,h,x⟩)
    else .ret none
  else .ret none

structure Parameters where
  rows : Nat
  cols : Nat
  length : Nat
  depth : Nat
  sigma : Q
  rounding : Q
  gadget : Q
  coeff : Nat → Int

structure Constants where
  scale : Factors
  roots : Matrix

def Parameters.setup (p : Parameters) : Program (Option Constants) :=
  seq (initScale p.sigma p.rounding p.gadget) fun
    | none => .ret none
    | some s => seq (table p.length p.depth) fun t => .ret (some ⟨s,t⟩)

def Parameters.slot (p : Parameters) (c : Constants) (j : Nat) : Slot :=
  ⟨p.rows,p.cols,p.length,j,p.coeff,c.roots,c.scale.diagonal,c.scale.alpha⟩

def Parameters.launch (p : Parameters) (j : Nat) (init : Matrix) :=
  seq p.setup fun
    | none => .ret none
    | some c => seq ((p.slot c j).program init) fun v =>
        .ret (if v.2.ok then some (c,v.1,v.2.matrix) else none)

theorem Parameters.launch_eq (p : Parameters) (j : Nat) (init : Matrix) :
    value (p.launch j init) = (value p.setup).bind fun c =>
      ((p.slot c j).publish init).map fun v => (c,v.1,v.2) := by
  rw [launch,value_seq]
  cases value p.setup with
  | none => rfl
  | some c =>
    simp only [Option.bind,value_seq,value,Slot.publish]
    split <;> rfl

end ExpLUT.LDL

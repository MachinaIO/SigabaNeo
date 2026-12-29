import SigabaNeoStd.Circuit.Direct.Lower
import SigabaNeoStd.Circuit.Direct.Parser
import SigabaNeoStd.Circuit.Direct.Ring
import SigabaNeo.Trusted.Program

/-! Library of direct circuits. More blocks can be supplied by a caller. -/
namespace SigabaNeo.Circuit.Direct
open Block

structure Kernel where
  data : Block
  valid : Option Block := none

def Kernel.work (k : Kernel) := k.data.work + (k.valid.map Block.work).getD 0

/-- One output bus for a component, starting with its acceptance flag.
The data block and optional predicate retain separate wires. -/
def Kernel.block (k : Kernel) : Block := .pair 1 (k.valid.getD (constant 1)) k.data

theorem Kernel.block_exact (k : Kernel) : k.block.work = k.work := by
  rcases k with ⟨d,_|v⟩ <;> simp [Kernel.block, Kernel.work, Block.work, Block.schedule,
    constant, Fixed.Schedule.count, Nat.add_comm]

theorem Kernel.toCircuit_exact (k : Kernel) (n m : Fixed.Width) :
    (k.block.toCircuit n m).work = k.work :=
  (k.block.toCircuit_exact n m).trans k.block_exact

abbrev Library := String → List Nat → Option Kernel

def library : Library := fun name ps => do
  let op ← match name, ps with
    | "Pack", [_,w] | "Unpack", [_,w] | "Uniform", [_,w] => some (reverseWords w)
    | "Frame", [n] => some (frame n)
    | "Const", [_,x] => some (constant x)
    | "PortRead", [c,w,h,l,v] => some (portRead c w h v l)
    | "PortWrite", [c,w,l,v] => some (portWrite c w l v)
    | "QueryRead", [c,w,h,v,l,_] => some (portRead c w h v l)
    | "KeyEq", [l,w] => some (keyEq l w)
    | "LenRegion", [_,w,v] => some (wires (append (min w v) (pins 0) (literal 0)))
    | "DecodeLR", [l,w] => some (decodeLR l w)
    | "ParseSample", [m,d,k,n,v] => some (parseSample m d k n v)
    | "And", [] => some (band (wire 0) (wire 1))
    | "Or", [] => some (bor (wire 0) (wire 1))
    | "AndNot", [] => some (band (wire 0) (inv (wire 1)))
    | "EqW", [w] => some (Block.eq w)
    | "Lt", [w] => some (lt w)
    | "Inc", [w] => some (binary w (add w) (wire 0) (constant 1))
    | "Mux", [n,w] => some (mux (n*w))
    | "CBD", [n,w,e] => some (cbd n w e)
    | "MatVec", [m,n,w] => some (matVec m n w)
    | "TMatVec", [m,n,w] => some (tMatVec m n w)
    | "MaskDot", [m,w] => some (maskDot m w)
    | "Decrypt", [n,w] => some (decrypt n w)
    | "AddMod", [w] => some (addMod w)
    | "SubMod", [w] => some (subMod w)
    | "MulMod", [w] => some (mulMod w)
    | "MulAddMod", [w] => some (mulAddMod w)
    | "ButterflyCT", [w] => some (butterflyCT w)
    | "ButterflyGS", [w] => some (butterflyGS w)
    | "Mask", [n,w] => some (mask (n*w))
    | "RAdd", [m,n,k] => some (ringAdd (m*n) k false)
    | "RSub", [m,n,k] => some (ringAdd (m*n) k true)
    | "MatMulT", [m,d,p,n,k] => some (matMulT m d p n k)
    | "VecMat", [m,d,n,k] => some (vecMat m d n k)
    | "Aut", [m,n,k,w,j,neg] => some (automorphism m n k w j neg)
    | "GInvT", [m,n,k] => some (digits m n k true)
    | "GDec", [m,n,k] => some (digits m n k false)
    | "ScaleG", [m,n,k] => some (scaleG m n k)
    | "MonoMul", [n,k,e,m] => some (monomial n k m e)
    | "LutCoefs", [n,k,b,e] => some (lutCoefs n k b e)
    | "Decode", [_,k] => some (decode k)
    | "EncBit", [_,k] => some (encBit k)
    | "RotBlocks", [w,n,k,s,neg] => some (rotBlocks w n k s neg)
    | "InBox", [m,n,k,b,c] => some (inBox (m*n) k b c)
    | "SampleU", [m,n,k] => some (sampleU (m*n) k)
    | "SampleBit", [_,n,k] => some (sampleBit n k)
    | "SampleCBD", [m,n,k,e] => some (sampleCBD (m*n) k e)
    | "SampleFlood", [m,n,k,b] => some (sampleWide (m*n) k b false)
    | "SampleBox", [m,n,k,b] => some (sampleWide (m*n) k b true)
    | "Field", [l,w,n,j,m,x] => some (field l w n j m x)
    | "TableParse", [s,b,t,n,v] => some (table s b t n v)
    | _, _ => none
  let valid := match name, ps with
    | "AddMod", [w] | "SubMod", [w] | "MulMod", [w] => some (residuesValid w 2)
    | "MulAddMod", [w] | "ButterflyCT", [w] | "ButterflyGS", [w] => some (residuesValid w 3)
    | _, _ => none
  return ⟨op,valid⟩

def inputs (env : String → Nat) (ps : List Port) (xs : List (List Nat)) (cs : List Bool) : Bus :=
  (ps.zip xs).foldr (fun (p,ys) tail =>
    let w := p.width.eval 0 env
    append (p.count.eval 0 env*w) (values w ys) tail) (fun i => cs.getD i false)

def outputs (env : String → Nat) (y : Bus) (offset : Nat) : List Port → List (List Nat)
  | [] => []
  | p :: ps =>
    let w := p.width.eval 0 env
    let n := p.count.eval 0 env
    ((List.range n).map fun i => bits w (fun j => y (offset+i*w+j))) ::
      outputs env y (offset+n*w) ps

def Kernel.eval (k : Kernel) (d : Component) (ps : List Nat) (xs : List (List Nat)) (cs : List Bool) :
    Option (List (List Nat)) :=
  let x := inputs (d.env ps) d.inputs xs cs
  if k.valid.all (fun b => b.run (inputs (d.env ps) d.inputs xs []) 0) then
    some (outputs (d.env ps) (k.data.run x) 0 d.outputs)
  else none

def Kernel.Correct (k : Kernel) (d : Component) (ps : List Nat) : Prop :=
  ∀ xs cs, d.Shaped ps d.inputs xs → cs.length = d.randAt ps →
    k.eval d ps xs cs = if d.require ps xs then some (d.meaning ps xs cs) else none

end SigabaNeo.Circuit.Direct

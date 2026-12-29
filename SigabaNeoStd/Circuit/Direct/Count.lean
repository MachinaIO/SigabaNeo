import SigabaNeoStd.Circuit.Direct.Program

/-! Count the installed NAND blocks without allocating the signal memory.
Reject dynamic stopping times for an exact input-independent report. -/
namespace SigabaNeo.Circuit.Direct

mutual
def depends (g : Implementation) (i : String) : Node → Bool
  | .call _ ps .. => ps.any (·.mentions i)
  | .seq ns => dependsAll g i ns
  | .loop j n b | .parallel j n b => n.mentions i || (i != j && depends g i b)
  | .select d c .. => ((Program.raw g).widthOf d.buf).mentions i ||
      ((Program.raw g).widthOf c.buf).mentions i
  | .gather d b x => ((Program.raw g).widthOf d.buf).mentions i ||
      ((Program.raw g).widthOf x.buf).mentions i || ((Program.raw g).lengthOf b).mentions i
  | _ => false

def dependsAll (g : Implementation) (i : String) : List Node → Bool
  | [] => false
  | n :: ns => depends g i n || dependsAll g i ns
end

mutual
def count (c : Context) : Node → Except String Nat
  | .seq ns => countAll c ns
  | .loop i n b | .parallel i n b => do
    let t := n.eval c.κ c.env
    if t = 0 then return 0
    let atIndex := fun j => count {c with env := bindVar c.env i j} b
    if !depends c.g i b then return t * (← atIndex 0)
    let mut total := 0
    for j in [:t] do total := total + (← atIndex j)
    return total
  | .until .. => throw "data-dependent stop requires a concrete run"
  | .invoke .. => throw "unexpanded subcircuit"
  | n => do return (← c.lower n).work

def countAll (c : Context) : List Node → Except String Nat
  | [] => pure 0
  | n :: ns => do return (← count c n) + (← countAll c ns)
end

def costs (g : Implementation) (κ : Nat) (lib : Library := library) :
    Except String (List (String × Nat)) :=
  g.algorithms.mapM fun a => do
    let w ← count ⟨g,κ,g.sizeEnv κ,lib⟩ (g.body a)
    return (a.name,w)

end SigabaNeo.Circuit.Direct

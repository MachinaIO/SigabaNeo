import PE.ExpLUT.Practical.IR.Artifact
import PE.ExpLUT.Practical.IR.Trace
import PE.ExpLUT.Practical.IR.Walk

/-! Portable runtime tests of the lowered branch table, sampler chain
and success / abort traces. Executed on both Lean releases. -/
open ExpLUTIR ExpLUTIR.Micro

private def ensure (h : Bool) (msg : String) : IO Unit := do
  unless h do throw (IO.userError msg)

private def tokens : Model := ⟨fun _ => Unit⟩

private def value : (t : Ty) → tokens.Value t
  | .pair a b => (value a,value b)
  | .unit | .bit | .pk | .key | .ct | .attr | .predicate | .targets | .columns | .phase
  | .poly _ | .vec .. | .mat .. | .publicRows | .cipherRow => ()

private def execute (fail : Option Op) : Interpreter tokens :=
  fun o _ => if fail == some o then none else some (value o.cod)

private def trace (s : Stage) (bad : Option Op) :=
  (program s).trace (m:=tokens) (execute bad) (Env.one (value s.input))

private def paths : Branches (List (Nat × Nat)) :=
  ⟨fun a => [(0,a)], fun xs d a => xs ++ [(d,a)]⟩

private def checkEdges (b : Nat) (hb : 0 < b) (field : Nat) : IO Unit := do
  let spec := node b 2 field hb
  let all := materialize (sweepOf paths spec (b*b))
  for i in List.finRange (b*b) do
    let e := i.val
    let lo := e%b
    let hi := e/b
    let want := [(0,field)] ++ (if lo == 0 then [] else [(lo,1+lo)]) ++
      (if hi == 0 then [] else [(b*hi,b+hi)])
    ensure (all i == want) s!"branch {e} at radix {b}, got {repr (all i)}"
    let k := (spec e).code.list (L:=Work) (fun _ => ())
    ensure (k.length == 5) "edge kernel count"

def main (_ : List String) : IO Unit := do
  let some d := readText source | throw (IO.userError "failed to read bundled source")
  let mut cuts := 0
  for s in [Stage.setup,.keyGen,.enc,.dec] do
    let ops := (d s).ops
    let full := trace s none
    ensure (full.2.isSome && full.1 == ops) "complete trace"
    for (o,i) in ops.zipIdx do
      let h := trace s (some o)
      ensure (h.2.isNone && h.1 == ops.take (i+1)) s!"abort at {repr o}"
      cuts := cuts+1
  let calls := column.list (L:=Kernel) Kernel.name
  ensure (calls == ["forwardTrap","gram","eliminate","sampleWhite","applyFactor",
    "inverse","round","residual","sampleG","finish"]) "sample order"
  for a in [0,1] do
    checkEdges 2 (by decide) a
    checkEdges 16 (by decide) a
  ensure (cuts == 29) "stage operation count"
  IO.println s!"Validated {cuts} abort prefixes, {calls.length} sampler kernels and 520 branch paths"

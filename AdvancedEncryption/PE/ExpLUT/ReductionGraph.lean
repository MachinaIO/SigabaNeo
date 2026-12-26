import PE.ExpLUT.ReductionOwn
import PE.ExpLUT.Game
import SigabaNeoStd.Machines.Graph.ExpLUTXf.Basic
import SigabaNeoStd.Machines.Graph.ExpLUTXf.VarPrefix
import SigabaNeoStd.Machines.Graph.Run

/-!
# The graph of the attribute-hiding reduction

From an adversary `A : Program 3` of the attribute-hiding game against ExpLUT at the index `κ`
(width `S`), this file builds the circular Ring-LWE distinguisher `reduction S κ A`, a `Program`
without oracle channels. Its graph contains the adversary's graph, as the Regev reduction does
(`SigabaNeoStd.Examples.Regev.ReductionGraph`), through the generic transformation
`SigabaNeo.Graph.OracleXf` (`SigabaNeoStd.Machines.Graph.ExpLUTXf.Basic`):

* the named sizes of `A`, unchanged;
* its own buffers (names starting with `r.`), then `A`'s buffers renamed with the prefix `a`;
* `A`'s subgraphs, transformed (`OracleXf.subgraph`), and one algorithm `main`.

`main` runs `setup`, then the body of `A`'s algorithm transformed by `OracleXf.top`, then the
selection check. Every `oracle` node of a channel `< 3` is replaced by `handle`, which answers the
query according to `simInstC` in `PE.ExpLUT.ReductionGoals`. The handler proceeds in four steps.

1. read the query word into `r.q` (its bits) and `r.ql` (its length), as `Program.wordOf` does
   (`QueryRead`; the other input regions are read too, for the same checks);
2. run the own algorithm of the channel (`sel`, `key`, `chal` of `PE.ExpLUT.ReductionOwn`),
   which leaves the answer word in `r.ans` and its length in `r.al` and updates the state of the
   experiment (`r.sel`, `r.used`, `r.xb`, `r.mpk`, `r.ct`, `r.Zm`); its loop variables are
   prefixed by `opre A` (`Node.pfx`), longer than every name of `A`, so that no own reference moves
   with a loop variable of `A`;
3. write the answer into the output regions, as `Program.wordIn` does (`PortWrite`,
   `LenRegion`);
4. zero the scratch buffers (`clear1` before the answer is written, `clear2` after).

An oracle node whose name is not a channel `< 3` stays an `oracle` node, which fails in a graph
without channels exactly as the adversary's run fails.

**The selection check.** `simInstC` outputs the adversary's word only when it selected an
attribute (`outWord`), and the empty word otherwise. The reduction cannot read the adversary's
output regions: their shapes are free for the adversary (it pays for the description of the shape
expressions only), so any read could cost more than the adversary. Instead the reduction fails when
nothing was selected: `gather` at the index `¬ sel` of the one-element buffer `r.one1` is out of
range exactly then, and a failed run outputs the empty word (`Program.runOracle`). Every attribute
word has `8 κ` bits, so the word `[true]` never decodes as an attribute (the second disjunct of
`outWord` is false).

**Setup.** Run the own algorithm `init` (it parses the instance word of the input region `r.x`
and writes the constants), and write the adversary's input word `pwOf κ` into `A`'s input
regions, as `Program.wordIn` does (`FillChunks`, `LenRegion`).
-/

noncomputable section

namespace AdvancedEncryption.ExpLUT.Red

open SigabaNeo SigabaNeo.Graph SigabaNeo.Graph.OracleXf Dim Arch

/-! ### Constants and buffers -/

/-- The constants of the reduction at the width `S` and the index `κ`, against an adversary: `L`
bounds the bits of a query, `W` is the width of lengths and counters. -/
structure Consts where
  S : ℕ
  κ : ℕ
  L : ℕ
  W : ℕ

namespace Consts

variable (C : Consts)

/-- The dimensions. -/
abbrev D : Dims := dims C.S C.κ

/-- The number of residues of an instance word (`R N` per half, `R` the rows of `circP`). -/
def nRes : ℕ := (Bridge.circP C.D).rows * C.D.N

/-- A bound on the bits of a residue mod `q`. -/
def nB : ℕ := Nat.size C.D.q

/-- **A bound on the bits of every instance word** (`PE.ExpLUT.ReductionNx.enc_length_le`): the
word frames the expanded matrix (`R N` rows of `N` framed residues) and lists `R N` framed residues,
each residue having at most `nB` bits. -/
def Nx : ℕ := 2 * (C.nRes * (2 * (1 * C.D.N * (2 * C.nB + 1)) + 1)) + 1 + C.nRes * (2 * C.nB + 1)

/-- The named sizes of the own code (`ownRaw`) at these constants. -/
def ownSizes : List (String × Size) :=
  ownRaw.sizes.map fun d =>
    if d.1 = "S" then (d.1, .const C.S) else if d.1 = "L" then (d.1, .const C.L)
    else if d.1 = "Wq" then (d.1, .const C.W) else if d.1 = "Nx" then (d.1, .const C.Nx) else d

/-- The values of the named sizes of the own code. -/
def oenv : String → ℕ := ({ ownRaw with sizes := C.ownSizes } : Implementation).sizeEnv C.κ

/-- The length of the answer buffer. -/
def Lans : ℕ := C.oenv "Lans"

/-- The bits of a public key word. -/
def Lmpk : ℕ := C.oenv "Lmpk"

/-- The bits of a secret key word. -/
def Lsk : ℕ := C.oenv "Lsk"

/-- The bits of a ciphertext word. -/
def Lct : ℕ := C.oenv "Lct"

/-- The adversary's input word. -/
def inp : List Bool := pwOf C.κ

/-- Its length. -/
def inpLen : ℕ := C.inp.length

end Consts

/-- The substitution of the named sizes of the own code by their values. -/
def osub (C : Consts) : String → Option Size := fun x =>
  if x ∈ ownRaw.sizes.map Prod.fst then some (.const (C.oenv x)) else none

/-- The prefix of the reduction's own buffers. -/
def rp : String := "r."

/-- **The body of the own algorithm `alg`**: subgraphs expanded, named sizes replaced by their
values, buffers renamed with the prefix `r.`. -/
def ownNode (C : Consts) (alg : String) : Node :=
  match ownRaw.algorithm? alg with
  | some a => (ownRaw.body a).map (osub C) (rp ++ ·)
  | none => .seq []

/-- The buffers of the own code, renamed, with constant shapes. -/
def ownBufs (C : Consts) : List Buffer :=
  ownRaw.buffers.map fun b =>
    ⟨rp ++ b.name, .const (b.length.eval C.κ C.oenv), .const (b.width.eval C.κ C.oenv)⟩

/-- The own buffers that are not scratch: the instance input, the constants written by `init`,
and the state of the experiment (`sel`, `used`, `xb`, `mpk`, `ct`, `Zm`). -/
def keptNames : List String :=
  ["x", "xl", "iaB", "ivB", "iad", "ivd", "iaH", "ivH", "one", "e10", "e01", "g0", "g1", "zero",
   "zbit", "zw", "Mn", "Cn", "Kn", "oneW", "sel", "used", "xb", "mpk", "ct", "Zm"]

/-- The scratch buffers, zeroed after every answer. -/
def scratch (C : Consts) : List Buffer :=
  (ownBufs C).filter (fun b => !(keptNames.map (rp ++ ·)).contains b.name) ++ [cbuf "r.l" 1 C.W]

/-- The length of the zero buffer `r.Z`: the longest scratch buffer. -/
def Zlen (C : Consts) : ℕ := (scratch C).foldl (fun m b => max m (b.length.eval 0 fun _ => 0)) 0

/-- The buffers of the reduction itself: the own code's, then the setup's and the check's. -/
def ownBuffers (C : Consts) : List Buffer :=
  ownBufs C ++ [cbuf "r.l" 1 C.W,
   cbuf "r.one1" 1 1, cbuf "r.t" 1 1, cbuf "r.t2" 1 1,
   cbuf "r.in" C.inpLen 1, cbuf "r.inl" 1 C.W, cbuf "r.il" 1 C.W, cbuf "r.Z" (Zlen C) 1]

/-! ### Operations -/

def oQR : Op := ⟨SigabaNeo.Examples.Regev.QueryRead, tmQR⟩
def oPW : Op := ⟨SigabaNeo.Examples.Regev.PortWrite, tmPW⟩
def oLR : Op := ⟨SigabaNeo.Examples.Regev.LenRegion, tmLR⟩
def oFC : Op := ⟨SigabaNeo.Examples.Regev.FillChunks, tmFC⟩
def oConst : Op := ⟨SigabaNeo.Examples.Regev.Const, tmConst⟩
def oAndNot : Op := ⟨SigabaNeo.Examples.Regev.AndNot, tmAndNot⟩

/-! ### The handler subgraph -/

section Handle

variable (C : Consts)

/-- Read the query word into `r.q` (its bits) and `r.ql` (its length); the input regions after
the second are read first, for their checks only. -/
def readQuery (ins : List (Ref × Size × Size)) : Node :=
  .seq ((ins.drop 2).map (fun (r, c, w) =>
      .call oQR [c, w, cs 0, cs 0, cs C.L, cs C.W] [r, fr "r.ql"] [fr "r.q", fr "r.ql"]) ++
    match ins with
    | [] => []
    | [(r, c, w)] => [.call oQR [c, w, cs 0, cs 0, cs C.L, cs C.W] [r, fr "r.ql"]
        [fr "r.q", fr "r.ql"]]
    | (r, c, w) :: (r', c', w') :: _ => [.call oQR [c, w, c', w', cs C.L, cs C.W] [r, r']
        [fr "r.q", fr "r.ql"]])

/-- Write the answer word, the first `k` of the `len` bits at `y`, into the output regions. -/
def writeAnswer (outs : List (Ref × Size × Size)) (y : Ref) (len : ℕ) (k : Ref) : Node :=
  match outs with
  | [] => .seq []
  | (r, c, w) :: rest =>
    .seq (.call oPW [c, w, cs len, cs C.W] [y, k] [r, fr "r.l"] ::
      rest.map fun (r, c, w) => .call oLR [c, w, cs C.W] [fr "r.l"] [r])

/-- The scratch buffers that hold the answer until it is written: `r.ans`, `r.al`, `r.l`. -/
def ansNames : List String := ["r.ans", "r.al", "r.l"]

/-- Zero the scratch buffers except the answer (after the own algorithm). -/
def clear1 : Node :=
  .seq (((scratch C).filter fun b => !ansNames.contains b.name).map fun b =>
    .copy (fr b.name) (fr "r.Z") b.length)

/-- Zero the answer buffers (after the answer is written). -/
def clear2 : Node :=
  .seq (((scratch C).filter fun b => ansNames.contains b.name).map fun b =>
    .copy (fr b.name) (fr "r.Z") b.length)

/-- The prefix of the own loop variables inside `A`'s graph: longer than every name of `A`
(`OracleXf.pre`) and distinct from the other variables of the transformation (`jv`, `wb`, `wl`),
so that the own references never move with a loop variable of `A`. -/
def opre (A : Implementation) : String := pre A ++ "o"

/-- The own algorithm of channel `i`. -/
def chanAlg (i : ℕ) : String := match i with | 0 => "sel" | 1 => "key" | _ => "chal"

/-- The replacement of the oracle node `o` with input and output regions (reference, count,
width): read the query, run the own algorithm of the channel (it leaves the answer word in
`r.ans` and its length in `r.al`), zero the other scratch buffers, write the answer, zero the
answer buffers. The own algorithm and `clear1` run with their variables prefixed by `q`
(`Node.pfx`); the reduction uses `q = opre A`. -/
def handle (q : String) (o : String) (ins outs : List (Ref × Size × Size)) : Node :=
  match o.toNat? with
  | some i =>
    if i < 3 then
      .seq [readQuery C ins, Node.pfx q (.seq [ownNode C (chanAlg i), clear1 C]),
        writeAnswer C outs (fr "r.ans") C.Lans (fr "r.al"), clear2 C]
    else .oracle o [] []
  | none => .oracle o [] []

end Handle

/-! ### Setup and the selection check -/

section Setup

variable (C : Consts)

/-- Write `A`'s input word into the regions `ins` of shapes `shapes`, from `r.in` and `r.inl`, as
`Program.wordIn` does (as in the Regev reduction: the shapes enter as `A`'s declared expressions). -/
def fillInputs (A : Implementation) (ins : List String) (shapes : List (ℕ × ℕ)) : List Node :=
  match ins.zip shapes with
  | [] => []
  | (b, (n0, w0)) :: rest =>
    [.call oConst [cs C.W, cs (min C.inpLen (n0 * w0))] [] [fr "r.il"],
     .call oFC [lexp A b, wexp A b, cs C.inpLen, cs C.W] [fr "r.in", fr "r.inl"] [fr (ap ++ b)]] ++
    rest.map fun (b, _) => .call oLR [lexp A b, wexp A b, cs C.W] [fr "r.il"] [fr (ap ++ b)]

/-- The bits of the adversary's input word, written one by one into `r.in`. -/
def inputBits : List Node :=
  C.inp.zipIdx.filterMap fun (b, i) =>
    if b then some (.call oConst [cs 1, cs 1] [] [frc "r.in" i]) else none

/-- Write the constants and the adversary's input. -/
def setup (A : Implementation) (ins : List String) (shapes : List (ℕ × ℕ)) : Node :=
  .seq ([ownNode C "init",
    .call oConst [cs 1, cs 1] [] [fr "r.one1"],
    .call oConst [cs C.W, cs C.inpLen] [] [fr "r.inl"]] ++
    inputBits C ++ fillInputs C A ins shapes)

/-- Fail unless an attribute was selected: `r.one1` has one element, read at the index `¬ sel`. -/
def selCheck : Node :=
  .seq [.call oAndNot [] [fr "r.one1", fr "r.sel"] [fr "r.t"],
    .gather (fr "r.t2") "r.one1" (fr "r.t")]

end Setup

/-! ### The reduction -/

/-- The algorithm of the reduction. -/
def mainAlg (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) : Algorithm :=
  ⟨"main", ["r.x", "r.xl"], a.outputs.map (ap ++ ·),
    .seq [setup C A a.inputs (Program.shapes A kA a.inputs), top A (handle C (opre A)) a.body,
      selCheck]⟩

/-- The reduction's graph around the algorithm `a` of `A`. -/
def rgraph (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) : Implementation where
  name := "reduction"
  sizes := A.sizes
  buffers := ownBuffers C ++ A.buffers.map (Buffer.prefixed ap)
  subgraphs := A.subgraphs.map (subgraph A (handle C (opre A)))
  algorithms := [mainAlg C A kA a]

/-- The constants against `A` at the width `S` and the index `κ`: a query has at most `A.cost`
bits (the adversary pays the glue of its first region). -/
def consts (S κ : ℕ) (A : Program 3) : Consts :=
  let C0 : Consts := { S, κ, L := A.cost + 1, W := 0 }
  { C0 with W := C0.L + C0.Lans + C0.Nx + C0.inpLen + 8 * κ + 8 }

/-- The empty program (no algorithm): its run outputs the empty word. -/
def emptyProgram : Program := ⟨{ name := "empty", buffers := [], algorithms := [] }, "main", 0⟩

/-- **The circular Ring-LWE distinguisher** built from the adversary `A` at the width `S` and the
index `κ`: a program without oracle channels that runs `A` against the simulated experiment. When
`A`'s algorithm does not exist or rejects its own input, `A` outputs the empty word and so does
the reduction. -/
def reduction (S κ : ℕ) (A : Program 3) : Program :=
  match A.graph.algorithm? A.alg with
  | some a =>
    if A.graph.inputsFit A.κ a.inputs
        ((Program.wordIn (Program.shapes A.graph A.κ a.inputs) (pwOf κ)).map List.toArray) then
      ⟨rgraph (consts S κ A) A.graph A.κ a, "main", A.κ⟩
    else emptyProgram
  | none => emptyProgram

/-- The algorithm of the reduction is `main`. -/
theorem reduction_alg (S κ : ℕ) (A : Program 3) : (reduction S κ A).alg = "main" := by
  unfold reduction
  split
  · split <;> rfl
  · rfl

end AdvancedEncryption.ExpLUT.Red

end

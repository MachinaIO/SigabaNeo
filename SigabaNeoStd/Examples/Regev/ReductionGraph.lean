import SigabaNeoStd.Examples.Regev.Impl
import SigabaNeoStd.Examples.Regev.ReductionParse
import SigabaNeoStd.Examples.Regev.Spec
import SigabaNeoStd.Machines.Graph.Rename
import SigabaNeoStd.Machines.Graph.Run

/-!
# The graph of the IND-CPA reduction

From an adversary `A : Program 5` of the left-or-right game against the Regev scheme, at the game
index `κ` and the challenge bit `b`, this file builds the LWE distinguisher `reduction κ A b`, a
`Program` without oracle channels. Its graph contains the adversary's graph:

* the named sizes of `A`, unchanged;
* its own buffers (names starting with `r.`), then `A`'s buffers renamed with the prefix `a`;
* `A`'s subgraphs, transformed (`Red.subgraph`), and one algorithm `main`.

`main` runs `setup`, then the body of `A`'s algorithm transformed by `Node.xf`: every node is
renamed as by `Node.prefixed`, and every `oracle` node of a game channel is replaced by the
subgraph `Red.handle`, which answers the query as the simulated game (`simHandler`) does:

1. read the query word from the first two input regions, as `Program.wordOf` does (`QueryRead`;
   the other input regions are read too, for the same checks);
2. compute the answer word in the buffer `r.a`: channel `1`, the random oracle, scans the table
   (keys, lengths, values, count) slot by slot in a `loop`, draws a fresh value and appends it at
   slot `cnt` in a second `loop`; channel `3` is the public key `r.pk`; channel `4` decodes the
   left-or-right query (`DecodeLR`) and encrypts the chosen bit with fresh coins; channels `0`
   and `2` answer the empty word;
3. write the answer into the output regions, as `Program.wordIn` does (`PortWrite`,
   `LenRegion`);
4. zero the scratch buffers.

An oracle node whose name is not a channel `< 5` stays an `oracle` node, which fails in a graph
without channels exactly as the adversary's run fails.

**Widths inside subgraphs.** The replacement reads and writes the adversary's regions with IRs
whose port widths are those of the buffers. Inside a subgraph a buffer parameter has no width of
its own, so every transformed subgraph takes the widths as extra size parameters: `wb x` for its
buffer parameter `x` and `wl x` for the buffer literally named `x`, for every name `x` of `GN`.
An `invoke` passes them; at the top level they are the widths of the declared buffers
(`Red.wexp`). These parameter names start with a prefix longer than every name of `A`
(`Red.pre`), so they never meet a name of `A`.

`setup` decodes the LWE instance word (`ParseSample`), draws the seed `ρ`, writes the public key
word `ρ ++ vecWord b`, writes the first entry `(ρ, matWord A)` of the table, and writes `A`'s
input word `input κ` into `A`'s input regions, as `Program.wordIn` does (`FillChunks`,
`LenRegion`).
-/

namespace SigabaNeo.Examples.Regev

namespace Red

open SigabaNeo.Graph
open RegevPKE (rows dim width matrixBits)

/-! ### Names of `A` -/

mutual
/-- Every name occurring in a node: buffers, oracle and subgraph names, loop variables and the
variables of every size. -/
def Node.names : Node → List String
  | .call _ ps ins outs => ps.flatMap Size.vars ++ (ins ++ outs).flatMap refNames
  | .seq ns => Node.namesAll ns
  | .parallel i n b | .loop i n b => i :: n.vars ++ Node.names b
  | .until i m s b => i :: m.vars ++ refNames s ++ Node.names b
  | .copy d s c => refNames d ++ refNames s ++ c.vars
  | .select d c a b => [d, c, a, b].flatMap refNames
  | .gather d buf x => buf :: refNames d ++ refNames x
  | .oracle o ins outs => o :: (ins ++ outs).flatMap fun (r, c) => refNames r ++ c.vars
  | .invoke s sz bufs => s :: sz.flatMap Size.vars ++ bufs

/-- `Node.names` of a list. -/
def Node.namesAll : List Node → List String
  | [] => []
  | n :: ns => Node.names n ++ Node.namesAll ns

/-- The names of a reference. -/
def refNames (r : Ref) : List String :=
  r.buf :: r.idx.base.vars ++ r.idx.terms.flatMap fun (v, c) => v :: c.vars
end

/-- Every name occurring in a graph. -/
def names (A : Implementation) : List String :=
  A.sizes.flatMap (fun (x, e) => x :: e.vars) ++
  A.buffers.flatMap (fun b => b.name :: b.length.vars ++ b.width.vars) ++
  A.subgraphs.flatMap (fun g => g.name :: g.sizeParams ++ g.bufParams ++ Node.names g.body) ++
  A.algorithms.flatMap (fun a => a.name :: a.inputs ++ a.outputs ++ Node.names a.body)

/-- A prefix longer than every name of `A`. -/
def pre (A : Implementation) : String :=
  String.ofList (List.replicate ((names A).foldl (fun k x => max k x.length) 0 + 1) '#')

/-- The width parameter of the buffer parameter `x`. -/
def wb (A : Implementation) (x : String) : String := pre A ++ "b" ++ x

/-- The width parameter of the buffer literally named `x`. -/
def wl (A : Implementation) (x : String) : String := pre A ++ "l" ++ x

/-- The loop variable of the table scans. -/
def jv (A : Implementation) : String := pre A ++ "j"

/-- The buffer names a subgraph may reach: the buffers named in every subgraph and the buffer
parameters. -/
def GN (A : Implementation) : List String :=
  A.subgraphs.flatMap fun g => g.bufParams ++ Node.names g.body

/-- The width of the declared buffer `x` (`0` if there is none), as `widthAt` reads it. -/
def wexp (A : Implementation) (x : String) : Size := ((A.buffer? x).map (·.width)).getD 0

/-- The declared length of a buffer of `A`. -/
def lexp (A : Implementation) (x : String) : Size := ((A.buffer? x).map (·.length)).getD 0

/-! ### The transformation -/

/-- The prefix of `A`'s buffers in the reduction's graph. -/
def ap : String := "a"

section Xf

variable (A : Implementation)
  (R : String → List (Ref × Size × Size) → List (Ref × Size × Size) → Node)

/-- The width arguments of an `invoke s _ bufs` for the buffer parameters of `s`: the width of the
argument buffer, or of the buffer literally named as the parameter when no argument is given. -/
def wbArgs (ctx ctxL : String → Size) (s : String) (bufs : List String) : List Size :=
  match A.subgraphs.find? (·.name == s) with
  | some g => g.bufParams.zipIdx.map fun (x, i) => (bufs[i]?.map ctx).getD (ctxL x)
  | none => []

mutual
/-- The transformation of a node, with `ctx x` the width of the buffer named `x` in scope and
`ctxL x` the width of the buffer literally named `x`. -/
def Node.xf (ctx ctxL : String → Size) : Node → Node
  | .call op ps ins outs => .call op ps (ins.map (Ref.prefixed ap)) (outs.map (Ref.prefixed ap))
  | .seq ns => .seq (Node.xfAll ctx ctxL ns)
  | .parallel i n b => .parallel i n (Node.xf ctx ctxL b)
  | .loop i n b => .loop i n (Node.xf ctx ctxL b)
  | .until i m s b => .until i m (s.prefixed ap) (Node.xf ctx ctxL b)
  | .copy d s c => .copy (d.prefixed ap) (s.prefixed ap) c
  | .select d c a b => .select (d.prefixed ap) (c.prefixed ap) (a.prefixed ap) (b.prefixed ap)
  | .gather d buf x => .gather (d.prefixed ap) (ap ++ buf) (x.prefixed ap)
  | .oracle o ins outs => R o (ins.map fun (r, c) => (r.prefixed ap, c, ctx r.buf))
      (outs.map fun (r, c) => (r.prefixed ap, c, ctx r.buf))
  | .invoke s sz bufs => .invoke s (wbArgs A ctx ctxL s bufs ++ (GN A).map ctxL ++ sz)
      (bufs.map (ap ++ ·))

/-- `Node.xf` on a list. -/
def Node.xfAll (ctx ctxL : String → Size) : List Node → List Node
  | [] => []
  | n :: ns => Node.xf ctx ctxL n :: Node.xfAll ctx ctxL ns
end

/-- The transformed subgraph: width parameters first, then the size parameters of `g`. -/
def subgraph (g : Subgraph) : Subgraph where
  name := g.name
  sizeParams := g.bufParams.map (wb A) ++ (GN A).map (wl A) ++ g.sizeParams
  bufParams := g.bufParams.map (ap ++ ·)
  body := Node.xf A R (fun x => .var (if x ∈ g.bufParams then wb A x else wl A x))
    (fun x => .var (wl A x)) g.body

/-- The transformation at the top level, where every name is a declared buffer. -/
def top (n : Node) : Node := Node.xf A R (wexp A) (wexp A) n

end Xf

/-! ### Constants and buffers of the reduction -/

/-- The constants of the reduction at the game index `κ`, against `A`. -/
structure Consts where
  κ : ℕ
  /-- The bound on the bits of a query (keys of the table). -/
  L : ℕ
  /-- The slots of the table. -/
  Q : ℕ
  /-- The width of lengths and counters. -/
  W : ℕ
  /-- The challenge bit. -/
  bit : Bool

namespace Consts

variable (C : Consts)

def m : ℕ := rows C.κ
def n : ℕ := dim C.κ
def K : ℕ := width C.κ
def V : ℕ := matrixBits C.κ
/-- The bits of the public key word. -/
def PK : ℕ := C.κ + C.m * C.K
/-- The bits of a ciphertext word. -/
def CT : ℕ := C.n * C.K + C.K
/-- The length of the answer buffer. -/
def Lans : ℕ := C.V + C.PK + C.CT
/-- The length of the input region of the reduction. -/
def Nx : ℕ := instanceBound C.m C.n C.K
/-- The length of the zero buffer. -/
def Z : ℕ := C.L + C.Lans + C.m + C.n + 1

end Consts

/-- A buffer of constant shape. -/
def cbuf (name : String) (len wid : ℕ) : Buffer := ⟨name, .const len, .const wid⟩

/-- A reference to element `0` of a buffer. -/
def fr (b : String) : Ref := { buf := b }

/-- A reference at a constant offset. -/
def frc (b : String) (k : ℕ) : Ref := { buf := b, idx := { base := .const k } }

/-- A reference at `c` times the loop variable `j`. -/
def frj (b : String) (j : String) (c : ℕ) : Ref := { buf := b, idx := { terms := [(j, .const c)] } }

/-- The scratch buffers, zeroed after every answer. -/
def scratch (C : Consts) : List Buffer :=
  [cbuf "r.q" C.L 1, cbuf "r.k" 1 C.W, cbuf "r.a" C.Lans 1, cbuf "r.al" 1 C.W,
   cbuf "r.l" 1 C.W, cbuf "r.j" 1 C.W, cbuf "r.lt" 1 1, cbuf "r.eq" 1 1, cbuf "r.t" 1 1,
   cbuf "r.hit" 1 1, cbuf "r.fd" 1 1, cbuf "r.y" C.V 1, cbuf "r.wr" 1 1, cbuf "r.ok" 1 1,
   cbuf "r.mu" 1 1, cbuf "r.r" C.m 1, cbuf "r.U" C.n C.K, cbuf "r.v" 1 C.K]

/-- The buffers of the reduction itself. -/
def ownBuffers (C : Consts) (inpLen : ℕ) : List Buffer :=
  [cbuf "r.x" C.Nx 1, cbuf "r.xl" 1 C.W,
   cbuf "r.A" (C.m * C.n) C.K, cbuf "r.b" C.m C.K, cbuf "r.pk" C.PK 1, cbuf "r.bit" 1 1,
   cbuf "r.used" 1 1,
   cbuf "r.keys" (C.Q * C.L) 1, cbuf "r.lens" C.Q C.W, cbuf "r.vals" (C.Q * C.V) 1,
   cbuf "r.cnt" 1 C.W,
   cbuf "r.Vn" 1 C.W, cbuf "r.PKn" 1 C.W, cbuf "r.CTn" 1 C.W, cbuf "r.zero" 1 C.W,
   cbuf "r.in" inpLen 1, cbuf "r.inl" 1 C.W, cbuf "r.il" 1 C.W, cbuf "r.Z" C.Z 1] ++ scratch C

/-! ### Operations -/

def oQR : Op := ⟨QueryRead, QueryRead.tm⟩
def oPW : Op := ⟨PortWrite, PortWrite.tm⟩
def oLR : Op := ⟨LenRegion, LenRegion.tm⟩
def oFC : Op := ⟨FillChunks, FillChunks.tm⟩
def oConst : Op := ⟨Const, Const.tm⟩
def oLt : Op := ⟨Lt, Lt.tm⟩
def oEqW : Op := ⟨EqW, EqW.tm⟩
def oKeyEq : Op := ⟨KeyEq, KeyEq.tm⟩
def oAnd : Op := ⟨And, And.tm⟩
def oOr : Op := ⟨Or, Or.tm⟩
def oAndNot : Op := ⟨AndNot, AndNot.tm⟩
def oMux : Op := ⟨Mux, Mux.tm⟩
def oInc : Op := ⟨Inc, Inc.tm⟩
def oUnif : Op := ⟨Uniform, Uniform.tm⟩
def oDec : Op := ⟨DecodeLR, DecodeLR.tm⟩
def oTMV : Op := ⟨TMatVec, TMatVec.tm⟩
def oMD : Op := ⟨MaskDot, MaskDot.tm⟩
def oUnpack : Op := ⟨Unpack, Unpack.tm⟩
def oParse : Op := ⟨ParseSample, ParseSample.tm⟩

/-- A constant size. -/
abbrev cs (k : ℕ) : Size := .const k

/-! ### The handler subgraph -/

section Handle

variable (C : Consts) (j : String)

/-- Read the query word into `r.q` (its bits) and `r.k` (its length); the input regions after the
second are read first, for their checks only. -/
def readQuery (ins : List (Ref × Size × Size)) : Node :=
  .seq ((ins.drop 2).map (fun (r, c, w) =>
      .call oQR [c, w, cs 0, cs 0, cs C.L, cs C.W] [r, fr "r.k"] [fr "r.q", fr "r.k"]) ++
    match ins with
    | [] => []
    | [(r, c, w)] => [.call oQR [c, w, cs 0, cs 0, cs C.L, cs C.W] [r, fr "r.k"]
        [fr "r.q", fr "r.k"]]
    | (r, c, w) :: (r', c', w') :: _ => [.call oQR [c, w, c', w', cs C.L, cs C.W] [r, r']
        [fr "r.q", fr "r.k"]])

/-- Write the answer word, the first `k` of the `len` bits at `y`, into the output regions. -/
def writeAnswer (outs : List (Ref × Size × Size)) (y : Ref) (len : ℕ) (k : Ref) : Node :=
  match outs with
  | [] => .seq []
  | (r, c, w) :: rest =>
    .seq (.call oPW [c, w, cs len, cs C.W] [y, k] [r, fr "r.l"] ::
      rest.map fun (r, c, w) => .call oLR [c, w, cs C.W] [fr "r.l"] [r])

/-- The random oracle on the query `(r.q, r.k)`: the value of the first slot `< cnt` with that key,
or a fresh value appended at slot `cnt`. The answer is in `r.a`. -/
def lookup : Node :=
  .seq [
    .loop j (cs C.Q) (.seq [
      .call oConst [cs C.W, .var j] [] [fr "r.j"],
      .call oLt [cs C.W] [fr "r.j", fr "r.cnt"] [fr "r.lt"],
      .call oKeyEq [cs C.L, cs C.W] [fr "r.q", fr "r.k", frj "r.keys" j C.L, frj "r.lens" j 1]
        [fr "r.eq"],
      .call oAnd [] [fr "r.eq", fr "r.lt"] [fr "r.t"],
      .call oAndNot [] [fr "r.t", fr "r.fd"] [fr "r.hit"],
      .call oMux [cs C.V, cs 1] [fr "r.hit", frj "r.vals" j C.V, fr "r.a"] [fr "r.a"],
      .call oOr [] [fr "r.fd", fr "r.hit"] [fr "r.fd"]]),
    .call oUnif [cs C.V, cs 1] [] [fr "r.y"],
    .call oMux [cs C.V, cs 1] [fr "r.fd", fr "r.a", fr "r.y"] [fr "r.a"],
    .loop j (cs C.Q) (.seq [
      .call oConst [cs C.W, .var j] [] [fr "r.j"],
      .call oEqW [cs C.W] [fr "r.j", fr "r.cnt"] [fr "r.eq"],
      .call oAndNot [] [fr "r.eq", fr "r.fd"] [fr "r.wr"],
      .call oMux [cs C.L, cs 1] [fr "r.wr", fr "r.q", frj "r.keys" j C.L] [frj "r.keys" j C.L],
      .call oMux [cs 1, cs C.W] [fr "r.wr", fr "r.k", frj "r.lens" j 1] [frj "r.lens" j 1],
      .call oMux [cs C.V, cs 1] [fr "r.wr", fr "r.y", frj "r.vals" j C.V]
        [frj "r.vals" j C.V]]),
    .call oInc [cs C.W] [fr "r.cnt"] [fr "r.j"],
    .call oMux [cs 1, cs C.W] [fr "r.fd", fr "r.cnt", fr "r.j"] [fr "r.cnt"]]

/-- The challenge on the query `(r.q, r.k)`: the encryption of the chosen bit with fresh coins in
`r.a`, its length in `r.al` (`0` when the query is not a left-or-right query or the challenge was
answered). -/
def challenge : Node :=
  .seq [
    .call oDec [cs C.L, cs C.W] [fr "r.q", fr "r.k", fr "r.used", fr "r.bit"]
      [fr "r.ok", fr "r.mu", fr "r.used"],
    .call oUnif [cs C.m, cs 1] [] [fr "r.r"],
    .call oTMV [cs C.m, cs C.n, cs C.K] [fr "r.A", fr "r.r"] [fr "r.U"],
    .call oMD [cs C.m, cs C.K] [fr "r.b", fr "r.r", fr "r.mu"] [fr "r.v"],
    .call oUnpack [cs C.n, cs C.K] [fr "r.U"] [fr "r.a"],
    .call oUnpack [cs 1, cs C.K] [fr "r.v"] [frc "r.a" (C.n * C.K)],
    .select (fr "r.al") (fr "r.ok") (fr "r.CTn") (fr "r.zero")]

/-- Zero the scratch buffers. -/
def clear : Node :=
  .seq ((scratch C).map fun b => .copy (fr b.name) (fr "r.Z") b.length)

/-- The answer of channel `i` written into the output regions. -/
def answer (i : ℕ) (outs : List (Ref × Size × Size)) : Node :=
  match i with
  | 1 => .seq [lookup C j, writeAnswer C outs (fr "r.a") C.V (fr "r.Vn")]
  | 3 => writeAnswer C outs (fr "r.pk") C.PK (fr "r.PKn")
  | 4 => .seq [challenge C, writeAnswer C outs (fr "r.a") C.CT (fr "r.al")]
  | _ => writeAnswer C outs (fr "r.a") 0 (fr "r.zero")

/-- The replacement of the oracle node `o` with input and output regions (reference, count,
width). -/
def handle (o : String) (ins outs : List (Ref × Size × Size)) : Node :=
  match o.toNat? with
  | some i => if i < 5 then .seq [readQuery C ins, answer C j i outs, clear C] else .oracle o [] []
  | none => .oracle o [] []

end Handle

/-! ### Setup -/

section Setup

variable (C : Consts)

/-- Write `A`'s input word (`κ` ones) into the regions `ins` of shapes `shapes`. The shapes of
the regions are passed as `A`'s declared expressions, never as their values: a short expression
can denote a length whose numeral is long. Only the length of the word, at most `inpLen`, is a
constant. -/
def fillInputs (A : Implementation) (ins : List String) (shapes : List (ℕ × ℕ)) (inpLen : ℕ) :
    List Node :=
  match ins.zip shapes with
  | [] => []
  | (b, (n0, w0)) :: rest =>
    [.call oConst [cs C.W, cs (min inpLen (n0 * w0))] [] [fr "r.il"],
     .call oFC [lexp A b, wexp A b, cs inpLen, cs C.W] [fr "r.in", fr "r.inl"] [fr (ap ++ b)]] ++
    rest.map fun (b, _) => .call oLR [lexp A b, wexp A b, cs C.W] [fr "r.il"] [fr (ap ++ b)]

/-- Decode the instance, draw the seed, write the public key, the first table entry and the
adversary's input. -/
def setup (A : Implementation) (j : String) (ins : List String) (shapes : List (ℕ × ℕ)) : Node :=
  .seq ([
    .call oParse [cs C.m, cs C.n, cs C.K, cs C.Nx, cs C.W] [fr "r.x", fr "r.xl"]
      [fr "r.A", fr "r.b"],
    .call oUnif [cs C.κ, cs 1] [] [fr "r.pk"],
    .call oUnpack [cs C.m, cs C.K] [fr "r.b"] [frc "r.pk" C.κ],
    .call oConst [cs 1, cs C.bit.toNat] [] [fr "r.bit"],
    .call oConst [cs C.W, cs C.V] [] [fr "r.Vn"],
    .call oConst [cs C.W, cs C.PK] [] [fr "r.PKn"],
    .call oConst [cs C.W, cs C.CT] [] [fr "r.CTn"],
    .call oConst [cs C.W, cs C.κ] [] [fr "r.inl"],
    .loop j (cs C.κ) (.call oConst [cs 1, cs 1] [] [frj "r.in" j 1]),
    .copy (fr "r.keys") (fr "r.pk") (cs C.κ),
    .call oConst [cs C.W, cs C.κ] [] [fr "r.lens"],
    .call oUnpack [cs (C.m * C.n), cs C.K] [fr "r.A"] [fr "r.vals"],
    .call oConst [cs C.W, cs 1] [] [fr "r.cnt"]] ++
    fillInputs C A ins shapes C.κ)

end Setup

/-! ### The reduction -/

/-- The algorithm of the reduction. -/
def mainAlg (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) : Algorithm :=
  ⟨"main", ["r.x", "r.xl"], a.outputs.map (ap ++ ·),
    .seq [setup C A (jv A) a.inputs (Program.shapes A kA a.inputs), top A (handle C (jv A)) a.body]⟩

/-- The reduction's graph around the algorithm `a` of `A`. -/
def rgraph (C : Consts) (A : Implementation) (kA : ℕ) (a : Algorithm) : Implementation where
  name := "reduction"
  sizes := A.sizes
  buffers := ownBuffers C C.κ ++ A.buffers.map (Buffer.prefixed ap)
  subgraphs := A.subgraphs.map (subgraph A (handle C (jv A)))
  algorithms := [mainAlg C A kA a]

end Red

open Red
open RegevPKE (rows dim width matrixBits)

/-- The constants against `A` at `κ`: queries and the table are bounded by `A`'s cost. -/
def Red.consts (κ : ℕ) (A : Program 5) (b : Bool) : Consts :=
  let L := A.cost + κ
  let Q := A.cost + 1
  { κ, L, Q, W := L + Q + matrixBits κ + 2 * (κ + rows κ * width κ + dim κ * width κ + width κ) +
      instanceBound (rows κ) (dim κ) (width κ) + 1, bit := b }

/-- The LWE distinguisher built from the adversary `A` and the challenge bit `b`: a program
without oracle channels that runs `A` against the simulated game. When `A`'s algorithm does not
exist or rejects its own input, `A` outputs the empty word and so does the reduction. -/
noncomputable def reduction (κ : ℕ) (A : Program 5) (b : Bool) : Program :=
  match A.graph.algorithm? A.alg with
  | some a =>
    if A.graph.inputsFit A.κ a.inputs
        ((Program.wordIn (Program.shapes A.graph A.κ a.inputs) (input κ)).map List.toArray) then
      ⟨Red.rgraph (Red.consts κ A b) A.graph A.κ a, "main", A.κ⟩
    else ⟨{ name := "empty", buffers := [], algorithms := [] }, "main", 0⟩
  | none => ⟨{ name := "empty", buffers := [], algorithms := [] }, "main", 0⟩

end SigabaNeo.Examples.Regev

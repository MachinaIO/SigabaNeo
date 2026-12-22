import PE.ExpLUT.Practical.IR.Artifact

/-! Typed microprograms for the sampler. The dimensions of the LDL and radix-two recurrences are in the syntax. -/
namespace ExpLUTIR
set_option autoImplicit false

namespace Micro

/-- A straight-line subprogram. A transition may name a bounded
parallel map or scan. It cannot branch around a type change. -/
inductive Chain {S : Type} (L : S → S → Type) : S → S → Type where
  | stop {a} : Chain L a a
  | step {a b c} (command : L a b) (rest : Chain L b c) : Chain L a c

variable {S : Type} {L : S → S → Type} {a b c : S}

def Chain.append {a b : S} (p : Chain L a b) (q : Chain L b c) : Chain L a c :=
  match p with
  | .stop => q
  | .step i next => .step i (next.append q)

abbrev Runner (L : S → S → Type) (V : S → Type) :=
  {i j : S} → L i j → V i → Option (V j)

def Chain.run {V : S → Type} (exec : Runner L V) {a b : S} :
    Chain L a b → V a → Option (V b)
  | .stop, x => some x
  | .step i next, x => (exec i x).bind (next.run exec)

theorem Chain.composition {V : S → Type} (exec : Runner L V) (p : Chain L a b)
    (q : Chain L b c) (x : V a) :
    (p.append q).run (V:=V) (L:=L) exec x =
      (p.run (V:=V) (L:=L) exec x).bind (fun z => q.run (V:=V) (L:=L) exec z) := by
  induction p with
  | stop => rfl
  | step i next ih =>
    rw [append,run,run,Option.bind_assoc]
    apply congrArg (Option.bind _)
    funext z
    exact ih q z

def Chain.list {T : Type} (label : {i j : S} → L i j → T) {a b : S} : Chain L a b → List T
  | .stop => []
  | .step i next => label i :: next.list label

/-- One column. A reusable factor handle separates setup and drawing. -/
inductive Port where
  | trap | spectrum | matrix | factor | white | colored | centers
  | perturbed | syndrome | digits | output
  deriving Repr, DecidableEq

inductive Kernel : Port → Port → Type where
  | forwardTrap : Kernel .trap .spectrum
  | gram : Kernel .spectrum .matrix
  | eliminate : Kernel .matrix .factor
  | sampleWhite : Kernel .factor .white
  | applyFactor : Kernel .white .colored
  | inverse : Kernel .colored .centers
  | round : Kernel .centers .perturbed
  | residual : Kernel .perturbed .syndrome
  | sampleG : Kernel .syndrome .digits
  | finish : Kernel .digits .output

def Kernel.name : {i j : Port} → Kernel i j → String
  | _,_,.forwardTrap => "forwardTrap"
  | _,_,.gram => "gram"
  | _,_,.eliminate => "eliminate"
  | _,_,.sampleWhite => "sampleWhite"
  | _,_,.applyFactor => "applyFactor"
  | _,_,.inverse => "inverse"
  | _,_,.round => "round"
  | _,_,.residual => "residual"
  | _,_,.sampleG => "sampleG"
  | _,_,.finish => "finish"

def prepare : Chain Kernel .trap .factor :=
  .step .forwardTrap (.step .gram (.step .eliminate .stop))

def draw : Chain Kernel .factor .output :=
  .step .sampleWhite (.step .applyFactor (.step .inverse (.step .round
    (.step .residual (.step .sampleG (.step .finish .stop))))))

def column := prepare.append draw

/-- The matrix loses exactly one row and column at a pivot. -/
inductive Elimination : Nat → Type where
  | done : Elimination 0
  | pivot {n} (tail : Elimination n) : Elimination (n+1)

def factor : (m : Nat) → Elimination m
  | 0 => .done
  | n+1 => .pivot (factor n)

def Elimination.steps : {m : Nat} → Elimination m → Nat
  | _,.done => 0
  | _,.pivot rest => rest.steps+1

theorem Elimination.cost {n : Nat} (p : Elimination n) : p.steps = n := by
  induction p with
  | done => rfl
  | pivot _ h => rw [steps,h]

/-- One butterfly level halves the number of leaves per subproblem. -/
inductive Transform : Nat → Type where
  | leaf : Transform 0
  | split {d} (child : Transform d) : Transform (d+1)

def radix : (d : Nat) → Transform d
  | 0 => .leaf
  | d+1 => .split (radix d)

end Micro

end ExpLUTIR

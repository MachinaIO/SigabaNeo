import Std

/-! Typed single-assignment graph for the four ExpLUT protocol stages. The syntax is shared by both Lean toolchains. -/
namespace ExpLUTIR
set_option autoImplicit false

/-- Stages are compile-time scopes. Only KeyGen gets a trapdoor input. -/
inductive Stage where
  | setup | keyGen | enc | dec
  deriving Repr, DecidableEq, Inhabited

inductive Basis where
  | narrow | wide
  deriving Repr, DecidableEq

/-- Symbolic lengths specialize to a profile before evaluation. -/
inductive Dim where
  | one | two | bar | anchor | gadget | row | helpers | inputs | companions | key
  deriving Repr, DecidableEq

inductive Ty where
  | unit | bit | pk | key | ct | attr | predicate | targets | columns | phase
  | poly (q : Basis)
  | vec (q : Basis) (n : Dim)
  | mat (q : Basis) (n m : Dim)
  | publicRows | cipherRow
  | pair (a b : Ty)
  deriving Repr, DecidableEq

infixr:37 " ⊠ₑ " => Ty.pair

namespace Ty
abbrev trap := mat .narrow .bar .gadget
abbrev left := vec .narrow .bar
abbrev master := pk ⊠ₑ trap
abbrev publicFields :=
  mat .wide .two .anchor ⊠ₑ vec .narrow .two ⊠ₑ mat .narrow .two .row ⊠ₑ
  mat .narrow .two .helpers ⊠ₑ vec .narrow .inputs ⊠ₑ mat .wide .two .companions
abbrev errors :=
  vec .wide .anchor ⊠ₑ poly .narrow ⊠ₑ vec .narrow .row ⊠ₑ
  vec .narrow .helpers ⊠ₑ vec .narrow .inputs ⊠ₑ vec .wide .companions
abbrev keyIn := master ⊠ₑ predicate
abbrev encIn := pk ⊠ₑ attr ⊠ₑ bit
abbrev decIn := (pk ⊠ₑ key ⊠ₑ ct) ⊠ₑ predicate
end Ty

def Stage.input : Stage → Ty
  | .setup => .unit
  | .keyGen => .keyIn
  | .enc => .encIn
  | .dec => .decIn

def Stage.output : Stage → Ty
  | .setup => .master
  | .keyGen => .key
  | .enc => .ct
  | .dec => .bit

/-- A finite instruction set. Instructions contain no Lean callbacks,
sampled data, wire numbers, or backend results. -/
inductive Op where
  | trap | left | lift | message | initial | helpers | top | compact | publicKey
  | admission | evalPK | extension | targets | samplePre | cutoff
  | ternary | errA | errMsg | errInit | errH | errTop | errCompact | encrypt | companion
  | evalCT | extendCT | inner | decode
  deriving Repr, DecidableEq

def Op.dom : Op → Ty
  | .trap | .left | .message | .initial | .helpers | .top | .compact | .extension
  | .ternary | .errA | .errMsg | .errInit | .errH | .errTop | .errCompact => .unit
  | .lift => .left ⊠ₑ .trap
  | .publicKey => .publicFields
  | .admission => .trap
  | .evalPK => .pk ⊠ₑ .predicate
  | .targets => .master ⊠ₑ .publicRows ⊠ₑ .key
  | .samplePre => .targets
  | .cutoff => .key ⊠ₑ .columns
  | .encrypt => .encIn ⊠ₑ .poly .wide ⊠ₑ .errors
  | .companion => .pk ⊠ₑ .poly .wide ⊠ₑ .ct
  | .evalCT => .pk ⊠ₑ .ct ⊠ₑ .predicate
  | .extendCT => .pk ⊠ₑ .ct ⊠ₑ .publicRows ⊠ₑ .cipherRow
  | .inner => .pk ⊠ₑ .ct ⊠ₑ .key ⊠ₑ .vec .narrow .key
  | .decode => .phase

def Op.cod : Op → Ty
  | .trap => .trap
  | .left => .left
  | .lift => .mat .wide .two .anchor
  | .message => .vec .narrow .two
  | .initial => .mat .narrow .two .row
  | .helpers => .mat .narrow .two .helpers
  | .top | .errTop => .vec .narrow .inputs
  | .compact => .mat .wide .two .companions
  | .publicKey => .pk
  | .admission => .unit
  | .evalPK => .publicRows
  | .extension | .cutoff => .key
  | .targets => .targets
  | .samplePre => .columns
  | .ternary => .poly .wide
  | .errA => .vec .wide .anchor
  | .errMsg => .poly .narrow
  | .errInit => .vec .narrow .row
  | .errH => .vec .narrow .helpers
  | .errCompact => .vec .wide .companions
  | .encrypt | .companion => .ct
  | .evalCT => .cipherRow
  | .extendCT => .vec .narrow .key
  | .inner => .phase
  | .decode => .bit

/-- De Bruijn handles, newest first. A reference can only address an
earlier definition in the current context and carries its original type. -/
inductive Handle : List Ty → Ty → Type where
  | here {Γ t} : Handle (t :: Γ) t
  | prev {Γ t u} : Handle Γ t → Handle (u :: Γ) t

inductive Expr (Γ : List Ty) : Ty → Type where
  | unit : Expr Γ .unit
  | var {t} : Handle Γ t → Expr Γ t
  | pair {t u} : Expr Γ t → Expr Γ u → Expr Γ (t ⊠ₑ u)
  | fst {t u} : Expr Γ (t ⊠ₑ u) → Expr Γ t
  | snd {t u} : Expr Γ (t ⊠ₑ u) → Expr Γ u

/-- A graph is in topological order. Completion of a node publishes a
single immutable result to all of its consumers. -/
inductive Graph : List Ty → Ty → Type where
  | ret {Γ out} : Expr Γ out → Graph Γ out
  | bind {Γ out} (op : Op) (args : Expr Γ op.dom) (body : Graph (op.cod :: Γ) out) : Graph Γ out

abbrev Body (s : Stage) := Graph [s.input] s.output

def Graph.ops {Γ : List Ty} {t : Ty} : Graph Γ t → List Op
  | .ret _ => []
  | .bind o _ body => o :: body.ops

end ExpLUTIR

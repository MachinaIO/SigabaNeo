import PE.ExpLUT.Practical.IR.Protocol

/-! Untyped graph import and typed round trip. Instructions can be supplied independently of the Lean graph builder. -/
namespace ExpLUTIR
set_option autoImplicit false

/-- An external handle is a distance from the newest published value.
A projection has no storage of its own. -/
inductive Arg where
  | unit
  | read (back : Nat)
  | pair (left right : Arg)
  | fst (source : Arg)
  | snd (source : Arg)
  deriving Repr, DecidableEq

inductive Listing where
  | ret (result : Arg)
  | bind (op : Op) (args : Arg) (body : Listing)
  deriving Repr, DecidableEq

variable {Γ : List Ty} {t : Ty}

def Handle.offset {Γ : List Ty} : Handle Γ t → Nat
  | .here => 0
  | .prev h => h.offset+1

def find : (Γ : List Ty) → Nat → Option ((t : Ty) × Handle Γ t)
  | [], _ => none
  | t :: _, 0 => some ⟨t,.here⟩
  | _ :: Γ, n+1 => do
    let ⟨t,h⟩ ← find Γ n
    return ⟨t,.prev h⟩

theorem Handle.found (x : Handle Γ t) : find Γ x.offset = some ⟨t,x⟩ := by
  induction x with
  | here => rfl
  | prev _ ih => rw [offset,find,ih]; rfl

def Expr.erase {t : Ty} : Expr Γ t → Arg
  | .unit => .unit
  | .var h => .read h.offset
  | .pair a b => .pair a.erase b.erase
  | .fst x => .fst x.erase
  | .snd x => .snd x.erase

def Arg.infer (Γ : List Ty) : Arg → Option ((t : Ty) × Expr Γ t)
  | .unit => some ⟨_,.unit⟩
  | .read n => do
    let ⟨t,h⟩ ← find Γ n
    return ⟨t,.var h⟩
  | .pair a b => do
    let ⟨_,i⟩ ← a.infer Γ
    let ⟨_,j⟩ ← b.infer Γ
    return ⟨_,.pair i j⟩
  | .fst x => do
    let ⟨.pair _ _,e⟩ ← x.infer Γ | none
    return ⟨_,.fst e⟩
  | .snd x => do
    let ⟨.pair _ _,e⟩ ← x.infer Γ | none
    return ⟨_,.snd e⟩

theorem Expr.inferred (x : Expr Γ t) : x.erase.infer Γ = some ⟨t,x⟩ := by
  induction x with
  | unit => rfl
  | var h => rw [erase, Arg.infer, h.found]; rfl
  | pair _ _ ha hb => rw [erase, Arg.infer, ha]; simp only [Option.pure_def,hb]; rfl
  | fst _ h => rw [erase, Arg.infer, h]; rfl
  | snd _ h => rw [erase, Arg.infer, h]; rfl

def Arg.check (Γ : List Ty) (t : Ty) (a : Arg) : Option (Expr Γ t) := do
  let ⟨s,e⟩ ← a.infer Γ
  if h : s = t then some (h ▸ e) else none

theorem Expr.checked (x : Expr Γ t) : x.erase.check Γ t = some x := by
  rw [Arg.check, x.inferred]
  simp

def Graph.erase {Γ : List Ty} : Graph Γ t → Listing
  | .ret e => .ret e.erase
  | .bind o e b => .bind o e.erase b.erase

/-- A wire of the wrong type, nonexistent input, malformed projection or
incorrect result type causes validation to fail before evaluation. -/
def Listing.check (Γ : List Ty) (out : Ty) : Listing → Option (Graph Γ out)
  | .ret a => return .ret (← a.check Γ out)
  | .bind o a b => do
    let arg ← a.check Γ o.dom
    let body ← b.check (o.cod :: Γ) out
    return .bind o arg body

theorem Graph.checked (g : Graph Γ t) : g.erase.check Γ t = some g := by
  induction g with
  | ret e => rw [erase,Listing.check,e.checked]; rfl
  | bind o e b ih => rw [erase,Listing.check,e.checked]; simp [ih]

theorem Graph.inj {a b : Graph Γ t} (eq : a.erase = b.erase) : a = b :=
  Option.some.inj (a.checked.symm.trans ((congrArg (Listing.check Γ t) eq).trans b.checked))

end ExpLUTIR

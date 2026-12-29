import SigabaNeo.Trusted.Primitive
import SigabaNeo.Trusted.Fixed.Machine

/-!
# Interactive circuits

At a public input and reply length, a closed NAND circuit emits either a final word,
a sampling request or an external query. A reply extends the transcript. Requiring
all continuations includes adaptive calls and stateful oracles. There is no oracle
evaluation or simulation of a random sample inside a Boolean gate.
-/

namespace SigabaNeo
open Cslib
namespace Fixed

/-- One padding wire lets an empty string have a valid physical port. -/
def padded (n : Nat) : Ty := .bits ⟨n+1, Nat.succ_pos _⟩
def framed {n : Nat} (x : BitVec n) : Env [padded n] := .cons ⟨x.setWidth (n+1)⟩ .nil

end Fixed

namespace Circuit
set_option autoImplicit false
variable {ops : Nat}

abbrev Query (ops : Nat) := Nat ⊕ Fin ops × List Bool
abbrev Answer (ops : Nat) := probOracleSpec (Program.Spec ops)
abbrev Event (ops : Nat) := List Bool ⊕ Query ops
abbrev Process (ops : Nat) := ProbOracleComp (Program.Spec ops) (List Bool)

def reply : (q : Query ops) → Answer ops q → List Bool
  | .inl n, i => Fixed.word (BitVec.ofNat (n.log2 + 1) i.val)
  | .inr _, bs => bs

/-- An interface for a controller, with a deterministic physical circuit for each
framed input length. The output is the natural-number code of an event. -/
structure Controller (ops : Nat) where
  width : Nat → Nat
  logic : (n : Nat) → Fixed.Circuit [Fixed.padded n] [Fixed.padded (width n)]
  deterministic : ∀ n, (logic n).coins = 0

namespace Controller

def read (c : Controller ops) (history : List (List Bool)) : Nat :=
  let bs := encodeTuple history
  let out := (c.logic bs.length).run (Fixed.framed (BitVec.ofBoolListLE bs)) 0
  (out.get .here).data.toNat

def gates (c : Controller ops) (n : Nat) : Nat := (c.logic n).work

theorem gates_exact (c : Controller ops) (n : Nat) :
    c.gates n = (c.logic n).schedule.expand.length := (c.logic n).work_exact

/-- A complete interaction certificate, including the kind and contents of each
request, the terminal output, and the continuation for every possible reply. -/
inductive Executes (c : Controller ops) : List (List Bool) → Process ops → Prop
  | done {h : List (List Bool)} {x : List Bool}
      (out : c.read h = Encodable.encode (Sum.inl x : Event ops)) :
      Executes c h (.pure x)
  | ask {h : List (List Bool)} {q : Query ops} {k : Answer ops q → Process ops}
      (out : c.read h = Encodable.encode (Sum.inr q : Event ops))
      (rest : ∀ r, Executes c (h ++ [reply q r]) (k r)) :
      Executes c h (.liftBind q k)

theorem Executes.unique {c : Controller ops} {h : List (List Bool)} {a b : Process ops}
    (ha : c.Executes h a) (hb : c.Executes h b) : a = b := by
  induction ha generalizing b with
  | done e =>
    cases hb with
    | done f => cases Encodable.encode_injective (e.symm.trans f); rfl
    | ask f _ => cases Encodable.encode_injective (e.symm.trans f)
  | ask e _ ih =>
    cases hb with
    | done f => cases Encodable.encode_injective (e.symm.trans f)
    | ask f rest =>
      cases Encodable.encode_injective (e.symm.trans f)
      congr 1
      exact funext fun r => ih r (rest r)

def Implements (c : Controller ops) (p : Program ops) : Prop :=
  ∀ x, c.Executes [x] (p.runOracle x)

/-- The certificate fixes the joint law including the final state, for any handler. -/
theorem joint {c : Controller ops} {p : Program ops} (cert : c.Implements p)
    {σ : Type} (o : Fin ops × List Bool → StateT σ PMF (List Bool))
    (x : List Bool) (s : σ) (a : Process ops) (ha : c.Executes [x] a) :
    ProbOracleComp.runWith o a s = p.runWith o x s := by
  rw [ha.unique (cert x)]
  rfl

end Controller
end Circuit
end SigabaNeo

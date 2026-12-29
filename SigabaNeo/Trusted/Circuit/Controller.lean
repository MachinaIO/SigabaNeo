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

/-- A high delimiter preserves leading zeros. Bit i is the i-th list element. -/
def wordCode : List Bool → Nat
  | [] => 1
  | b :: bs => b.toNat + 2 * wordCode bs

theorem wordCode_bounds (bs : List Bool) :
    2^bs.length ≤ wordCode bs ∧ wordCode bs < 2^(bs.length+1) := by
  induction bs with
  | nil => decide
  | cons b bs ih =>
    simp only [List.length_cons, wordCode, Nat.pow_succ] at *
    cases b <;> simp <;> omega

theorem wordCode_injective : Function.Injective wordCode := by
  intro a b
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact fun _ => rfl
    | cons y ys =>
      have h : 0 < wordCode ys := Nat.lt_of_lt_of_le (by positivity) (wordCode_bounds ys).1
      simp only [wordCode]
      omega
  | cons x xs ih =>
    cases b with
    | nil =>
      have h : 0 < wordCode xs := Nat.lt_of_lt_of_le (by positivity) (wordCode_bounds xs).1
      simp only [wordCode]
      omega
    | cons y ys =>
      simp only [wordCode]
      cases x <;> cases y <;> simp <;>
        intro h <;> first | omega | exact ih (by omega)

/-- The two low bits distinguish the three events. A query carries a
fixed-width channel number, followed by the delimited payload. -/
def eventCode : Event ops → Nat
  | .inl x => 4 * wordCode x
  | .inr (.inl n) => 4 * n + 1
  | .inr (.inr (i,x)) => 4 * (i.val + 2^(ops.log2+1) * wordCode x) + 2

theorem eventCode_injective : Function.Injective (eventCode (ops := ops)) := by
  rintro (x|n|⟨i,x⟩) (y|m|⟨j,y⟩) h <;> simp only [eventCode] at h
  · exact congrArg Sum.inl (wordCode_injective (by omega))
  all_goals try omega
  · cases (show n = m by omega)
    rfl
  · let w := 2^(ops.log2+1)
    have hi : i.val < w := Nat.lt_trans i.isLt Nat.lt_log2_self
    have hj : j.val < w := Nat.lt_trans j.isLt Nat.lt_log2_self
    have e : i.val + w * wordCode x = j.val + w * wordCode y := by unfold w; omega
    have ij := congrArg (· % w) e
    simp only [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hi, Nat.mod_eq_of_lt hj] at ij
    cases Fin.ext ij
    have eq := wordCode_injective (Nat.eq_of_mul_eq_mul_left (by omega : 0 < w)
      (Nat.add_left_cancel e))
    cases eq
    rfl

theorem output_width (bs : List Bool) :
    2^(bs.length+2) ≤ eventCode (.inl bs : Event ops) ∧
      eventCode (.inl bs : Event ops) < 2^(bs.length+3) := by
  have h := wordCode_bounds bs
  simp only [eventCode, Nat.pow_succ] at *
  omega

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
      (out : c.read h = eventCode (Sum.inl x : Event ops)) :
      Executes c h (.pure x)
  | ask {h : List (List Bool)} {q : Query ops} {k : Answer ops q → Process ops}
      (out : c.read h = eventCode (Sum.inr q : Event ops))
      (rest : ∀ r, Executes c (h ++ [reply q r]) (k r)) :
      Executes c h (.liftBind q k)

theorem Executes.unique {c : Controller ops} {h : List (List Bool)} {a b : Process ops}
    (ha : c.Executes h a) (hb : c.Executes h b) : a = b := by
  induction ha generalizing b with
  | done e =>
    cases hb with
    | done f => cases eventCode_injective (e.symm.trans f); rfl
    | ask f _ => cases eventCode_injective (e.symm.trans f)
  | ask e _ ih =>
    cases hb with
    | done f => cases eventCode_injective (e.symm.trans f)
    | ask f rest =>
      cases eventCode_injective (e.symm.trans f)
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

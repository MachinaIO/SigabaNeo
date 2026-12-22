import PE.ExpLUT.Practical.IR.Pipeline

/-! Typed branch handles and the dual-row evaluation pipeline for two radix positions. -/
namespace ExpLUTIR
set_option autoImplicit false


namespace Micro

/-- A prefix of the branch table. Parents are always strictly earlier
handles, including when the same handle feeds many consumers. -/
inductive Edge (e : Nat) where
  | read (item : Nat)
  | child (parent : Fin e) (shift item : Nat)
  deriving Repr, DecidableEq

def node (b fields field : Nat) (hb : 0 < b) : (e : Nat) → Edge e
  | 0 => .read field
  | e+1 =>
    if h : e+1 < b then .child ⟨0,Nat.zero_lt_succ _⟩ (e+1) (fields+e)
    else
      let lo := (e+1)%b
      let hi := (e+1)/b
      .child ⟨lo,Nat.lt_of_lt_of_le (Nat.mod_lt _ hb) (Nat.le_of_not_lt h)⟩
        (hi*b) (fields+(b-1)+(hi-1))

variable {V : Type}

structure Branches (V : Type) where
  first : Nat → V
  next : V → Nat → Nat → V

def Edge.eval {e : Nat} (ops : Branches V) (m : Fin e → V) : Edge e → V
  | .read a => ops.first a
  | .child p d a => ops.next (m p) d a

/-- The source program consists of one write at each index.
No backpatching or out-of-range sentinel is allowed. -/
def fill (ops : Branches V) (spec : (e : Nat) → Edge e) : (n : Nat) → Fin n → V
  | 0 => Fin.elim0
  | n+1 =>
    let m := fill ops spec n
    let v := (spec n).eval ops m
    fun j => if h : j.val < n then m ⟨j.val,h⟩ else v

theorem filled (ops : Branches V) (spec : (e : Nat) → Edge e) (n : Nat)
    (value : Nat → V)
    (h : ∀ e < n, (spec e).eval ops (fun i => value i.val) = value e)
    (i : Fin n) : fill ops spec n i = value i.val := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    have hm : fill ops spec n = fun j => value j.val :=
      funext (ih fun e he => h e (Nat.lt_succ_of_lt he))
    rw [fill,hm]
    dsimp only
    split
    · rfl
    · have e : i.val = n := by omega
      rw [e,h n (Nat.lt_succ_self _)]

def lowRow (ops : Branches V) (fields field lo : Nat) : V :=
  if lo = 0 then ops.first field else ops.next (ops.first field) lo (fields+(lo-1))

def twoRows (ops : Branches V) (b fields field e : Nat) : V :=
  let u := lowRow ops fields field (e%b)
  let hi := e/b
  if hi = 0 then u else ops.next u (hi*b) (fields+(b-1)+(hi-1))

theorem table (ops : Branches V) (b fields field n : Nat) (hb : 0 < b)
    (i : Fin n) : fill ops (node b fields field hb) n i = twoRows ops b fields field i.val := by
  refine filled ops _ _ (twoRows ops b fields field) ?_ i
  rintro (_|e) _
  · simp [node,Edge.eval,twoRows,lowRow]
  · by_cases h : e+1 < b
    · simp [node,h,Edge.eval,twoRows,lowRow,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h]
    · have hh : (e+1)/b ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_not_lt h) hb)
      have hl := Nat.mod_lt (e+1) hb
      simp only [node,dite_eq_right h,Edge.eval,twoRows,Nat.div_eq_of_lt hl,Nat.mod_eq_of_lt hl,
        ite_eq_right hh,ite_true]

/-- Internal layout of one edge. The middle two instructions use the
same digit bank in the public and ciphertext interpretations. -/
inductive State where
  | input | routed | digits | partials | product | output
  deriving Repr, DecidableEq

inductive Work : State → State → Type where
  | permute (shift : Nat) : Work .input .routed
  | decompose : Work .routed .digits
  | project (item : Nat) : Work .digits .partials
  | accumulate (item : Nat) : Work .partials .product
  | save : Work .product .output
  | helper (shift : Nat) : Work .product .output

def Edge.code {e : Nat} : Edge e → Chain Work .input .output
  | .read a => .step (.permute 0) (.step .decompose
      (.step (.project a) (.step (.accumulate a) (.step .save .stop))))
  | .child _ d a => .step (.permute d) (.step .decompose
      (.step (.project a) (.step (.accumulate a) (.step (.helper d) .stop))))

theorem Edge.visits {e : Nat} (x : Edge e) :
    (x.code.list (L:=Work) (fun _ => ())).length = 5 := by cases x <;> rfl

end Micro

end ExpLUTIR

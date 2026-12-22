import ExpLUT.InitRingGraph

/-! Diagram equality is syntax equality, including all constants and input
offsets. Sharing accelerates comparison but is definitionally the identity. -/

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def T.fastEq : (x y : T) → Decidable (x = y)
  | .app a xs,.app b ys => withPtrEqDecEq _ _ fun _ =>
    letI := T.fastEq xs ys
    decidable_of_iff (a = b ∧ xs = ys) (by simp)
  | .cons a xs,.cons b ys => withPtrEqDecEq _ _ fun _ =>
    letI := T.fastEq a b
    letI := T.fastEq xs ys
    decidable_of_iff (a = b ∧ xs = ys) (by simp)
  | x,y => withPtrEqDecEq x y fun _ => inferInstance

def T.same (x y : T) := @decide (x=y) (T.fastEq x y)

theorem T.same_iff {x y : T} : T.same x y ↔ x = y := @decide_eq_true_iff _ (T.fastEq x y)

def analyze (c : Context) (cs : Verify.Body) : Nat → State → Graph → Graph
  | 0,_,s => s
  | n+1,q,s =>
    match cs[q.pc]? with
    | some (none,.exit) => s
    | some line =>
      match decodeStep c cs q line with
      | some z => analyze c cs n z.next (s.exec z.act)
      | none => s
    | _ => s

theorem analyze_ok (c : Context) (cs : Verify.Body) (n : Nat) (q : State)
    {e : Env} {s : Graph} {x : Data} (h : Models e s x) :
    Models e (analyze c cs n q s) (circuit c cs e.p n q x) := by
  induction n generalizing q s x with
  | zero => exact h
  | succ n ih =>
    rw [analyze,circuit]
    split
    · grind only
    · split
      next z _ => have hz := ih z.next (h.exec z.act); grind only
      · grind only
    · grind only

def graph (c : Context) (cs : Verify.Body) := analyze c cs (ceiling c.a) (start c) {}

theorem graph_ok (c : Context) (cs : Verify.Body) (p : Args) (w : Words) (h : ∀ b k, w b k < B) :
    Models ⟨p,seed c.a p c.i w⟩ (graph c cs) (compute c cs p w (ceiling c.a)) :=
  analyze_ok _ _ _ _ (Models.begin_run h)

def compare (x y : List T) :=
  let t := ShareCommon.shareCommon' (x,y)
  t.1.isEqv t.2 T.same

theorem compare_ok {x y : List T} (h : compare x y) : x = y := by
  change x.isEqv y T.same = true at h
  induction x generalizing y with
  | nil => cases y <;> simp_all
  | cons a l ih =>
    cases y with
    | nil => simp at h
    | cons b r =>
      simp only [List.isEqv_cons_cons,Bool.and_eq_true,T.same_iff] at h
      rw [h.1,ih h.2]

end ExpLUT.InitPTX.Ring

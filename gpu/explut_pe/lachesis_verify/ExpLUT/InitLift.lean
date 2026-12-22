import ExpLUT.InitArithmetic

/-! Arithmetic lifting. Recognition and the complete unrolled program
depend only on static code and the public lane variant. The proof uses
exact operand and scratch names, including scratch values still live
after the last instruction in a group. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Verify

def candidate : List Act → Option Arithmetic
  | .alu (.add 64) d [.reg y,.reg x] :: .alu (.setp .lt 64 false) _ [_,.reg q] :: _ =>
    some (.sum d x y q)
  | .alu (.add 64) d [.reg x,.reg q] :: .alu (.sub 64) _ [_,.reg y] :: _ =>
    some (.diff d x y q)
  | .alu (.mulHi 64 false) d [.reg x,.reg t] :: .alu (.mulLo 64) _ [_,.reg w] ::
    .alu (.mulLo 64) _ [_,.reg q] :: _ =>
    some (.shoup d x w t q)
  | .alu (.mulHi 64 false) d [.reg x,.reg v] :: .alu (.mulLo 64) _ [_,.reg w] ::
    .alu (.add 64) _ _ :: .alu (.mulLo 64) _ [_,.reg q] :: _ =>
    some (.recip d x w v q)
  | _ => none

inductive Group where
  | simple (a : Act)
  | arith (g : Arithmetic)

def Group.eval (p : Args) (z : Data) : Group → Data
  | .simple a => z.exec p a
  | .arith g => g.eval p z

def Group.actions : Group → List Act
  | .simple a => [a]
  | .arith g => g.expand

def peel (a : Act) (l : List Act) : Group × List Act :=
  match candidate (a::l) with
  | none => (.simple a,l)
  | some g =>
    let k := g.expand.length-1
    if g.safe ∧ g.expand = a::l.take k then (.arith g,l.drop k) else (.simple a,l)

theorem peel_ok (a : Act) (l : List Act) (p : Args) (z : Data) :
    let t := peel a l
    t.2.length ≤ l.length ∧
      t.2.foldl (fun u b => u.exec p b) (Group.eval p z t.1) =
        (a::l).foldl (fun u b => u.exec p b) z := by
  simp only [peel]
  split
  · exact ⟨Nat.le_refl _,rfl⟩
  next g _ =>
    split
    next ok =>
      refine ⟨by simp,?_⟩
      simp only [Group.eval,Arithmetic.eval_ok ok.1]
      generalize g.expand.length - 1 = n at *
      rw [← List.foldl_append,ok.2,
        List.cons_append,List.take_append_drop]
    exact ⟨Nat.le_refl _,rfl⟩

def compress : Nat → List Act → List Group → List Group
  | 0,_,acc => acc.reverse
  | _+1,[],acc => acc.reverse
  | n+1,a::l,acc =>
    let t := peel a l
    compress n t.2 (t.1::acc)

theorem compress_ok {n : Nat} {l : List Act} (hl : l.length ≤ n)
    (p : Args) (z : Data) (acc : List Group) :
    (compress n l acc).foldl (Group.eval p) z =
      l.foldl (fun u a => u.exec p a) (acc.reverse.foldl (Group.eval p) z) := by
  induction n generalizing l acc with
  | zero => cases l <;> simp_all [compress]
  | succ n ih =>
    cases l with
    | nil => simp [compress]
    | cons a l =>
      obtain ⟨ht,eq⟩ := peel_ok a l p (acc.reverse.foldl (Group.eval p) z)
      rw [compress,ih (ht.trans (by simpa using hl))]
      simpa [List.foldl_append] using eq

def generate (c : Context) (cs : Body) : Nat → State → List Act → List Act
  | 0,_,acc => acc.reverse
  | n+1,s,acc =>
    match cs[s.pc]? with
    | some (none,.exit) => acc.reverse
    | some line =>
      match decodeStep c cs s line with
      | some z => generate c cs n z.next (z.act::acc)
      | none => acc.reverse
    | _ => acc.reverse

theorem generate_ok (c : Context) (cs : Body) (n : Nat) (s : State)
    (p : Args) (x : Data) (acc : List Act) :
    (generate c cs n s acc).foldl (fun u a => u.exec p a) x =
      circuit c cs p n s (acc.reverse.foldl (fun u a => u.exec p a) x) := by
  induction n generalizing s acc with
  | zero => rfl
  | succ n ih =>
    rw [generate,circuit]
    have step (z : Step) :
        (generate c cs n z.next (z.act::acc)).foldl (fun u a => u.exec p a) x =
          circuit c cs p n z.next ((acc.reverse.foldl (fun u a => u.exec p a) x).exec p z.act) := by
      rw [ih]; simp [List.foldl_append]
    split
    · grind only
    · split
      next z _ => have hz := step z; grind only
      · grind only
    · grind only

def operations (c : Context) (cs : Body) :=
  let l := generate c cs (ceiling c.a) (start c) []
  compress l.length l []

def Launch.numeric (g : Launch) (i : Nat) :=
  (operations (g.cfg i) g.body.toArray).foldl (Group.eval g.args)
    (seed g.a g.args i g.input)

theorem Launch.numeric_eq (g : Launch) (i : Nat) : g.numeric i = g.output i := by
  simp only [numeric,operations,compress_ok (Nat.le_refl _),generate_ok]
  rfl

end Verify
end ExpLUT.InitPTX

import ExpLUT.InitSafe
import Std.Data.HashMap.Lemmas
import Init.ShareCommon

/-! First-order terms for exact arithmetic on the word circuit. Address and
entry-register variables are allowed in the symbolic execution, but absent
from the independent Setup specification. -/

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

inductive T where
  | lit (n : Nat)
  | reg (i : Nat)
  | temp (k : Nat)
  | cell (b : Bank) (u : Nat)
  | base (b : Bank)
  | app (a : AluOp) (xs : T)
  | cons (x xs : T)
  | clip (x : T)
  | combine (x y : T)
  | low (x : T)
  | high (x : T)
  deriving DecidableEq

structure Env where
  p : Args
  z : Data

namespace T

def run (e : Env) : T → Nat × List Nat
  | .lit n => (n,[])
  | .reg i => (e.z.reg i,[])
  | .temp k => (e.z.temp k,[])
  | .cell b u => (e.z.words b u % B,[])
  | .base b => (b.base e.p,[])
  | .app a xs => (a.apply (run e xs).2,[])
  | .cons x xs => (0,(run e x).1 :: (run e xs).2)
  | .clip x => ((run e x).1 % B,[])
  | .combine x y => (pack32 (run e x).1 (run e y).1,[])
  | .low x => ((run e x).1 % 2^32,[])
  | .high x => ((run e x).1 / 2^32,[])

def val (e : Env) (x : T) := (run e x).1
def args (xs : List T) := xs.foldr T.cons (.lit 0)
def op (a : AluOp) (xs : List T) : T := .app a (args xs)
theorem args_run (e : Env) (xs : List T) : (run e (args xs)).2 = xs.map (val e) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change val e x :: (run e (args xs)).2 = _
    rw [ih];rfl
theorem val_op (e : Env) (a : AluOp) (xs : List T) :
    val e (.op a xs) = a.apply (xs.map (val e)) := by
  change a.apply (run e (args xs)).2 = _
  rw [args_run]

def bounded : T → Bool
  | .lit n => decide (n < B)
  | .cell .. | .clip .. | .app (.sub 64) (.cons _ (.cons _ (.lit 0))) => true
  | _ => false

theorem bounded_ok {x : T} (h : x.bounded) (e : Env) : val e x < B := by
  unfold bounded at h
  split at h
  · exact of_decide_eq_true h
  · exact Nat.mod_lt _ (by decide : 0 < B)
  · exact Nat.mod_lt _ (by decide : 0 < B)
  · rename_i x y
    change sub (val e x) (val e y) < B
    rw [minus]
    exact Nat.mod_lt _ (by decide : 0 < B)
  contradiction

def cut (x : T) : T :=
  if x.bounded then x else
  match x with
  | .app .selp (.cons a (.cons b (.cons c (.lit 0)))) =>
    if a.bounded && b.bounded then .op .selp [a,b,c] else .clip x
  | _ => .clip x

theorem cut_ok (e : Env) (x : T) : val e x.cut = val e x % B := by
  unfold cut
  split
  next h => exact (Nat.mod_eq_of_lt (bounded_ok h e)).symm
  split
  next a b c =>
    split
    next hb =>
      obtain ⟨h,k⟩ := Bool.and_eq_true_iff.mp hb
      simp only [val,op,args,List.foldr_cons,List.foldr_nil,run,AluOp.apply]
      split
      · exact (Nat.mod_eq_of_lt (bounded_ok k e)).symm
      · exact (Nat.mod_eq_of_lt (bounded_ok h e)).symm
    rfl
  rfl

def pair (x y : T) : T := match x,y with
  | .lit a,.lit b => .lit (pack32 a b)
  | _,_ => .combine x y

theorem pair_ok (e : Env) (x y : T) :
    val e (pair x y) = pack32 (val e x) (val e y) := by unfold pair; split <;> rfl

def make (a : AluOp) (xs : List T) : T :=
  match a,xs with
  | .mov,[x] => x
  | _,_ => .op a xs

theorem make_ok (e : Env) (a : AluOp) (xs : List T) :
    val e (make a xs) = a.apply (xs.map (val e)) := by
  unfold make; split
  · rfl
  exact val_op _ _ _

end T

end ExpLUT.InitPTX.Ring

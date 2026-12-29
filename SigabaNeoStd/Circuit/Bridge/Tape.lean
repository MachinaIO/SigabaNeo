import SigabaNeoStd.Circuit.Bridge.Control
import SigabaNeoStd.Circuit.Direct.Routing

/-! Read the encoded input once and move the work head back to the first cell.
Visiting an address includes all single-cell moves in both directions. -/
namespace SigabaNeo.Fixed.Compilation
open SigabaNeo.Circuit.Direct
set_option autoImplicit false
set_option maxHeartbeats 600000

open Turing

variable {bs : List Bool}

theorem right (c : Cpu bs) (n : Nat) :
    eval c (List.replicate n .right) = {c with head := c.head + n} := by
  induction n with
  | zero => simp [eval]
  | succ n ih =>
    rw [List.replicate_succ',eval_append,ih]
    simp [eval,tick,effect,add_assoc]

theorem left (c : Cpu bs) (n : Nat) :
    eval c (List.replicate n .left) = {c with head := c.head - n} := by
  induction n with
  | zero => simp [eval]
  | succ n ih =>
    rw [List.replicate_succ',eval_append,ih]
    simp [eval,tick,effect,sub_eq_add_neg,add_assoc,add_comm]

def memory (c : Cpu bs) : Bus := fun i => (c.mem (i : ℤ)).getD false

theorem copied (bs : List Bool) (n : Nat) (hn : n ≤ bs.length) :
    let c := eval (bs:=bs) {} (List.replicate n .pull)
    c.pos.val = n+1 ∧ c.head = n ∧ c.out = [] ∧
      ∀ i : Nat, c.mem i = if i<n then bs[i]? else none := by
  induction n with
  | zero =>
    simp [eval]
  | succ n ih =>
    rw [List.replicate_succ',eval_append]
    let c := eval (bs:=bs) {} (List.replicate n .pull)
    obtain ⟨hp,hh,ho,hm⟩ := ih (by omega)
    have hpos : c.pos.val ≠ bs.length+1 := by change c.pos.val = _ at hp;omega
    change (tick c .pull).pos.val = _ ∧ (tick c .pull).head = _ ∧
      (tick c .pull).out = _ ∧ ∀ i : Nat, (tick c .pull).mem i = _
    change c.pos.val = _ at hp
    change c.head = _ at hh
    change c.out = _ at ho
    have step : (moveInputPos c.pos 1).val = c.pos.val + 1 :=
      congrArg Fin.val (moveInputPos_pos_of_ne_right c.pos hpos)
    change ∀ i : Nat, c.mem i = _ at hm
    simp only [tick,effect,step,hp,hh,ho,
      Nat.cast_add,Nat.cast_one,List.append_nil,Option.toList_none,true_and]
    refine ⟨rfl,?_⟩
    intro i
    by_cases hi : i=n
    · subst i
      simp [inputAt]
    · rw [Function.update_of_ne (by exact_mod_cast hi : (i : ℤ) ≠ n),hm]
      grind

def fetch (n : Nat) : Script := List.replicate n .pull ++ List.replicate n .left

theorem fetch_correct (bs : List Bool) :
    let c := eval (bs:=bs) {} (fetch bs.length)
    c.head = 0 ∧ c.out = [] ∧ memory c = stream bs := by
  rw [fetch,eval_append,left]
  obtain ⟨_,hh,ho,hm⟩ := copied bs bs.length le_rfl
  refine ⟨sub_eq_zero.mpr hh,ho,?_⟩
  funext i
  simp only [memory,stream,List.getD,hm]
  split
  · rfl
  · rename_i hi
    rw [List.getElem?_eq_none (by omega)]

def visit (i : Nat) (a : Instr) : Script := List.replicate i .right ++ [a] ++ List.replicate i .left

theorem visit_load (c : Cpu bs) (h : c.head=0) (i : Nat) :
    eval c (visit i .load) = {c with latch := (c.latch.2,memory c i)} := by
  rw [visit,eval_append,eval_append,right,left]
  simp [eval,tick,effect,memory,h]

theorem visit_nand (c : Cpu bs) (h : c.head=0) (i : Nat) :
    eval c (visit i .nand) =
      {c with mem := Function.update c.mem i (some (!(c.latch.1 && c.latch.2)))} := by
  rw [visit,eval_append,eval_append,right,left]
  simp [eval,tick,effect,h]

end SigabaNeo.Fixed.Compilation

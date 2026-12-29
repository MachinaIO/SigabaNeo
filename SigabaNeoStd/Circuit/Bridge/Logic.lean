import SigabaNeoStd.Circuit.Direct.Facts
import SigabaNeoStd.Circuit.Direct.Lower
import SigabaNeo.Trusted.Fixed.Machine

/-! Wire banks and Boolean reductions used to unroll a bounded computation.
The list indexes public control signals and locations, never input values. -/
namespace SigabaNeo.Fixed.Simulation
open SigabaNeo.Circuit.Direct Block
set_option autoImplicit false
set_option maxHeartbeats 600000


variable {α : Type} {f : α → Block} {x : Bus} {keys : List α}

def bank (keys : List α) (f : α → Block) (tail : Block) : Block :=
  keys.foldr (fun a r => pair 1 (f a) r) tail

theorem bank_at [BEq α] [LawfulBEq α] (keys : List α) (f : α → Block) (tail : Block) (x : Bus)
    (a : α) (h : a ∈ keys) :
    (bank keys f tail).run x (keys.idxOf a) = (f a).run x 0 := by
  induction keys with
  | nil => simp at h
  | cons b ks ih =>
    rw [bank,List.foldr_cons,pair_run]
    by_cases he : a=b
    · subst b
      rw [List.idxOf_cons_self,append_left (by decide : 0<1)]
    · rw [List.idxOf_cons_ne ks (Ne.symm he),Nat.succ_eq_add_one,Nat.add_comm,append_right]
      exact ih (List.mem_of_ne_of_mem he h)

theorem bank_tail (keys : List α) (f : α → Block) (tail : Block) (x : Bus) (i : Nat) :
    (bank keys f tail).run x (keys.length+i) = tail.run x i := by
  induction keys with
  | nil => simp [bank]
  | cons b ks ih =>
    rw [bank,List.foldr_cons,pair_run,List.length_cons,show ks.length+1+i=1+(ks.length+i) by omega,
      append_right]
    exact ih

def lit (b : Bool) := wires (fun _ => .lit b)

@[simp] theorem lit_bit (b : Bool) (x : Bus) : (lit b).run x 0 = b := rfl

def someOf (keys : List α) (f : α → Block) :=
  keys.foldr (fun a r => bor (f a) r) (lit false)

def each (keys : List α) (f : α → Block) :=
  keys.foldr (fun a r => band (f a) r) (lit true)

theorem someOf_iff (keys : List α) (f : α → Block) (x : Bus) :
    (someOf keys f).run x 0 ↔ ∃ a ∈ keys, (f a).run x 0 := by
  induction keys with
  | nil => simp [someOf]
  | cons a ks ih =>
    simp only [someOf,List.foldr_cons,bor_bit,Bool.or_eq_true,List.mem_cons] at ih ⊢
    rw [ih]
    simp [or_and_right,exists_or]

theorem each_iff (keys : List α) (f : α → Block) (x : Bus) :
    (each keys f).run x 0 ↔ ∀ a ∈ keys, (f a).run x 0 := by
  induction keys with
  | nil => simp [each]
  | cons a ks ih =>
    simp only [each,List.foldr_cons,band_bit,Bool.and_eq_true,List.forall_mem_cons] at ih ⊢
    rw [ih]

def polarity (b : Bool) (a : Block) := if b then a else inv a

theorem polarity_iff (b : Bool) (a : Block) (x : Bus) :
    (polarity b a).run x 0 ↔ (a.run x 0 ↔ b) := by
  cases b <;> simp [polarity,inv_bit]

end SigabaNeo.Fixed.Simulation

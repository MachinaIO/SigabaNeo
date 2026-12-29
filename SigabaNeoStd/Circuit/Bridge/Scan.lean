import SigabaNeoStd.Circuit.Bridge.Plan

/-! Scan a word once. Each stage reads the previous carry and writes its own result. -/
namespace SigabaNeo.Fixed.Compilation
open SigabaNeo.Circuit.Direct
set_option autoImplicit false
set_option maxHeartbeats 600000


variable {s k t l w : Nat} {x : Bus} {α β : Type}
variable {P : α → Nat → Bus → Prop} {Q : β → Nat → Bus → Prop}

def finish (p : Build α) (f : α → β) : Build β := fun s => ((p s).1,f (p s).2)

theorem Produces.finish {p : Build α} {f : α → β} (hp : Produces p s x k P)
    (h : ∀ u t y, Extends s x t y → P u t y → Q (f u) t y) :
    Produces (Compilation.finish p f) s x k Q :=
  hp.weaken (Q:=fun a t y => Q (f a) t y) h

def high (r : Route) (w : Nat) (p : Pin) : Route := fun i => if i=w then p else r i

theorem high_word {r : Route} {v : BitVec w} {p : Pin} {b : Bool}
    (hr : Word s x r v) (hp : Bit s x p b) : Word s x (high r w p) (BitVec.cons b v) := by
  intro i hi
  rw [high,BitVec.getLsbD_cons]
  split
  · exact hp
  · exact hr i (by omega)

abbrev Cell := Pin × Pin × Pin → Build (Pin × Pin)
abbrev CellFn := Bool × Bool × Bool → Bool × Bool

def CellCorrect (a : Cell) (f : CellFn) (cost : Nat) :=
  ∀ {s : Nat} {x : Bus} {p q r : Pin} {u v b : Bool},
    Bit s x p u → Bit s x q v → Bit s x r b →
    Produces (a (p,q,r)) s x cost (fun z t y =>
      Bit t y z.1 (f (u,v,b)).1 ∧ Bit t y z.2 (f (u,v,b)).2)

def scan (a b : Cell) (p q : Route) (r : Pin) : Nat → Build (Pin × Route)
  | 0 => give (r,fun _ => .lit false)
  | i+1 => next (scan a b p q r i) fun z =>
    finish ((if i=0 then a else b) (p i,q i,z.1)) fun u => (u.1,high z.2 i u.2)

def iterate (f g : CellFn) (u v : BitVec w) (b : Bool) : (n : Nat) → Bool × BitVec n
  | 0 => (b,BitVec.nil)
  | n+1 =>
    let z := iterate f g u v b n
    let z' := (if n=0 then f else g) (u.getLsbD n,v.getLsbD n,z.1)
    (z'.1, BitVec.cons z'.2 z.2)

theorem iterate_eq (f g : CellFn) (u v : BitVec w) (b : Bool) :
    BitVec.iunfoldr (fun (i : Fin w) c =>
      (if i.val=0 then f else g) (u.getLsbD i,v.getLsbD i,c)) b = iterate f g u v b w := by
  unfold BitVec.iunfoldr
  apply Fin.hIterate_elim (fun i z => z = iterate f g u v b i)
  · rfl
  · intro i z hz
    subst z
    rfl

theorem scan_correct {a b : Cell} {f g : CellFn} {p q : Route} {r : Pin}
    {u v : BitVec w} {c : Bool} (ha : CellCorrect a f k) (hb : CellCorrect b g l)
    (hp : Word s x p u) (hq : Word s x q v) (hr : Bit s x r c) (n : Nat) (hn : n ≤ w) :
    Produces (scan a b p q r n) s x (min 1 n*k + (n-1)*l)
      (fun z t y => Bit t y z.1 (iterate f g u v c n).1 ∧ Word t y z.2 (iterate f g u v c n).2) := by
  induction n with
  | zero =>
    simp only [scan,Nat.min_zero,Nat.zero_mul,Nat.zero_sub,Nat.add_zero]
    apply Produces.give
    exact ⟨hr,by intro i hi;omega⟩
  | succ n ih =>
    have hi : n<w := hn
    have he : min 1 (n+1)*k+(n+1-1)*l =
        min 1 n*k+(n-1)*l+(if n=0 then k else l) := by
      cases n <;> simp [Nat.succ_mul,Nat.add_assoc]
    have hstep : CellCorrect (if n=0 then a else b) (if n=0 then f else g) (if n=0 then k else l) := by
      split <;> assumption
    rw [scan,he]
    apply (ih hi.le).next
    intro z t y e h
    apply (hstep ((hp n hi).later e) ((hq n hi).later e) h.1).finish
    intro out t' y' e' hh
    exact ⟨hh.1,high_word (h.2.later e') hh.2⟩

end SigabaNeo.Fixed.Compilation

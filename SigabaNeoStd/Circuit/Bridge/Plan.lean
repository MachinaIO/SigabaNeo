import SigabaNeoStd.Circuit.Direct.Basic
import SigabaNeo.Trusted.Fixed.Machine

/-! A straight-line NAND program. Cell i is written once, after all of its
sources are available. Fanout reuses a cell without recomputing its gate. -/
namespace SigabaNeo.Fixed.Compilation
open SigabaNeo.Circuit.Direct
set_option autoImplicit false
set_option maxHeartbeats 600000


abbrev Step := Pin × Pin
abbrev Code := List Step
abbrev Build (α : Type) := Nat → Code × α

def value (x : Bus) (g : Step) := !(g.1.read x && g.2.read x)

def execute : Nat → Bus → Code → Bus
  | _,x,[] => x
  | s,x,g::gs => execute (s+1) (Function.update x s (value x g)) gs

variable {s t u i k l : Nat} {x y z : Bus} {p : Pin} {b : Bool}
variable {α β : Type} {f : Build α} {g : α → Build β}
variable {P : α → Nat → Bus → Prop} {Q : β → Nat → Bus → Prop}

structure Extends (s : Nat) (x : Bus) (t : Nat) (y : Bus) : Prop where
  le : s ≤ t
  keep : ∀ i < s, y i = x i

theorem Extends.trans (h : Extends s x t y) (h' : Extends t y u z) : Extends s x u z :=
  ⟨h.le.trans h'.le,fun i hi => (h'.keep i (hi.trans_le h.le)).trans (h.keep i hi)⟩

theorem execute_extends (s : Nat) (x : Bus) (gs : Code) : Extends s x (s+gs.length) (execute s x gs) := by
  induction gs generalizing s x with
  | nil => exact ⟨le_rfl,fun _ _ => rfl⟩
  | cons a as ih =>
    rw [execute,List.length_cons,show s+(as.length+1) = s+1+as.length by omega]
    apply Extends.trans _ (ih _ _)
    exact ⟨Nat.le_succ _,fun i hi => Function.update_of_ne (Nat.ne_of_lt hi) _ _⟩

theorem execute_append (s : Nat) (x : Bus) (a b : Code) :
    execute s x (a++b) = execute (s+a.length) (execute s x a) b := by
  induction a generalizing s x with
  | nil => rfl
  | cons g gs ih =>
    rw [List.cons_append,execute,ih,List.length_cons,execute]
    rw [show s+1+gs.length=s+(gs.length+1) by omega]

def give (a : α) : Build α := fun _ => ([],a)

def next (f : Build α) (g : α → Build β) : Build β := fun s =>
  let p := f s
  let q := g p.2 (s+p.1.length)
  (p.1 ++ q.1,q.2)

def Ready (s : Nat) : Pin → Prop
  | .input i => i < s
  | .lit _ => True

def Ordered : Nat → Code → Prop
  | _,[] => True
  | s,(p,q)::gs => Ready s p ∧ Ready s q ∧ Ordered (s+1) gs

theorem Ordered.append {a b : Code} (h : Ordered s a) (k : Ordered (s+a.length) b) :
    Ordered s (a++b) := by
  induction a generalizing s with
  | nil => exact k
  | cons g gs ih =>
    rcases g with ⟨p,q⟩
    rw [List.length_cons,show s + (gs.length+1) = s+1+gs.length by omega] at k
    exact ⟨h.1,h.2.1,ih h.2.2 k⟩

def Produces (f : Build α) (s : Nat) (x : Bus) (k : Nat) (P : α → Nat → Bus → Prop) :=
  (f s).1.length=k ∧ Ordered s (f s).1 ∧ P (f s).2 (s+k) (execute s x (f s).1)

theorem Produces.give {a : α} (h : P a s x) : Produces (Compilation.give a) s x 0 P :=
  ⟨rfl,trivial,h⟩

theorem Produces.next (hf : Produces f s x k P)
    (hg : ∀ a t y, Extends s x t y → P a t y → Produces (g a) t y l Q) :
    Produces (Compilation.next f g) s x (k+l) Q := by
  obtain ⟨rfl,ho,hp⟩ := hf
  obtain ⟨hlen,hg',he⟩ := hg _ _ _ (execute_extends s x (f s).1) hp
  simp only [Produces,Compilation.next,List.length_append,hlen,execute_append,← Nat.add_assoc]
  exact ⟨trivial,ho.append hg',he⟩

theorem Produces.weaken {Q : α → Nat → Bus → Prop} (hf : Produces f s x k P)
    (h : ∀ a t y, Extends s x t y → P a t y → Q a t y) : Produces f s x k Q := by
  obtain ⟨rfl,ho,hp⟩ := hf
  exact ⟨rfl,ho,h _ _ _ (execute_extends _ _ _) hp⟩

def Bit (s : Nat) (x : Bus) (p : Pin) (b : Bool) :=
  Ready s p ∧ p.read x = b

theorem Bit.lit (s : Nat) (x : Bus) (b : Bool) : Bit s x (.lit b) b := ⟨trivial,rfl⟩

theorem Bit.later (hp : Bit s x p b) (h : Extends s x t y) : Bit t y p b := by
  cases p with
  | input i => exact ⟨Nat.lt_of_lt_of_le hp.1 h.le,(h.keep i hp.1).trans hp.2⟩
  | lit v => exact hp

def gate (p q : Pin) : Build Pin := fun s => ([(p,q)],.input s)

theorem gate_correct {q : Pin} {c : Bool} (hp : Bit s x p b) (hq : Bit s x q c) :
    Produces (gate p q) s x 1 (fun r t y => Bit t y r (!(b && c))) := by
  refine ⟨rfl,⟨hp.1,hq.1,trivial⟩,Nat.lt_succ_self s,?_⟩
  change Function.update x s (value x (p,q)) s = _
  rw [Function.update_self]
  simp [value,hp.2,hq.2]

def Word (s : Nat) (x : Bus) (r : Route) {w : Nat} (v : BitVec w) :=
  ∀ i < w, Bit s x (r i) (v.getLsbD i)

theorem Word.later {r : Route} {w : Nat} {v : BitVec w} (h : Word s x r v) (e : Extends s x t y) :
    Word t y r v := fun i hi => (h i hi).later e

abbrev Layout : WireTy → Type
  | .bit => Pin
  | .vec _ => Route
  | .pair a b => Layout a × Layout b

def Matches (s : Nat) (x : Bus) : {a : WireTy} → Layout a → a.Value → Prop
  | .bit,p,b => Bit s x p b
  | .vec _,p,b => Word s x p b
  | .pair _ _,p,b => Matches s x p.1 b.1 ∧ Matches s x p.2 b.2

theorem Matches.later {a : WireTy} {r : Layout a} {v : a.Value}
    (h : Matches s x r v) (e : Extends s x t y) : Matches t y r v := by
  induction a with
  | bit => exact Bit.later h e
  | vec => exact Word.later h e
  | pair a b ha hb => exact ⟨ha h.1,hb h.2⟩

end SigabaNeo.Fixed.Compilation

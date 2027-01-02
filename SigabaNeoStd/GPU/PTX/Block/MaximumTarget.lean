import SigabaNeoStd.GPU.PTX.Block.Maximum

/-! # Concurrent maxima in one or more disjoint words

A contribution is joined to the value already in memory. For one word
the join is the numerical maximum. On a pair the order is componentwise.
A field identifies the physical word touched by one PTX instruction.
-/

namespace PtxSym.Block.Maximum
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

structure Target (α : Type) where
  owns : Loc → Prop
  Has : Mem → α → Prop
  only : ∀ {m x y}, Has m x → Has m y → x = y
  same : ∀ {m m' x}, Has m x → (∀ l, owns l → m l = m' l) → Has m' x
  bytes : ∀ {m m' x}, Has m x → Has m' x → ∀ l, owns l → m l = m' l

def Word.target (w : Word) : Target ℕ where
  owns := w.owns
  Has := w.Has
  only := Word.Has.only
  same := Word.Has.same
  bytes := by
    intro m m' x h h' l hl
    obtain ⟨i,hi⟩ := List.mem_iff_getElem?.mp hl
    exact (h.2 i _ hi).trans (h'.2 i _ hi).symm

instance : Coe Word (Target ℕ) := ⟨Word.target⟩

structure Field {α : Type} [SemilatticeSup α] (w : Target α) where
  word : Word
  value : ℕ → α
  inside : ∀ l, word.owns l → w.owns l
  read : ∀ {m x}, w.Has m x → ∃ y, word.Has m y
  update : ∀ {m x y z}, w.Has m x → word.Has m y → z < 2^(8*word.n) →
    w.Has (upd m word.locs (max y z)) (x ⊔ value z)

def Word.field (w : Word) : Field w.target where
  word := w
  value := id
  inside _ := id
  read h := ⟨_,h⟩
  update := by
    intro m x y z h g hz
    obtain rfl := g.only h
    exact w.updated _ (max_lt h.1 hz)

def pair (a b : Word) : Target (ℕ × ℕ) where
  owns l := a.owns l ∨ b.owns l
  Has M v := a.Has M v.1 ∧ b.Has M v.2
  only h g := Prod.ext (h.1.only g.1) (h.2.only g.2)
  same h eq := ⟨h.1.same (fun l hl => eq l (.inl hl)),h.2.same (fun l hl => eq l (.inr hl))⟩
  bytes h g l own := own.elim (a.target.bytes h.1 g.1 l) (b.target.bytes h.2 g.2 l)

variable {a b : Word}

def first (sep : ∀ l, a.owns l → ¬b.owns l) : Field (pair a b) where
  word := a
  value x := (x,0)
  inside _ := Or.inl
  read h := ⟨_,h.1⟩
  update := by
    intro m x y z h g hz
    obtain rfl := g.only h.1
    refine ⟨a.updated _ (max_lt h.1.1 hz),?_⟩
    change b.Has _ (max x.2 0)
    rw [Nat.max_zero]
    exact h.2.same fun l hl => by rw [upd,ite_eq_right (show l ∉ a.locs from fun he => sep l he hl)]

def second (sep : ∀ l, a.owns l → ¬b.owns l) : Field (pair a b) where
  word := b
  value x := (0,x)
  inside _ := Or.inr
  read h := ⟨_,h.2⟩
  update := by
    intro m x y z h g hz
    obtain rfl := g.only h.2
    refine ⟨?_,b.updated _ (max_lt h.2.1 hz)⟩
    change a.Has _ (max x.1 0)
    rw [Nat.max_zero]
    exact h.1.same fun l hl => by rw [upd,ite_eq_right (show l ∉ b.locs from sep l hl)]

end PtxSym.Block.Maximum

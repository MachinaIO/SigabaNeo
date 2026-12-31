import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Center
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Fields

/-!
# Binding several registers

Each computed register is evaluated once and then read through
projections. The scope change prevents a later step from embedding a
copy of its predecessor at every use.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)

variable {C : Context} {r : C.Input} {m n p q l : ℕ}

def bind4 (a : Word C m) (b : Word C n) (c : Word C p) (d : Word C q)
    (f : {D : Context} → Word D m → Word D n → Word D p → Word D q → Word D l) : Word C l :=
  (a.cat b).share (c.cat d) fun x y ↦
    f (x.slice n m) (x.slice 0 n) (y.slice q p) (y.slice 0 q)

theorem share_view (a : Word C m) (b : Word C n)
    (f : {D : Context} → Word D m → Word D n → Word D l) (r : C.Input) :
    ∃ (D : Context) (s : D.Input) (x : Word D m) (y : Word D n),
      x.bits s = a.bits r ∧ y.bits s = b.bits r ∧ (a.share b f).bits r = (f x y).bits s :=
  ⟨C.extend m n, ((a.bits r,b.bits r),r), Word.first C m n, Word.second C m n, rfl, rfl, rfl⟩

theorem bind4_view (a : Word C m) (b : Word C n) (c : Word C p) (d : Word C q)
    (f : {D : Context} → Word D m → Word D n → Word D p → Word D q → Word D l) (r : C.Input) :
    ∃ (D : Context) (s : D.Input) (x : Word D m) (y : Word D n) (z : Word D p) (u : Word D q),
      x.bits s = a.bits r ∧ y.bits s = b.bits r ∧ z.bits s = c.bits r ∧ u.bits s = d.bits r ∧
      (bind4 a b c d f).bits r = (f x y z u).bits s := by
  unfold bind4
  obtain ⟨D,s,x,y,hx,hy,hu⟩ := share_view (r := r)
    (a := a.cat b) (b := c.cat d)
    (f := fun x y ↦ f (x.slice n m) (x.slice 0 n) (y.slice q p) (y.slice 0 q))
  refine ⟨D,s,_,_,_,_,?_,?_,?_,?_,hu⟩
  all_goals simp only [Word.bits_slice, hx, hy, Word.bits_cat,
    BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right]


theorem bind4_eq (a : Word C m) (b : Word C n) (c : Word C p) (d : Word C q)
    (f : {D : Context} → Word D m → Word D n → Word D p → Word D q → Word D l)
    (r : C.Input) (v : BitVec l)
    (step : ∀ {D : Context} (s : D.Input) (x : Word D m) (y : Word D n)
      (z : Word D p) (u : Word D q), x.bits s = a.bits r → y.bits s = b.bits r →
        z.bits s = c.bits r → u.bits s = d.bits r → (f x y z u).bits s = v) :
    (bind4 a b c d f).bits r = v := by
  obtain ⟨D,s,x,y,z,u,hx,hy,hz,hu,he⟩ := bind4_view a b c d f r
  exact he.trans (step s x y z u hx hy hz hu)

end SigabaNeo.Lattices.GPU.Trapdoor.Gates

import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Bind

/-!
# Passing the fixed inputs and changing registers to a refinement step

Nested pairs in the net act as projections. Each argument occurs once,
including the accumulated dot product and the new plane vector.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Gates

open SigabaNeo.Fixed.Unsigned (Context Word U64 Flag)

variable {C : Context} {r : C.Input} {m n p q i j k l o : ℕ}

def bind8 (a : Word C m) (b : Word C n) (c : Word C p) (d : Word C q)
    (e : Word C i) (f : Word C j) (g : Word C k) (h : Word C l)
    (body : {D : Context} → Word D m → Word D n → Word D p → Word D q →
      Word D i → Word D j → Word D k → Word D l → Word D o) : Word C o :=
  bind4 (a.cat b) (c.cat d) (e.cat f) (g.cat h) fun x y z w ↦
    body (x.slice n m) (x.slice 0 n) (y.slice q p) (y.slice 0 q)
      (z.slice j i) (z.slice 0 j) (w.slice l k) (w.slice 0 l)

theorem bind8_eq (a : Word C m) (b : Word C n) (c : Word C p) (d : Word C q)
    (e : Word C i) (f : Word C j) (g : Word C k) (h : Word C l)
    (body : {D : Context} → Word D m → Word D n → Word D p → Word D q →
      Word D i → Word D j → Word D k → Word D l → Word D o)
    (r : C.Input) (value : BitVec o)
    (step : ∀ {D : Context} (s : D.Input) (x : Word D m) (y : Word D n)
      (z : Word D p) (u : Word D q) (v : Word D i) (w : Word D j) (t : Word D k) (l' : Word D l),
      x.bits s = a.bits r → y.bits s = b.bits r → z.bits s = c.bits r → u.bits s = d.bits r →
      v.bits s = e.bits r → w.bits s = f.bits r → t.bits s = g.bits r → l'.bits s = h.bits r →
      (body x y z u v w t l').bits s = value) :
    (bind8 a b c d e f g h body).bits r = value := by
  unfold bind8
  apply bind4_eq
  intro D s x y z w hx hy hz hw
  apply step s
  all_goals simp only [Word.bits_slice, hx, hy, hz, hw, Word.bits_cat,
    BitVec.extractLsb'_append_eq_left, BitVec.extractLsb'_append_eq_right]

end SigabaNeo.Lattices.GPU.Trapdoor.Gates

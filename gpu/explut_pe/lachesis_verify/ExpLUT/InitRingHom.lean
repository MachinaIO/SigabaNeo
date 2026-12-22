import ExpLUT.InitRingOps

/-! Pointwise transfer across a change of scalar algebra. All indices
are bounded for a fixed length of sixteen, including the mixed-radix
projection, which proceeds from the highest auxiliary tower downwards. -/

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

def Agree (r : Nat → α → β → Prop) (t : Nat) (x : Vec α) (y : Vec β) :=
  ∀ i < 16, r t (x i) (y i)

def PolyAgree (r : Nat → α → β → Prop) (n : Nat) (x : Poly α) (y : Poly β) :=
  ∀ t < n, Agree r t (x t) (y t)

structure Hom (l : Nat) (a : Ops α) (b : Ops β) (r : Nat → α → β → Prop) : Prop where
  zero : ∀ t < 2*l, r t a.zero b.zero
  plus : ∀ t < 2*l, ∀ {x u y v}, r t x u → r t y v → r t (a.plus t x y) (b.plus t u v)
  minus : ∀ t < 2*l, ∀ {x u y v}, r t x u → r t y v → r t (a.minus t x y) (b.minus t u v)
  point : ∀ t < 2*l, ∀ {x u y v}, r t x u → r t y v → r t (a.point t x y) (b.point t u v)
  twist : ∀ t < 2*l, ∀ i < 32, ∀ {x u}, r t x u → r t (a.twist t i x) (b.twist t i u)
  scale : ∀ t < 2*l, ∀ {x u}, r t x u → r t (a.scale t x) (b.scale t u)
  drop : ∀ d < 2*l, l ≤ d → ∀ t < d, ∀ {x u y v}, r t x u → r d y v →
    r t (a.drop d t x y) (b.drop d t u v)

structure DataMatch (r : Nat → α → β → Prop) (l m : Nat)
    (d : SetupData α) (e : SetupData β) : Prop where
  anchor : ∀ i < m+3*l, PolyAgree r (2*l) (d.anchor i) (e.anchor i)
  left : ∀ i < m, PolyAgree r l (d.left i) (e.left i)
  trap : ∀ i < m, ∀ k < 3*l, PolyAgree r l (d.trap i k) (e.trap i k)
  gadget : ∀ k < 3*l, PolyAgree r l (d.gadget k) (e.gadget k)
  p : PolyAgree r (2*l) d.p e.p

namespace Hom
variable {a : Ops α} {b : Ops β} {l t m : Nat} {r : Nat → α → β → Prop}
  {x u : Vec α} {y v : Vec β} {d : SetupData α} {e : SetupData β}

theorem stage (h : Hom l a b r) (ht : t < 2*l) {k : Nat}
    (hk : k ∈ [1,2,4,8]) (inv : Bool) (rel : Agree r t x y) :
    Agree r t (a.level t inv k x) (b.level t inv k y) := by
  intro i hi
  let j := i/(2*k)*(2*k)+i%k
  have endIx : j+k < 16 ∧ i%k*(16/k) < 32 := by
    simp at hk;unfold j;rcases hk with rfl|rfl|rfl|rfl <;> omega
  have lft := rel j (by omega)
  have rgt := rel _ endIx.1
  simp only [Ops.level,memo_eq]
  cases inv
  · simp only [Bool.false_eq_true,ite_false]
    split
    · exact h.plus _ ht lft rgt
    · exact h.twist _ ht _ endIx.2 (h.minus _ ht lft rgt)
  · simp only [ite_true]
    have w := h.twist t ht ((32-i%k*(16/k))%32) (by omega) rgt
    split
    · exact h.plus _ ht lft w
    · exact h.minus _ ht lft w

theorem forward (h : Hom l a b r) (ht : t < 2*l) (rel : Agree r t x y) :
    Agree r t (a.forward t x) (b.forward t y) := by
  unfold Ops.forward Ops.stages
  simp only [List.foldl_cons,List.foldl_nil]
  iterate 4 (refine h.stage ht ?_ _ ?_; decide)
  intro i hi
  simp only [memo_eq]
  exact h.twist t ht i (by omega) (rel i hi)

theorem inverse (h : Hom l a b r) (ht : t < 2*l) (rel : Agree r t x y) :
    Agree r t (a.inverse t x) (b.inverse t y) := by
  have z : Agree r t (a.stages t true [1,2,4,8] x) (b.stages t true [1,2,4,8] y) := by
    simp only [Ops.stages,List.foldl_cons,List.foldl_nil]
    iterate 4 (refine h.stage ht ?_ _ ?_; decide)
    exact rel
  intro i hi
  simp only [Ops.inverse,memo_eq]
  exact h.twist t ht _ (by omega) (h.scale _ ht (z _ hi))

theorem mul (h : Hom l a b r) (ht : t < 2*l) (h₁ : Agree r t x y) (h₂ : Agree r t u v) :
    Agree r t (a.mul t x u) (b.mul t y v) := by
  apply h.inverse ht
  intro i hi
  simp only [memo_eq]
  exact h.point t ht (h.forward ht h₁ i hi) (h.forward ht h₂ i hi)

theorem mac (h : Hom l a b r) (ht : t < 2*l) {w : Vec α} {z : Vec β}
    (h₀ : Agree r t w z) (h₁ : Agree r t x y) (h₂ : Agree r t u v) :
    Agree r t (a.mac t w x u) (b.mac t z y v) := by
  intro i hi
  simp only [Ops.mac,memo_eq]
  exact h.plus t ht (h.mul ht h₁ h₂ i hi) (h₀ i hi)

theorem fold {A C : Type} {f : A → Nat → A} {g : C → Nat → C} {R : A → C → Prop}
    {z : A} {w : C} {n : Nat} (init : R z w)
    (step : ∀ i < n, ∀ a b, R a b → R (f a i) (g b i)) :
    R ((List.range n).foldl f z) ((List.range n).foldl g w) := by
  induction n with
  | zero => exact init
  | succ n ih =>
    rw [List.range_succ,List.foldl_append,List.foldl_append]
    exact step n (by omega) _ _ (ih fun i hi => step i (by omega))

theorem down (h : Hom l a b r) {p : Poly α} {q : Poly β} (hp : PolyAgree r (2*l) p q) :
    PolyAgree r (2*l) (a.down l p) (b.down l q) := by
  unfold Ops.down
  refine fold hp ?_
  intro i hi u v huv s hs j hj
  simp only [memo_eq]
  split
  · rename_i hst
    exact h.drop _ (by omega) (by omega) s hst (huv s hs j hj) (huv _ (by omega) j hj)
  · exact huv s hs j hj

theorem acc (h : Hom l a b r) (hd : DataMatch r l m d e) {k : Nat} (hk : k < 3*l) (ht : t < l) :
    Agree r t (d.acc a m k t) (e.acc b m k t) := by
  unfold SetupData.acc
  refine fold ?_ ?_
  · intro j hj; simp only [memo_eq];exact h.zero t (by omega)
  intro i hi u v huv
  exact h.mac (by omega) huv (hd.left i hi t ht) (hd.trap i hi k hk t ht)

theorem column (h : Hom l a b r) (hd : DataMatch r l m d e) {i : Nat} (hi : i < m+3*l)
    (ht : t < l) : Agree r t (d.column a m i t) (e.column b m i t) := by
  unfold SetupData.column
  split
  · exact hd.left _ ‹i < m› _ ht
  intro j hj
  simp only [memo_eq]
  exact h.minus _ (by omega) (hd.gadget (i-m) (by omega) t ht j hj)
    (h.acc hd (k := i-m) (by omega) ht j hj)

theorem setup (h : Hom l a b r) (hd : DataMatch r l m d e) {i : Nat} (hi : i < m+3*l) :
    PolyAgree r (2*l) (d.setup a l m i) (e.setup b l m i) := by
  intro t ht j hj
  simp only [SetupData.setup,memo_eq]
  refine h.plus _ ht (hd.anchor _ hi _ ht _ hj) (h.mul ht (hd.p t ht) ?_ j hj)
  intro s hs; split
  · simp only [memo_eq]
    exact h.minus _ ht (h.column hd hi ‹t < l› s hs) (h.down (hd.anchor _ hi) t ht s hs)
  · simp only [memo_eq];exact h.zero _ ht

end Hom
end ExpLUT.InitPTX.Ring

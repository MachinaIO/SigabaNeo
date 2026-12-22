import ExpLUT.InitRingAutomorphism
import ExpLUT.InitRingGrid

/-! A second interpretation of the polynomial formulas. Products use a
direct coefficient sum and automorphisms use substitution on monomials.
Only projection does a sequence of modular centered drops. -/

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

namespace Direct
open Fourier

def vector (q : Nat) (x : Vec Nat) := liftVec q x
def multiplyAt (q : Nat) (x y : Vec Nat) (j : Nat) :=
  (schoolbook (vector q x) (vector q y) j).val
def automorphismAt (q : Nat) (k : Nat) (x : Vec Nat) (j : Nat) :=
  (substitute k (vector q x) j).val

def coeff (a : Basis) (w : Words) (l : Nat) : Nat → Expr → Poly Nat
  | _,.zero => layer 0 fun _ _ => 0
  | _,.load b u => layer 0 fun t j => w b (u + Layout.index t j) % B
  | n,.repack x => coeff a w l n x
  | n,.add x y =>
    let u := coeff a w l n x
    let v := coeff a w l n y
    layer n fun t j => (u t j+v t j)%a.table.q t
  | n,.sub x y =>
    let u := coeff a w l n x
    let v := coeff a w l n y
    layer n fun t j => (u t j+a.table.q t-v t j)%a.table.q t
  | n,.mul x y =>
    let u := coeff a w l n x
    let v := coeff a w l n y
    layer n fun t => multiplyAt (a.table.q t) (u t) (v t)
  | n,.aut k x =>
    let u := coeff a w l n x
    layer n fun t => automorphismAt (a.table.q t) k (u t)
  | n,.digit d x =>
    let u := coeff a w l l x
    layer n fun t j => if t < l then
      (Digit.pick (centered (u (d/3) j) (a.table.q (d/3))) (d%3) % (a.table.q t : Int)).toNat
      else 0
  | _,.project d x =>
    let u := coeff a w l (2*l) x
    a.table.modular.down l (layer (2*l) fun t j => u t j*a.weight d t%a.table.q t)
  | n,.move _ s x =>
    let u := coeff a w l n x
    layer n fun t j =>
      let i := (16+j-s)%16
      let v := u t i
      if i+s < 16 ∨ v = 0 then v else a.table.q t-v
  | n,.pad x =>
    let u := coeff a w l l x
    layer n fun t j => if t < l then u t j else 0

def Good : Expr → Prop
  | .zero | .load .. => True
  | .repack x | .project _ x | .digit _ x | .move _ _ x | .pad x => Good x
  | .mul x y | .add x y | .sub x y => Good x ∧ Good y
  | .aut k x => k ∈ [1,9,17,25] ∧ Good x

theorem mul_congr {q : Nat} {x y u v : Vec Nat}
    (hx : ∀ i < 16, x i = u i) (hy : ∀ i < 16, y i = v i) (j : Nat) :
    multiplyAt q x y j = multiplyAt q u v j := by
  unfold multiplyAt vector
  simp only [schoolbook,liftVec,memo_eq]
  apply congrArg ZMod.val
  refine Finset.sum_congr rfl fun i hi => Finset.sum_congr rfl fun k hk => ?_
  rw [hx _ (Finset.mem_range.mp hi),hy _ (Finset.mem_range.mp hk)]

theorem aut_congr {q k : Nat} {x u : Vec Nat}
    (hx : ∀ i < 16, x i = u i) (j : Nat) :
    automorphismAt q k x j = automorphismAt q k u j := by
  unfold automorphismAt vector
  simp only [substitute,liftVec,memo_eq]
  apply congrArg ZMod.val
  refine Finset.sum_congr rfl fun i hi => ?_
  rw [hx _ (Finset.mem_range.mp hi)]

theorem canonical {a : Basis} {e : Env} {l n t : Nat} (h : Initial a e l)
    (ht : t < n) (hn : n ≤ 2*l) {x : Expr} (r : x.Ready a e.z.words e l n) :
    Canonical a.table t (x.eval (a.ops e.z.words) l n t) :=
  fun j hj => (h.correct x hn r t ht j hj).2

theorem agrees {a : Basis} {e : Env} {l n : Nat} (h : Initial a e l) (ok : Valid a.table l)
    (x : Expr) (hn : n ≤ 2*l) (r : x.Ready a e.z.words e l n) (g : Good x) :
    ∀ t < n, ∀ j < 16, x.eval (a.ops e.z.words) l n t j = coeff a e.z.words l n x t j := by
  induction x generalizing n <;> intro t ht j hj <;>
    rw [Expr.Ready] at r <;> rw [Good] at g <;> rw [Expr.eval,coeff]
  case zero | load => rfl
  case repack _ ih =>
    simp only [layer,memo_eq];exact ih hn r g t ht j hj
  case add _ _ ix iy | sub _ _ ix iy =>
    simp only [layer,memo_eq]
    rw [ix hn r.1 g.1 t ht j hj,iy hn r.2 g.2 t ht j hj];rfl
  case mul _ _ ix iy =>
    simp only [layer,memo_eq]
    obtain ⟨small,eq⟩ := multiply ok (by omega) (canonical h ht hn r.1) (canonical h ht hn r.2) j hj
    refine Eq.trans ?_ (mul_congr (ix hn r.1 g.1 t ht) (iy hn r.2 g.2 t ht) j)
    exact (ZMod.val_natCast_of_lt small).symm.trans (congrArg ZMod.val eq)
  case aut _ _ ih =>
    simp only [layer,memo_eq]
    obtain ⟨small,eq⟩ := aut_cast ok (by omega) (canonical h ht hn r) g.1 j hj
    refine Eq.trans ?_ (aut_congr (ih hn r g.2 t ht) j)
    exact (ZMod.val_natCast_of_lt small).symm.trans (congrArg ZMod.val eq)
  case digit d _ ih =>
    simp only [layer,memo_eq]
    rw [ih (by omega) r.2 g (d/3) (by have := r.1;omega) j hj];rfl
  case project d _ ih =>
    have z : Hom l a.table.modular a.table.modular (fun _ => Eq) := by
      constructor <;> intros <;> subst_vars <;> rfl
    refine z.down ?_ t (by omega) j hj
    intro v hv i hi
    simp only [layer,memo_eq]
    rw [ih (Nat.le_refl _) r.2.1 g v hv i hi];rfl
  case move side s _ ih =>
    simp only [layer,memo_eq]
    rw [ih hn r.2.2.2.2 g t ht ((16+j-s)%16) (by omega)];rfl
  case pad _ ih =>
    simp only [layer,memo_eq]
    split
    · exact ih (by omega) r g t ‹t < l› j hj
    rfl

end Direct
end ExpLUT.InitPTX.Ring

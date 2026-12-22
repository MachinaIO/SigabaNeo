import PE.ExpLUT.Practical.CircuitUniformKeyMath

/-! Exact signed Q64 wires, including arbitrary pivots. The representation
is tied to the real-valued specification by a decoding equality. -/
open AdvancedEncryption.ExpLUT.Practical
namespace ExpLUTSaved.Uniform.KeyNet
open ExpLUTSaved.Uniform.EncNet ExpLUTSaved.Uniform.Net ExpLUTSaved.Uniform.RingNet Cslib SigabaNeo SigabaNeo.Encode SigabaNeo.Lattices Compact
section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000
variable {S : Type} {G H : Ctx S} {n m q k r u v : ℕ} {α β : Type}
open FixedPoint
open scoped ComplexConjugate
variable {a b : S → ℝ} {x y : S → ℂ}

def RealW (k : ℕ) (G : Ctx S) (a : S → ℝ) :=
  Σ z, I k G z ×' ∀ t, decode 64 (z t) = a t
def C (k : ℕ) (G : Ctx S) (x : S → ℂ) :=
  RealW k G (fun t => (x t).re) ×' RealW k G (fun t => (x t).im)
abbrev CP (G : Ctx S) (u k : ℕ) := Calc G u (C k)
abbrev RP (G : Ctx S) (u k : ℕ) := Calc G u (RealW k)

@[macro_inline] def sr : Stable (S := S) (RealW k) := by
  rintro _ _ e _ ⟨z,w,h⟩; exact ⟨z,sti e w,h⟩
@[macro_inline] def sc : Stable (S := S) (C k) := fun _ _ e _ x => ⟨sr e x.1,sr e x.2⟩
@[macro_inline] def cv (w : C k G x) : CP G 0 k x := Calc.val sc w
@[macro_inline] def rv (w : RealW k G a) : RP G 0 k a := Calc.val sr w
def rwZero : RealW k G (fun _ => 0) :=
  ⟨_,iconst 0 (Nat.two_pow_pos _),fun _ => by simp [decode]⟩
def cZero : C k G (fun _ => 0) := ⟨rwZero,rwZero⟩

@[macro_inline] def RealW.expand (w : RealW k G a) (h : k ≤ n) : RealW n G a := by
  obtain ⟨z,r,f⟩ := w; exact ⟨_,r.expand h,f⟩
@[macro_inline] def C.expand (w : C k G x) (h : k ≤ n) : C n G x := ⟨w.1.expand h,w.2.expand h⟩

@[macro_inline] def realIP {z : S → ℤ} (w : IP G u k z) (f : ∀ t, decode 64 (z t) = a t) : RP G u k a := by
  intro D e
  obtain ⟨_,r,x⟩ := w _ e
  exact ⟨_,r,z,x,f⟩
@[macro_inline] def rNeg (w : RealW k G a) : RealW k G (fun t => -a t) := by
  obtain ⟨_,x,l⟩ := w
  exact ⟨_,x.flip,fun t => by dsimp only; rw [←l]; simp [decode,neg_div]⟩

@[macro_inline] def rAdd (v : RealW k G a) (w : RealW k G b) :
    RP G (addI k) (k+1) (fun t => a t+b t) := by
  rintro D e
  obtain ⟨_,r,h⟩ := sr e v
  obtain ⟨_,s,g⟩ := sr e w
  obtain ⟨_,p,y⟩ := plusI r s
  exact ⟨_,p,_,y,fun t => by rw [add_exact,h,g]⟩

@[macro_inline] def rMul (v : RealW n G a) (w : RealW m G b) :
    RP G (mulI n m) (n+m) (fun t => quantize 64 (a t*b t)) := by
  obtain ⟨_,r,h⟩ := v
  obtain ⟨_,s,g⟩ := w
  have j := iRight (iMul (iv r) (iv s)) 64
  rw [Nat.zero_add] at j
  exact realIP j (fun t => by rw [←h,←g]; exact mul_eq _ _ _)

def divWidth (k : ℕ) := 64+k
@[macro_inline] def rDiv (v : RealW k G a) (w : RealW k G b) :
    RP G (quoI (divWidth k)) (divWidth k) (fun t => quantize 64 (a t/b t)) := by
  intro D e
  obtain ⟨x,r,h⟩ := sr e v
  obtain ⟨y,s,g⟩ := sr e w
  obtain ⟨_,p,z⟩ := divideI (r.shl 64) (s.expand (Nat.le_add_left k 64))
  refine ⟨_,p,_,z,fun t => ?_⟩
  dsimp only
  rw [←h,←g]
  by_cases l : y t = 0
  · simp [l,decode,quantize,trunc]
  exact FixedPoint.div_eq 64 _ _ l

@[macro_inline] def rRoot (v : RealW k G a) :
    RP G (sqrtI k 64) (64+k) (fun t => root 64 (a t)) := by
  intro D e
  obtain ⟨x,r,h⟩ := sr e v
  obtain ⟨_,p,z⟩ := rootI r 64
  refine ⟨_,p,_,z,fun t => ?_⟩
  dsimp only
  rw [←h,←root_decode]
  by_cases l : 0 ≤ x t
  · rw [Int.toNat_of_nonneg l]
  have hn : decode 64 (x t) * (2^64)^2 ≤ 0 := by
    unfold decode
    exact mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg
      (by exact_mod_cast le_of_not_ge l) (by positivity)) (by positivity)
  rw [Int.toNat_eq_zero.mpr (le_of_not_ge l)]
  rw [root,root,Nat.floor_of_nonpos hn]
  simp [decode]

@[macro_inline] def mkC (v : RP G u k (fun t => (x t).re)) (w : RP G r k (fun t => (x t).im)) :
    CP G (u+r) k x := v.both w sr

@[macro_inline] def adjC (v : CP G u k x) : CP G u k (fun t => conj (x t)) := by
  intro D e
  obtain ⟨_,p,w⟩ := v D e
  exact ⟨_,p,w.1,rNeg w.2⟩
@[macro_inline] def diagC (v : CP G u k x) : CP G u k (fun t => ((x t).re : ℂ)) := by
  intro D e
  obtain ⟨_,p,w⟩ := v D e
  exact ⟨_,p,w.1,rwZero⟩

def addC (n m : ℕ) := addI (max n m)+addI (max n m)
@[macro_inline] def cAdd (a : CP G u n x) (b : CP G v m y) :
    CP G (u+v+addC n m) (max n m+1) (fun t => x t+y t) := by
  apply (a.both b sc).thenDo
  intro D _ w
  have j := w.1.expand (le_max_left n m)
  have l := w.2.expand (le_max_right n m)
  exact mkC (rAdd j.1 l.1) (rAdd j.2 l.2) D (Sub.refl _)
@[macro_inline] def cSub (a : CP G u n x) (b : CP G v m y) :
    CP G (u+v+addC n m) (max n m+1) (fun t => x t-y t) := by
  simp only [sub_eq_add_neg]
  apply cAdd a
  intro D e
  obtain ⟨_,p,w⟩ := b D e
  exact ⟨_,p,rNeg w.1,rNeg w.2⟩

def scaleC (n m : ℕ) := mulI n m+mulI n m
@[macro_inline] def cScale (a : CP G u n x) (y : RP G v m b) :
    CP G (u+v+scaleC n m) (n+m) (fun t => LDL.roundC 64 (x t * (b t : ℂ))) := by
  apply (a.both y sc).thenDo
  intro D _ w
  apply mkC (u := mulI n m) (r := mulI n m) _ _ D (Sub.refl _)
  · simpa [LDL.roundC] using rMul w.1.1 w.2
  · simpa [LDL.roundC] using rMul w.1.2 w.2

def divideC (k : ℕ) := quoI (divWidth k)+quoI (divWidth k)
@[macro_inline] def cDivide (a : C k G x) (w : RealW k G b) :
    CP G (divideC k) (divWidth k) (fun t => LDL.roundC 64 (x t / (b t : ℂ))) := by
  apply mkC
  · simpa [LDL.roundC,div_eq_mul_inv,←Complex.ofReal_inv] using rDiv a.1 w
  · simpa [LDL.roundC,div_eq_mul_inv,←Complex.ofReal_inv] using rDiv a.2 w

def pairCost (n m : ℕ) := mulI n m+mulI n m+addI (n+m)
def timesC (n m : ℕ) := pairCost n m+pairCost n m
@[macro_inline] def cPair {f g : S → ℝ} (l : RP G (mulI n m) (n+m) f) (r : RP G (mulI n m) (n+m) g) :
    RP G (pairCost n m) (n+m+1) (fun t => f t+g t) := by
  apply (l.both r sr).thenDo
  intro E _ z
  exact rAdd z.1 z.2 E (Sub.refl _)

@[macro_inline] def cTimes (a : CP G u n x) (b : CP G v m y) :
    CP G (u+v+timesC n m) (n+m+1) (fun t => LDL.times 64 (x t) (y t)) := by
  apply (a.both b sc).thenDo
  intro D _ w
  have a1 := rMul w.1.1 w.2.1
  have a2 := rMul w.1.2 w.2.2
  have a3 := rMul w.1.1 w.2.2
  have a4 := rMul w.1.2 w.2.1
  apply mkC (u := pairCost n m) (r := pairCost n m) _ _ D (Sub.refl _)
  · simp only [LDL.times,sub_eq_add_neg]
    apply cPair a1
    intro E e
    obtain ⟨_,s,f⟩ := a2 E e
    exact ⟨_,s,rNeg f⟩
  exact cPair a3 a4

@[macro_inline] def rSum {x : S → Fin n → ℝ} (v : Vec n (RealW k) G x) :
    RP G (sumI n k 0) (k+n) (fun t => ∑ i, x t i) := by
  let z i := (v i).1
  let w i := (v i).2.1
  have e i := (v i).2.2
  apply realIP (iVecSum (b := fun t i => z i t) (fun i => iv (w i)))
  intro t
  simp only [← e _ t,z,decode,Int.cast_sum,Finset.sum_div]

def sumC (n k u : ℕ) := n*u+(sumI n k 0+sumI n k 0)
@[macro_inline] def cSum {x : S → Fin n → ℂ} (v : ∀ i, CP G u k (fun t => x t i)) :
    CP G (sumC n k u) (k+n) (fun t => ∑ i, x t i) := by
  apply (Calc.vec sc v).thenDo
  intro D _ w
  apply mkC (u := sumI n k 0) (r := sumI n k 0) _ _ D (Sub.refl _)
  · simp only [Complex.re_sum]; exact rSum fun i => (w i).1
  · simp only [Complex.im_sum]; exact rSum fun i => (w i).2

end
end ExpLUTSaved.Uniform.KeyNet

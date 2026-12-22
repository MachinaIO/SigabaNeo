import ExpLUT.InitRingHom
import ExpLUT.InitRingSigned
import ExpLUT.ProjectMath
import ExpLUT.Factor

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

structure Tables where
  q : Nat → Nat
  root : Nat → Nat
  normalization : Nat → Nat
  cross : Nat → Nat → Nat

def Tables.power (a : Tables) (t j : Nat) := (a.root t)^j % a.q t

/-- The independent arithmetic has no machine words, offsets, Shoup
factors, reciprocal constants, or PTX state. -/
def Tables.modular (a : Tables) : Ops Nat where
  zero := 0
  plus t u v := (u+v)%a.q t
  minus t u v := (u+a.q t-v)%a.q t
  point t u v := u*v%a.q t
  twist t i u := u*a.power t i%a.q t
  scale t u := u*a.normalization t%a.q t
  drop d t u v := Projection.lower u v (a.q d) (a.q t) (a.cross d t)

def PairAt (w : Words) (p v q : Nat) :=
  v < q ∧ w .cfg p % B = v ∧ w .cfg (p+8) % B = v*B/q

structure Encoded (l : Nat) (w : Words) (a : Tables) : Prop where
  size : ∀ t < 2*l, 0 < a.q t ∧ a.q t < 2^31
  modulus : ∀ t < 2*l, w .cfg (Layout.modulus t) % B = a.q t
  psi : ∀ t < 2*l, ∀ j < 32, PairAt w (Layout.psi l t j) (a.power t j) (a.q t)
  invN : ∀ t < 2*l, PairAt w (Layout.invN l t) (a.normalization t) (a.q t)
  inv : ∀ d < 2*l, l ≤ d → ∀ t < d, PairAt w (Layout.inv l d t) (a.cross d t) (a.q t)
  recip : ∀ t < 2*l,
    let r := w .cfg (Layout.rest l t) % B
    let v := w .cfg (Layout.reciprocal l t) % B
    r < a.q t ∧ v*a.q t+r = B

def Matches (e : Env) (a : Tables) (t : Nat) (x : T) (u : Nat) :=
  T.val e x = u ∧ u < a.q t

namespace Encoded
open Codegen
variable {l t : Nat} {e : Env} {a : Tables} {x y : T} {u v : Nat}

theorem bound (h : Encoded l e.z.words a) (ht : t < 2*l) : 2*a.q t < B := by
  have := (h.size t ht).2; unfold B;omega

theorem time (h : Encoded l e.z.words a) (ht : t < 2*l) (hx : Matches e a t x u)
    {p : Nat} (hw : PairAt e.z.words p v (a.q t)) :
    Matches e a t (times x p (q t)) (u*v%a.q t) := by
  refine ⟨?_,Nat.mod_lt _ (h.size _ ht).1⟩
  change ExpLUT.shoup (T.val e x) (e.z.words .cfg p % B) (e.z.words .cfg (p+8) % B)
    (e.z.words .cfg (Layout.modulus t) % B) = _
  rw [hx.1,hw.2.1,hw.2.2,h.modulus _ ht,shoup_eq hx.2 hw.1 (h.bound ht)]

theorem product (h : Encoded l e.z.words a) (ht : t < 2*l)
    (hx : Matches e a t x u) (hy : Matches e a t y v) :
    Matches e a t (Codegen.point l t x y) (u*v%a.q t) := by
  have hp := (h.size _ ht).1
  have hq := h.bound ht
  have hr := h.recip _ ht
  refine ⟨?_,Nat.mod_lt _ hp⟩
  let m := e.z.words .cfg (Layout.modulus t) % B
  change ExpLUT.red (ExpLUT.shoup (T.val e x) (T.val e y)
    (ExpLUT.factor (T.val e y) m (e.z.words .cfg (Layout.reciprocal l t) % B)
      (e.z.words .cfg (Layout.rest l t) % B)) m) m = _
  unfold m
  have small := Nat.mod_lt (u*v) hp
  rw [hx.1,hy.1,h.modulus _ ht, factor_eq hy.2 (h.size _ ht).2
    (Nat.mod_lt _ (by decide)) hr.1 hr.2,shoup_eq hx.2 hy.2 hq,
    ExpLUT.reduce hq (by omega),Nat.mod_mod]

theorem hom (h : Encoded l e.z.words a) :
    Hom l (Codegen.ops l) a.modular (Matches e a) where
  zero t ht := ⟨rfl,(h.size _ ht).1⟩
  plus t ht x u y v hx hy := by
    refine ⟨?_,Nat.mod_lt (u+v) (h.size _ ht).1⟩
    change ExpLUT.sum (T.val e x) (T.val e y) (e.z.words .cfg (Layout.modulus t) % B) = (u+v)%a.q t
    rw [hx.1,hy.1,h.modulus _ ht,sum_eq hx.2 hy.2 (h.bound ht)]
  minus t ht x u y v hx hy := by
    refine ⟨?_,Nat.mod_lt (u+a.q t-v) (h.size _ ht).1⟩
    change ExpLUT.diff (T.val e x) (T.val e y) (e.z.words .cfg (Layout.modulus t) % B) = (u+a.q t-v)%a.q t
    rw [hx.1,hy.1,h.modulus _ ht,diff_eq hx.2 hy.2 (h.bound ht)]
  point _ ht _ _ _ _ hx hy := h.product ht hx hy
  twist _ ht i hi _ _ hx := h.time ht hx (h.psi _ ht i hi)
  scale _ ht _ _ hx := h.time ht hx (h.invN _ ht)
  drop d hd hld t ht x u y v hx hy := by
    have kt : t < 2*l := by omega
    have hw := h.inv d hd hld t ht
    have hb := h.bound hd
    constructor
    · let p := Layout.inv l d t
      let m := e.z.words .cfg (Layout.modulus t) % B
      change ExpLUT.shoup (dcInput (T.val e x) (T.val e y) (e.z.words .cfg (Layout.modulus d) % B) m)
        (e.z.words .cfg p % B) (e.z.words .cfg (p+8) % B) m = Projection.lower u v (a.q d) (a.q t) (a.cross d t)
      unfold p m
      rw [hx.1,hy.1,h.modulus _ hd,h.modulus _ kt,hw.2.1,hw.2.2,
        projection_lower hx.2 hy.2 (by omega) (h.bound kt) hw.1]
    · exact Nat.mod_lt _ (h.size _ kt).1

end Encoded
end ExpLUT.InitPTX.Ring

import ExpLUT.InitRingInverse
import ExpLUT.InitRingBridge

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

namespace Fourier

variable {a : Tables} {t l : Nat}

/-- Input-side ring conditions. In particular the proof needs neither
primality nor a choice of primitive generator beyond the half-turn law. -/
structure Valid (a : Tables) (l : Nat) : Prop where
  root : ∀ t < 2*l, (a.root t : ZMod (a.q t))^16 = -1
  norm : ∀ t < 2*l, 16*(a.normalization t : ZMod (a.q t)) = 1
  odd : ∀ d < 2*l, l ≤ d → Odd (a.q d)
  inv : ∀ d < 2*l, l ≤ d → ∀ t < d, a.q d*a.cross d t ≡ 1 [MOD a.q t]

def castRel (a : Tables) (t j x : Nat) (u : ZMod (a.q t)) :=
  j = t → x < a.q t ∧ (x : ZMod (a.q t)) = u

def localOps (a : Tables) : Ops Nat := {a.modular with drop := fun _ _ _ _ => 0}

def localRing (a : Tables) (t : Nat) : Ops (ZMod (a.q t)) :=
  arithmetic (a.root t) (a.normalization t)

theorem cast_ops (a : Tables) (t l : Nat) (hp : 0 < a.q t) :
    Hom l (localOps a) (localRing a t) (castRel a t) where
  zero i _ := by intro _; exact ⟨hp,Nat.cast_zero⟩
  plus i _ x u y v hx hy := by
    intro hi;subst i
    refine ⟨Nat.mod_lt _ hp,?_⟩
    change (((x+y)%a.q t : Nat) : ZMod (a.q t)) = u+v
    rw [ZMod.natCast_mod,Nat.cast_add,(hx rfl).2,(hy rfl).2]
  minus i _ x u y v hx hy := by
    intro hi;subst i
    refine ⟨Nat.mod_lt _ hp,?_⟩
    have := (hy rfl).1
    change (((x+a.q t-y)%a.q t : Nat) : ZMod (a.q t)) = u-v
    rw [ZMod.natCast_mod,Nat.cast_sub (by omega),Nat.cast_add,ZMod.natCast_self,
      add_zero,(hx rfl).2,(hy rfl).2]
  point i _ x u y v hx hy := by
    intro hi;subst i
    refine ⟨Nat.mod_lt _ hp,?_⟩
    change (((x*y)%a.q t : Nat) : ZMod (a.q t)) = u*v
    rw [ZMod.natCast_mod,Nat.cast_mul,(hx rfl).2,(hy rfl).2]
  twist i _ j _ x u hx := by
    intro hi;subst i
    refine ⟨Nat.mod_lt _ hp,?_⟩
    change (((x*(a.root t^j%a.q t))%a.q t : Nat) : ZMod (a.q t)) = u*(a.root t : ZMod (a.q t))^j
    rw [ZMod.natCast_mod,Nat.cast_mul,ZMod.natCast_mod,Nat.cast_pow,(hx rfl).2]
  scale i _ x u hx := by
    intro hi;subst i
    refine ⟨Nat.mod_lt _ hp,?_⟩
    change (((x*a.normalization t)%a.q t : Nat) : ZMod (a.q t)) = u*(a.normalization t : ZMod (a.q t))
    rw [ZMod.natCast_mod,Nat.cast_mul,(hx rfl).2]
  drop _ _ _ _ _ _ _ _ _ _ _ := by intro _;exact ⟨hp,Nat.cast_zero⟩

def liftVec (q : Nat) (x : Vec Nat) : Vec (ZMod q) := memo 0 fun i => (x i : ZMod q)

def Canonical (a : Tables) (t : Nat) (x : Vec Nat) := ∀ i < 16, x i < a.q t

theorem matches_lift {x : Vec Nat} (h : Canonical a t x) :
    Agree (castRel a t) t x (liftVec (a.q t) x) := by
  intro i hi _
  exact ⟨h _ hi,by rw [liftVec,memo_eq]⟩

theorem multiply (ok : Valid a l) (ht : t < 2*l) {x y : Vec Nat}
    (hx : Canonical a t x) (hy : Canonical a t y) (i : Nat) (hi : i < 16) :
    let u := a.modular.mul t x y i
    u < a.q t ∧ (u : ZMod (a.q t)) = schoolbook (liftVec (a.q t) x) (liftVec (a.q t) y) i := by
  have hp := Nat.zero_lt_of_lt (hx 0 (by decide))
  have h := (cast_ops a t l hp).mul ht (matches_lift hx) (matches_lift hy) i hi rfl
  unfold localRing at h
  rw [convolution (ok.root t ht) (ok.norm t ht) t _ _ i hi] at h
  exact h
end Fourier
end ExpLUT.InitPTX.Ring

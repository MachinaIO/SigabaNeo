import SigabaNeoStd.Lattices.GPU.Runtime.Wide

namespace SigabaNeo.Lattices.GPU.Runtime.Power
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000

/-! The modular power loops used by the monomial, transform and gadget
kernels. The invariant is a congruence for the whole remaining exponent. -/
open DoubleWord Reduction BitOps
local notation "B" => (2^64 : ℕ)
variable {a x e p : ℕ}

def even (e : ℕ) :=
  let b := AluOp.apply (.setp .eq 64 false) [mask e 1,1]
  AluOp.apply (.not 1) [AluOp.apply (.xor 1) [b,0]]

theorem even_eq (e : ℕ) : IntOp.taken (even e) = decide (e%2 = 0) := by
  rw [even,show mask e 1 = e%2 from mask_eq e (show 1 ≤ 64 by decide)]
  have cases : e%2 = 0 ∨ e%2 = 1 := by omega
  rcases cases with k|k <;> rw [k] <;> rfl

def update (p e a x : ℕ) := if e%2 = 0 then x else x*a%p

theorem update_lt (hx : x < p) (e a : ℕ) : update p e a x < p := by
  unfold update
  split
  · exact hx
  · exact Nat.mod_lt _ (Nat.zero_lt_of_lt hx)

theorem square_eq (ha : a < B) (hp : 0 < p) (lim : p ≤ B) :
    Wide.reduce (square a) p = a*a%p := by
  rw [DoubleWord.square_eq ha,Wide.reduce_eq (prod_lt ha ha) hp lim]

theorem halve (a e x p : ℕ) :
    (update p e a x * (a*a%p)^(e/2))%p = (x * a^e)%p := by
  have f (y : ℕ) : (y * (a*a%p)^(e/2))%p = (y * a^(2*(e/2)))%p := by
    rw [← Nat.mul_mod_mod,← Nat.pow_mod,Nat.mul_mod_mod,pow_mul,pow_two]
  rw [f,update]
  split
  · rw [show 2*(e/2) = e by omega]
  · rw [Nat.mod_mul_mod,Nat.mul_assoc,← pow_succ',show 2*(e/2)+1 = e by omega]

variable {T : Type} {P : Machine T} {t : T} {R W : Loc → Prop} {M : Mem}

theorem run (head : ℕ → ℕ → ℕ → Thread) (done : ℕ → Thread)
    (hp : 0 < p) (lim : p ≤ B) (endAt : ∀ a x, head 0 a x = done x)
    (step : ∀ e a x, 0 < e → e < B → a < B → x < p →
      Through P t R W M (head e a x) M (head (e/2) (a*a%p) (update p e a x)))
    (he : e < B) (ha : a < B) (hx : x < p) :
    Through P t R W M (head e a x) M (done (x*a^e%p)) := by
  induction e using Nat.strong_induction_on generalizing a x with
  | ind e ih =>
    by_cases z : e = 0
    · rw [z,endAt,pow_zero,Nat.mul_one,Nat.mod_eq_of_lt hx]
      exact fun s h => ⟨s,Segment.refl,h⟩
    have lt : e/2 < e := by omega
    rw [← halve]
    exact (step e a x (by omega) he ha hx).chain
      (ih _ lt (lt.trans he) ((Nat.mod_lt _ hp).trans_le lim) (update_lt hx e a))

end SigabaNeo.Lattices.GPU.Runtime.Power

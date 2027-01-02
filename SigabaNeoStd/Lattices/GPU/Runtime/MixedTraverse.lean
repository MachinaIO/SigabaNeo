import SigabaNeoStd.Lattices.GPU.Runtime.Scratch
import SigabaNeoStd.Lattices.GPU.Runtime.MixedWide

namespace SigabaNeo.Lattices.GPU.Runtime.Mixed
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3800000

open Regs Reduction DoubleWord BitOps IntOp
local notation "B" => (2^64 : ℕ)

/-! Execution invariants shared by mixed-radix conversion and evaluation.
The inner traversal consumes the stored digits from most to least significant. -/

variable {T : Type} {P : Machine T} {t : T} {R W : Loc → Prop} {M : Mem}
  {s : Series} {p n k i x y : ℕ}

theorem each (head : ℕ → Thread)
    (step : ∀ j < n, Through P t R W M (head j) M (head (j+1))) :
    Through P t R W M (head 0) M (head n) := by
  suffices ∀ k ≤ n, Through P t R W M (head 0) M (head k) from this n le_rfl
  intro k
  induction k with
  | zero => exact fun _ z l => ⟨z,Segment.refl,l⟩
  | succ j ih => exact fun h => (ih (Nat.le_of_succ_le h)).chain (step j h)

theorem evaluateFrom (s : Series) (head : ℕ → ℕ → Thread) (hp : 0 < p) (hx : x < p)
    (step : ∀ j < n, ∀ u < p,
      Through P t R W M (head (j+1) u) M (head j ((s.q j*u+s.digit j)%p))) :
    Through P t R W M (head n x) M (head 0 (s.eval p n x)) := by
  suffices ∀ k ≤ n, ∀ u < p,
      Through P t R W M (head k u) M (head 0 (s.eval p k u)) by
    exact this n le_rfl x hx
  intro k
  induction k with
  | zero =>
    intro _ x hx
    rw [s.eval_zero hx]
    exact fun z l => ⟨z,Segment.refl,l⟩
  | succ k ih =>
    intro bound x hx
    rw [s.eval_step]
    exact (step k bound x hx).chain (ih (by omega) _ (Nat.mod_lt _ hp))

theorem evaluate (s : Series) (head : ℕ → ℕ → Thread) (hp : 0 < p)
    (step : ∀ j < n, ∀ u < p,
      Through P t R W M (head (j+1) u) M (head j ((s.q j*u+s.digit j)%p))) :
    Through P t R W M (head n 0) M (head 0 (s.value n%p)) := by
  rw [← s.eval_top]
  exact evaluateFrom s head hp hp step

theorem delta (hp : 0 < s.q k) (lim : s.q k ≤ B)
    (hf : s.factor k < B) (ha : s.raw k < B) :
    revSub (Wide.product (s.factor k) (s.raw k) (s.q k)) (s.value k%s.q k) (s.q k%B) =
      s.diff k (s.value k%s.q k) := by
  rw [Wide.product_eq hf ha hp lim,revSub_eq (Nat.mod_lt _ hp) (Nat.mod_lt _ hp) lim]
  rfl

theorem recovered (hp : 0 < s.q k) (lim : s.q k ≤ B) (hi : s.inv k < B) :
    Wide.product (s.inv k) (s.diff k (s.value k%s.q k)) (s.q k) = s.digit k :=
  Wide.product_eq hi (lt_of_lt_of_le (Nat.mod_lt _ hp) lim) hp lim

theorem previousSlot (a o j : ℕ) :
    plus (slot a o (j+1)) (B-24) = slot a o j := by
  simp only [slot,plus_eq,low_eq,scaled_eq (by decide : 3 ≤ 64),base,
    Nat.mod_add_mod,Nat.add_mod_mod,Nat.mod_mul_mod]
  omega

theorem prevZero (fit : k+1 < B) :
    IntOp.taken (AluOp.apply (.setp .eq 64 true) [plus (k+1) (B-1),0]) = decide (k=0) := by
  rw [dec fit,zero64 (by omega)]

theorem prevNonzero (fit : k+1 < B) :
    IntOp.taken (AluOp.apply (.setp .ne 64 true) [plus (k+1) (B-1),0]) = decide (k≠0) := by
  rw [dec fit,nonzero (by omega)]

theorem next (lim : n < B) (hk : k < n) :
    IntOp.taken (ltU 64 (plus k 1) n) = decide (k+1 < n) := by
  rw [inc (by omega),ltU_eq (by omega) lim,taken_bit]

end SigabaNeo.Lattices.GPU.Runtime.Mixed

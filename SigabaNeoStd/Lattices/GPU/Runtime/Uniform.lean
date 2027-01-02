import SigabaNeoStd.Lattices.GPU.Runtime.SampleTape

namespace SigabaNeo.Lattices.GPU.Runtime.Uniform
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3200000

/-! Read whole words until the first one in the largest suffix of [0,2^64)
whose size is a multiple of the requested span. Failure is observable. -/
open Reduction DoubleWord Regs Sample
local notation "B" => (2^64 : ℕ)
variable {T : Type} {P : Machine T} {t : T} {M : Mem} {R W : Loc → Prop}
  {n q i x : ℕ}

def draw (q : ℕ) (xs : ℕ → ℕ) (j : ℕ) : ℕ → Option ℕ
  | 0 => none
  | k+1 => if xs j < B%q then draw q xs (j+1) k else some (xs j)

theorem bounded (xs : ℕ → ℕ) (b : ∀ j, xs j < B) (e : draw q xs i n = some x) : x < B := by
  induction n generalizing i with
  | zero => cases e
  | succ k ih =>
    rw [draw] at e
    split at e
    · exact ih e
    · cases e;exact b _

def threshold (q : ℕ) := norm (neg64 (q%B)) q

theorem threshold_eq (hq : 0 < q) (lim : q ≤ B) : threshold q = B%q := by
  rcases lim.eq_or_lt with rfl|lt
  · rw [threshold,Nat.mod_self]
    rw [norm_eq (show neg64 0 < B by decide) hq (by rfl)];rfl
  rw [threshold,Nat.mod_eq_of_lt lt,neg64_eq lt hq,norm_eq (by omega) hq lt.le]
  exact (Nat.mod_eq_sub_mod lt.le).symm

theorem more (hn : n < B) (hi : i < n) :
    plus i 1 = i+1 ∧ IntOp.taken (IntOp.ltU 64 (plus i 1) n) = decide (i+1 < n) := by
  have b := Nat.lt_of_le_of_lt hi hn
  exact ⟨BitOps.inc b,by rw [BitOps.inc b,IntOp.lt_branch b hn]⟩

theorem scan (q n : ℕ) (xs : ℕ → ℕ) (head : ℕ → Thread) (stop : Option ℕ → Thread)
    (endAt : head n = stop none)
    (step : ∀ j, j < n → Through P t R W M (head j) M
      (if xs j < B%q then head (j+1) else stop (some (xs j)))) :
    Through P t R W M (head 0) M (stop (draw q xs 0 n)) := by
  suffices ∀ fuel j, j+fuel = n →
      Through P t R W M (head j) M (stop (draw q xs j fuel)) from this n 0 (Nat.zero_add n)
  intro fuel
  induction fuel with
  | zero =>
    intro j e
    rw [Nat.add_zero] at e
    rw [e,endAt,draw];exact fun s l => ⟨s,Segment.refl,l⟩
  | succ k ih =>
    intro j e
    have path := step j (by omega)
    rw [draw]
    split
    · rename_i retry
      rw [ite_eq_left retry] at path
      exact path.chain (ih _ (by omega))
    · rename_i hit
      rw [ite_eq_right hit] at path
      exact path

end SigabaNeo.Lattices.GPU.Runtime.Uniform

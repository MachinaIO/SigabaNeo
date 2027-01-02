import Mathlib.Data.Nat.ModEq
import SigabaNeoStd.Lattices.GPU.Runtime.NttState

namespace SigabaNeo.Lattices.GPU.Runtime.Ntt
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7500000

open Regs Reduction DoubleWord BitOps SigabaNeo.Lattices.NTT
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {p j k m n a y : ℕ} {N : Mem} {s z : Thread}

open IntOp
variable {c : v.BlockId}

/-! Rows belonging to one CTA are a progression with the grid size as
stride. The prefix predicate records all previously completed rows. -/
variable {f g : ℕ → ℕ} {l : Loc}

def Before (v : Input) (c : v.BlockId) (p : ℕ) (M : Mem) :=
  ∀ k, v.Active c k → k < p → v.holdsRow M k (v.result k)

theorem survive (h : Valid v) (ne : k ≠ p) (row : v.holdsRow M k f) :
    v.holdsRow (v.paint M p g) k f := by
  intro i hi
  refine ⟨(row i hi).1,fun j hj => ?_⟩
  have free : ¬v.row p (.heap 6 (v.s.width*v.index k i+j)) :=
    fun a => ne (row_unique ⟨i,hi,j,hj,rfl⟩ a)
  rw [outside h free]
  exact (row i hi).2 j hj

theorem Before.keep (past : Before v c p M) (h : Valid v) :
    Before v c p (v.paint M p f) :=
  fun k a lt => survive h lt.ne (past k a lt)

theorem Before.step (past : Before v c p M) (h : Valid v) (act : v.Active c p) :
    Before v c (p+v.call.blocks) (v.paint M p (v.result p)) := by
  intro k a lt
  rcases lt_trichotomy k p with less|rfl|more
  · exact past.keep h k a less
  · exact painted M _ (result_lt h _)
  · have mod : p ≡ k [MOD v.call.blocks] := act.2.trans a.2.symm
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt more) mod.dvd'
    omega

theorem nextActive (a : v.Active c p) (lt : p+v.call.blocks < v.rows) :
    v.Active c (p+v.call.blocks) := ⟨lt,by rw [Nat.add_mod_right,a.2]⟩

theorem twoRows (v : Input) (p k : ℕ) (l : Loc) :
    union (v.row p) (v.row k) l ↔ ∃ i < v.n, union (v.cell p i) (v.cell k i) l := by
  constructor
  · rintro (⟨i,h,a⟩|⟨i,h,b⟩)
    · exact ⟨i,h,.inl a⟩
    · exact ⟨i,h,.inr b⟩
  · rintro ⟨i,h,a|b⟩
    · exact .inl ⟨i,h,a⟩
    · exact .inr ⟨i,h,b⟩

theorem disjointRows (v : Input) (p k : ℕ) :
    let w := fun i => union (v.cell p i) (v.cell k i)
    Stride.Independent v.n (ro 1) w w := by
  constructor
  · rintro _ _ _ (a|b)
    · exact cell_free a
    · exact cell_free b
  · intro i hi j hj l a b
    rcases or_self_iff.mp b with b|b <;> rcases a with a|a <;>
      exact (cell_unique hi hj a b).2

theorem stripeFree (v : Input) (p k i : ℕ) (ne : p ≠ k) :
    ∀ l, Stride.stripe (v.cell p) v.n 256 i l →
      ¬access (Stride.stripe (v.cell k) v.n 256 i) l := by
  rintro l ⟨_,hj,a⟩ (r|⟨_,hb,b⟩)
  · exact cell_free a r
  · exact ne (cell_unique hj hb a b).1


end SigabaNeo.Lattices.GPU.Runtime.Ntt

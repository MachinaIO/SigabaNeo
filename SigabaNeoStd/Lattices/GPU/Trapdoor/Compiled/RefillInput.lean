import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionWorkspace
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillParams
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.RefillBarrier

/-!
# Inputs of the eleven-plane decision refinement
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3300000

open PtxSym.Block.Warp
open WorkLayout

open DecisionFirst (Request stable stable_field stable_ext args_stable)

structure Data where
  sum : ℕ
  tail : ℕ
  parts : ℕ → ℕ → ℤ

/-- The word representation may be loaded from the previous decision or
from another implementation of the same workspace interface. The shape is
the one compiled for the base. -/
structure Shape.Input (σ : Shape) (base w : ℕ) (key draw work : Buffer) (k : ℕ)
    (heap : List Alloc) (f : Data) (a : Request) : Prop where
  binary : σ = .binary → Decision.shift base = 0
  width : w ≤ 60
  tiles : 0 < w
  admit : (launch base w key draw work k heap).Admits (σ.kernel base w)
  secret : key.Fits heap (4*KeyLayout.flagIndex w+4)
  proposal : draw.Fits heap (4*drawStatus w+4)
  target : work.Fits heap (4*(sumIndex base w+19)+4)
  separate : draw.slot ≠ work.slot
  round : 1 ≤ k ∧ k ≤ 224
  radius : a.row ≤ 2^35
  current : draw.initialized (σ.machine base w key draw work k heap).init 4 (drawStatus w) a.status
  bound : key.initialized (σ.machine base w key draw work k heap).init 8 (Norm.rowIndex w) a.row
  previous : DecisionFirst.Workspace base w work (σ.machine base w key draw work k heap).init
    f.sum f.tail a
  partials : ∀ j < 11, ∀ i < 4*w,
    available work (σ.machine base w key draw work k heap).init (pitch base w+(4*w*j+i))
      (f.parts j i)
  pad : ∀ j i, 4*w ≤ i → f.parts j i = 0
  small : ∀ j i, |f.parts j i| ≤ 2^108
  acc : f.sum < 2^352
  limit : f.tail < 2^256

/-- The input of the kernel compiled for a base and a width. -/
structure Input (base w : ℕ) (key draw work : Buffer) (k : ℕ) (heap : List Alloc) (f : Data)
    (a : Request) : Prop where
  width : w ≤ 60
  tiles : 0 < w
  admit : (launch base w key draw work k heap).Admits (kernel base w)
  secret : key.Fits heap (4*KeyLayout.flagIndex w+4)
  proposal : draw.Fits heap (4*drawStatus w+4)
  target : work.Fits heap (4*(sumIndex base w+19)+4)
  separate : draw.slot ≠ work.slot
  round : 1 ≤ k ∧ k ≤ 224
  radius : a.row ≤ 2^35
  current : draw.initialized (machine base w key draw work k heap).init 4 (drawStatus w) a.status
  bound : key.initialized (machine base w key draw work k heap).init 8 (Norm.rowIndex w) a.row
  previous : DecisionFirst.Workspace base w work (machine base w key draw work k heap).init
    f.sum f.tail a
  partials : ∀ j < 11, ∀ i < 4*w,
    available work (machine base w key draw work k heap).init (pitch base w+(4*w*j+i))
      (f.parts j i)
  pad : ∀ j i, 4*w ≤ i → f.parts j i = 0
  small : ∀ j i, |f.parts j i| ≤ 2^108
  acc : f.sum < 2^352
  limit : f.tail < 2^256

variable {σ : Shape} {base w : ℕ} {key draw work : Buffer} {k : ℕ} {heap : List Alloc}
    {a : Request} {f : Data} {t : Id} {s : Thread} {M N : Mem} {R : WriteSet} {j x : ℕ}

theorem Input.shaped (h : Input base w key draw work k heap f a) :
    (shapeOf base).Input base w key draw work k heap f a where
  binary e := by
    by_contra ne
    rw [shapeOf,ite_eq_right ne] at e
    cases e
  width := h.width
  tiles := h.tiles
  admit := h.admit
  secret := h.secret
  proposal := h.proposal
  target := h.target
  separate := h.separate
  round := h.round
  radius := h.radius
  current := h.current
  bound := h.bound
  previous := h.previous
  partials := h.partials
  pad := h.pad
  small := h.small
  acc := h.acc
  limit := h.limit

/-- Neither shape declares global variables, so all globals are heap bytes. -/
theorem Shape.heapOnly (σ : Shape) (base w : ℕ) :
    ((σ.kernel base w).vars 0).vars.filter (·.space == .global) = [] := by
  cases σ <;> rfl

theorem Shape.Input.sizes (h : σ.Input base w key draw work k heap f a) :
    pitch base w ≤ 675840 ∧ sumIndex base w ≤ 2713926 ∧ 1 ≤ w ∧ w ≤ 60 :=
  ⟨pitch_le base h.width,sum_le base h.width,h.tiles,h.width⟩

theorem Shape.Input.total (h : σ.Input base w key draw work k heap f a) (j : ℕ) :
    |Reduction.block (f.parts j)| < 2^127 := by
  have e := Reduction.block_bound (B := (2:ℤ)^108) (by decide) (by decide)
    (fun i _ => h.small j i)
  omega

theorem Shape.Input.param (h : σ.Input base w key draw work k heap f a) (t : Id) {i : ℕ}
    (hi : i < 4) :
    let P := σ.machine base w key draw work k heap
    Load (P.env t) stable P.init (.sp .param) 8 (262144*(i+1))
      (u (bufferAt key draw work (coins base w work) i).addr).toNat := by
  have hd : (bufferAt key draw work (coins base w work) i).addr < 2^64 := by
    interval_cases i
    · exact h.secret.ptr h.admit (by omega)
    · exact h.proposal.ptr h.admit (by omega)
    · exact h.target.ptr h.admit (by omega)
    · exact (coinFits h.target).ptr h.admit (by decide)
  exact (σ.readArg base w key draw work k heap t hi hd).transport args_stable (fun _ _ => rfl)

theorem Shape.Input.word (h : σ.Input base w key draw work k heap f a) (t : Id) (i : ℕ)
    (hi : i < 11) :
    let P := σ.machine base w key draw work k heap
    Load (P.env t) stable P.init (.sp .global) 4
      (off (u work.addr) (4*(sumIndex base w+i))).toNat
      (u (Fixed.word f.sum i)).toNat := by
  rw [DecisionFirst.word_nat,off_eq]
  exact Buffer.load h.target h.admit (σ.heapOnly base w) (.inl rfl)
    (by omega) t stable_field (h.previous.sum i hi)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill

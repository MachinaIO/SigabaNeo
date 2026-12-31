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

open DecisionFirst (Request stable stable_field stable_ext args_stable)

structure Data where
  sum : ℕ
  tail : ℕ
  parts : ℕ → ℕ → ℤ

/-- The word representation may be loaded from the previous decision or
from another implementation of the same workspace interface. -/
structure Input (key draw work : Buffer) (k : ℕ) (heap : List Alloc) (f : Data) (a : Request) : Prop where
  admit : (launch key draw work k heap).Admits decision_refill_kernel
  secret : key.Fits heap 43159628
  proposal : draw.Fits heap 1880068
  target : work.Fits heap 5608872
  separate : draw.slot ≠ work.slot
  round : 1 ≤ k ∧ k ≤ 224
  radius : a.row ≤ 2^35
  current : draw.initialized (machine key draw work k heap).init 4 DecisionFirst.drawStatus a.status
  bound : key.initialized (machine key draw work k heap).init 8 DecisionFirst.rowIndex a.row
  previous : DecisionFirst.Workspace work (machine key draw work k heap).init f.sum f.tail a
  partials : ∀ j < 11, ∀ i < 124,
    available work (machine key draw work k heap).init (349184+(124*j+i)) (f.parts j i)
  pad : ∀ j i, 124 ≤ i → f.parts j i = 0
  small : ∀ j i, |f.parts j i| ≤ 2^108
  acc : f.sum < 2^352
  limit : f.tail < 2^256

variable {key draw work : Buffer} {k : ℕ} {heap : List Alloc} {a : Request}
    {f : Data} {t : Id} {s : Thread} {M N : Mem} {R : WriteSet} {j x : ℕ}

theorem Input.total (h : Input key draw work k heap f a) (j : ℕ) :
    |Reduction.block (f.parts j)| < 2^127 := by
  have e := Reduction.block_bound (B := (2:ℤ)^108) (by decide) (by decide)
    (fun i _ => h.small j i)
  omega

theorem Input.param (h : Input key draw work k heap f a) (t : Id) {i : ℕ} (hi : i < 4) :
    let P := machine key draw work k heap
    Load (P.env t) stable P.init (.sp .param) 8 (262144*(i+1))
      (u (bufferAt key draw work (coins work) i).addr).toNat := by
  have hd : (bufferAt key draw work (coins work) i).addr < 2^64 := by
    interval_cases i
    · exact h.secret.ptr h.admit (by decide)
    · exact h.proposal.ptr h.admit (by decide)
    · exact h.target.ptr h.admit (by decide)
    · exact (coinFits h.target).ptr h.admit (by decide)
  exact (readArg key draw work k heap t hi hd).transport args_stable (fun _ _ => rfl)

theorem Input.word (h : Input key draw work k heap f a) (t : Id) (i : ℕ) (hi : i < 11) :
    let P := machine key draw work k heap
    Load (P.env t) stable P.init (.sp .global) 4
      (addPtr work.addr (4*(DecisionFirst.Save.sumIndex+i))).toNat
      (u (Fixed.word f.sum i)).toNat := by
  rw [DecisionFirst.word_nat]
  exact Buffer.load h.target h.admit rfl (.inl rfl)
    (by unfold DecisionFirst.Save.sumIndex; omega) t stable_field (h.previous.sum i hi)


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Refill

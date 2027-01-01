import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteCircuit
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ProposalColumns
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Reply
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Handoff

/-!
# From a successful white draw to the lifted proposal

A `white_kernel` launch leaves (136+w)*8 rows of 128 signed words.
Read in physical order they are the polynomial-major proposal that
`lift_kernel` loads. The two descriptions of the draw buffer
agree on its address and all (136+w)*1024 words. Nothing is assumed about
the values the lift launch reads.

On exhaustion the warp fills the end of the row with zeros. The lift
runs before the host reads the status and needs all of these words.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Entry (Params)
open Overflow (status)
open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile Stream
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

set_option synthInstance.maxSize 2048

variable {b w : ℕ} {p : Params} {pub : Public w} {t : Secret w} {x : Generated.Coordinates w}
  {src dst : Buffer} {heap : List Alloc}

open Finish (proposalWord proposalWord_at)

def Words {w : ℕ} (b : Buffer) (m : Mem) (x : Generated.Coordinates w) : Prop :=
  ∀ i < (136+w)*1024, b.initialized m 8 i ((proposalWord x i % 2^64).toNat)

/-- Put the warp outputs in the linear order of the lift launch. -/
theorem words {m : Mem} {x : Generated.Coordinates p.width} (h : Rows p m x) :
    Words p.draw m x := by
  intro i hi
  let n : Fin ((136+p.width)*1024) := ⟨i,hi⟩
  have order : whiteOrder p.width ((Gates.whiteIndex p.width n).1,(Gates.whiteIndex p.width n).2) =
      outputOrder p.width n := by
    rw [Prod.mk.eta,← Gates.whiteIndex_eq,Equiv.apply_symm_apply]
  have index : (Gates.whiteIndex p.width n).1.val*128+(Gates.whiteIndex p.width n).2.val = i := by
    simp only [Gates.whiteIndex,finProdFinEquiv_symm_apply,Fin.coe_divNat,Fin.coe_modNat,n]
    omega
  have row := h (Gates.whiteIndex p.width n).1 (Gates.whiteIndex p.width n).2
  rw [order,index] at row
  rw [show i = n.val from rfl,proposalWord_at]
  exact row

/-- The lift grid consumes the words of the draw even after exhaustion. -/
theorem lifted {buf : Buffer} {m : Mem} (r : Words buf m x)
    (h : Lift.Grid.Placement b w src dst heap)
    (same : buf.Feeds m src (Lift.Grid.machine b w src dst heap).init 8 ((136+w)*1024) 0 0) :
    ∃ y, Result (Lift.Grid.machine b w src dst heap) y ∧
      ImageProduct.Lifted b w dst y.mem x :=
  ImageProduct.lifted (f := proposalWord x)
    ⟨h,fun i hi => same.atZero hi (r i hi)⟩ (proposalWord_at x)

/-- The status is the one written by the atomic maximum, including
when the actual words of one or more warps ran short. -/
theorem lift (gen : Generated b pub t) {f : Tape} (h : Ready p f)
    (hb : p.base = b) (hw : p.width = w) :
    ∃ W : WriteSet, (∀ l, W l → writable p l) ∧
      Maximum.Executes (Entry.machine p) W (fun z =>
        ∃ x : Generated.Coordinates w, (∀ i, |(x i : ℝ)| ≤ 8*S b) ∧ Words p.draw z.mem x ∧
        ((status p).Has z.mem 0 ∧ Run.white gen (tapes b w f) = some x ∨
         (status p).Has z.mem 1 ∧ Run.white gen (tapes b w f) = none) ∧
        ∀ (src dst : Buffer) (next : List Alloc), Lift.Grid.Placement b w src dst next →
          p.draw.Feeds z.mem src (Lift.Grid.machine b w src dst next).init 8 ((136+w)*1024) 0 0 →
          ∃ y, Result (Lift.Grid.machine b w src dst next) y ∧ ImageProduct.Lifted b w dst y.mem x) := by
  obtain ⟨radix,width,coins,draw,blocks,heap⟩ := p
  dsimp only at hb hw
  subst radix width
  obtain ⟨W,sub,run⟩ := answer gen h
  refine ⟨W,sub,run.map ?_⟩
  rintro z ⟨x,hx,data,flag⟩
  refine ⟨x,hx,words data,flag,fun _ _ _ ready same => ?_⟩
  exact lifted (words data) ready same

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteCircuit
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Products
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Reply
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Handoff

/-!
# From a successful white draw to the lifted proposal

A `white_kernel` launch leaves 1336 rows of 128 signed words.
Read in physical order they are the polynomial-major proposal that
`lift_kernel` loads. The two descriptions of the draw buffer
agree on its address and all 171008 words. Nothing is assumed about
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

variable {p : Params} {pub : Public 31} {t : Secret 31} {x : Generated.Coordinates 31}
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

/-- Both residue planes after the lift launch, indexed in the order
of the input rows of the forward transforms. -/
def Lifted (dst : Buffer) (m : Mem) (x : Generated.Coordinates 31) : Prop :=
  ∀ (j : Fin 136 ⊕ Fin 31) (k : Fin 1024),
    dst.initialized m 4 (Finish.offset j k).val
      (Lifting.storedLow 2 2013265921 x (Fintype.equivFin _ (j,k)) : ZMod 2013265921).val ∧
    dst.initialized m 4 ((Finish.offset j k).val+349184)
      (Lifting.storedLow 2 1811939329 x (Fintype.equivFin _ (j,k)) : ZMod 1811939329).val

/-- The lift grid consumes the words of the draw even after exhaustion. -/
theorem lifted (bound : ∀ i, |(x i : ℝ)| ≤ 8*S 2)
    {buf : Buffer} {m : Mem} (r : Words buf m x) (h : Lift.Placement src dst heap)
    (same : buf.Feeds m src ((Lift.launch src dst heap).init lift_kernel) 8 171008 0 0) :
    ∃ y, Result ((Lift.launch src dst heap).prog lift_kernel) y ∧ Lifted dst y.mem x := by
  obtain ⟨d,dec,y,run,out⟩ := Lift.components (w := 31) (v := x) rfl
    ⟨h,fun i hi => same.atZero hi (r i hi)⟩
    (proposalWord_at x)
  rw [lift_ptx_decoded,Option.some.injEq] at dec
  subst d
  refine ⟨y,run,fun j k => ?_⟩
  have result := out (Finish.offset j k)
  have hk : Lifting.components 2 = 1 := by decide
  have small := Lifting.proposal_bound (b := 2) bound (Fintype.equivFin _ (j,k))
  simp only [Finish.atOffset,Lifting.storedLow,hk,↓reduceIte,Int.toNat_natCast,
    Int.cast_natCast] at result ⊢
  rw [ZMod.val_natCast_of_lt (Lifting.kept_residue hk small (by decide) (by decide)).2,
    ZMod.val_natCast_of_lt (Lifting.kept_residue hk small (by decide) (by decide)).2]
  exact result

/-- The status is the one written by the atomic maximum, including
when the actual words of one or more warps ran short. -/
theorem lift (gen : Generated 2 pub t) {f : Tape} (h : Ready p f)
    (hb : p.base = 2) (hw : p.width = 31) :
    ∃ W : WriteSet, (∀ l, W l → writable p l) ∧
      Maximum.Executes (Entry.machine p) W (fun z =>
        ∃ x : Generated.Coordinates 31, (∀ i, |(x i : ℝ)| ≤ 8*S 2) ∧ Words p.draw z.mem x ∧
        ((status p).Has z.mem 0 ∧ Run.white gen (tapes 2 31 f) = some x ∨
         (status p).Has z.mem 1 ∧ Run.white gen (tapes 2 31 f) = none) ∧
        ∀ (src dst : Buffer) (next : List Alloc), Lift.Placement src dst next →
          p.draw.Feeds z.mem src ((Lift.launch src dst next).init lift_kernel) 8 171008 0 0 →
          ∃ y, Result ((Lift.launch src dst next).prog lift_kernel) y ∧ Lifted dst y.mem x) := by
  obtain ⟨b,w,coins,draw,blocks,heap⟩ := p
  dsimp only at hb hw
  subst hb hw
  obtain ⟨W,sub,run⟩ := answer gen h
  refine ⟨W,sub,run.map ?_⟩
  rintro z ⟨x,hx,data,flag⟩
  refine ⟨x,hx,words data,flag,fun _ _ _ ready same => ?_⟩
  exact lifted hx (words data) ready same

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

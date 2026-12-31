import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVSquare
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SplitFrame
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SplitSlot
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.AdvanceBoot

/-!
# Reading the two interleaved components of the image product
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open WorkLayout Recovery
open NormV (Id Group launch reads save args_read)

abbrev machine (base w : ℕ) (draw work : Buffer) (heap : List Alloc) :=
  (launch w draw work heap).prog (kernel base w)

/-- The residue pair returned for each of the two components. -/
structure Data where
  low : NormV.Data
  high : NormV.Data

def Data.part (d : Data) (j : ℕ) := if j = 0 then d.low else d.high
def Data.image (d : Data) (base i : ℕ) :=
  d.low.image i + d.high.image i * 2 ^ Decision.shift base

def atBlock (d : NormV.Data) (w c : ℕ) : Values :=
  fun i => d.image (c%(4*w)*256+i)

def Data.terms (d : Data) (w j : ℕ) : Terms := fun c i =>
  let x := atBlock d.low w c i
  let y := atBlock d.high w c i
  if j = 0 then x*x else if j = 1 then 2*x*y else y*y

structure Input (base w : ℕ) (draw work : Buffer) (heap : List Alloc) (d : Data) : Prop where
  width : w ≤ 60
  admit : (launch w draw work heap).Admits (kernel base w)
  proposal : draw.Fits heap (16*(imageIndex w+w*1024))
  target : work.Fits heap (16*(pitch base w+12*w))
  aligned : draw.addr%16 = 0
  apart : draw.slot ≠ work.slot
  pair : ∀ i < w*1024, ∀ j < 2,
    let k := Lift.Grid.Split.slot i j
    let r := d.part j
    work.initialized (machine base w draw work heap).init 4 (k+2*pitch base w) (r.main i).val ∧
    work.initialized (machine base w draw work heap).init 4 (k+3*pitch base w) (r.aux i).val

variable {base w : ℕ} {draw work : Buffer} {heap : List Alloc} {d : Data}

theorem paramWork (h : Input base w draw work heap d) (t : Id w) :
    Param (4*w) 1 (kernel base w) [draw.addr,work.addr] heap t argsOnly 524288 work.addr :=
  arg1 (a := work) (n₁ := "_ZN6sigaba4mp1213norm_v_kernelEPNS0_8ProposalEPNS0_4WorkE_param_0")
    (n₂ := "_ZN6sigaba4mp1213norm_v_kernelEPNS0_8ProposalEPNS0_4WorkE_param_1") (rest := [array]) t
    (h.target.ptr h.admit (by have := proposal_le base w; omega)) (fun _ _ => trivial) rfl rfl

def loadedAt (base w : ℕ) (draw work : Buffer) (d : NormV.Data) (t : Id w) (p : UInt64) :=
  let P := machine base w draw work heap
  Load (P.env t) (reads base w draw work) P.init (.sp .global) 4 p.toNat (u (d.main (index t)).val).toNat ∧
  Load (P.env t) (reads base w draw work) P.init (.sp .global) 4 (off p (4*pitch base w)).toNat
    (u (d.aux (index t)).val).toNat

theorem loads (h : Input base w draw work heap d) (t : Id w) {j : ℕ} (hj : j < 2) :
    loadedAt (heap := heap) base w draw work (d.part j) t
      (Digits.Advance.src base w work (u (Lift.Grid.Split.slot (index t) j))) := by
  have hb := WorkLayout.index_lt t
  have hl : Lift.Grid.Split.slot (index t) j < pitch base w := by
    have := planes_le base w
    unfold Lift.Grid.Split.slot
    omega
  have hr (i : ℕ) (hi : i < 4*pitch base w) (l : Loc) (e : work.field 4 i l) :
      reads base w draw work l := ⟨source_main hi _ e,Buffer.disjoint h.apart.symm e⟩
  obtain ⟨m,n⟩ := h.pair _ hb j hj
  have x := Buffer.load h.target h.admit rfl (.inl rfl) (by omega) t (hr _ (by omega)) m
  have y := Buffer.load h.target h.admit rfl (.inl rfl) (by omega) t (hr _ (by omega)) n
  obtain ⟨pa,pb⟩ := Digits.Advance.src_offsets (hl.trans_le (pitch_le base h.width)) base w work
  rw [pa] at x
  rw [pb] at y
  unfold loadedAt
  dsimp only
  rw [toNat_ofNat_lt ((ZMod.val_lt _).trans (by decide)),
    toNat_ofNat_lt ((ZMod.val_lt _).trans (by decide))]
  exact ⟨x,y⟩

theorem bound (a : NormV.Data) (i : ℕ) : |a.image i| < 2^63 :=
  lt_trans (recover_range (ZMod.val_lt (a.main i)) (a.aux i).val).2 (by decide)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split

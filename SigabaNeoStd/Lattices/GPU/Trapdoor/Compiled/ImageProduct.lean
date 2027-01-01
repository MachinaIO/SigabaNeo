import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ProposalImageColumns
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVInner

/-!
# From the two inverse transforms to the proposal norm grid

Each physical cell of the inverse transforms supplies one or two pairs of
residues. The selected norm grid takes those pairs from the work buffer.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.ImageProduct
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile Transform
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

noncomputable section

open Compiled.Sum WorkLayout

variable {b w : ℕ} {lo hi draw work : Buffer} {M : Mem} {heap : List Alloc}
  {t : Secret w} {p : Generated.Coordinates w}

/-- The canonical residues of one transformed component. -/
def residues (b j : ℕ) (t : Secret w) (p : Generated.Coordinates w) : NormV.Data :=
  { main := fun i => if h : i < w*1024 then
      ((imageLimb mainTable t (part b 2013265921 j p)
        (Gates.cellOrder w ⟨i,h⟩) : ℕ) : ZMod 2013265921) else 0
    aux := fun i => if h : i < w*1024 then
      ((imageLimb auxTable t (part b 1811939329 j p)
        (Gates.cellOrder w ⟨i,h⟩) : ℕ) : ZMod 1811939329) else 0 }

theorem main_val (j : ℕ) (i : Fin (w*1024)) : ((residues b j t p).main i.val).val =
    imageLimb mainTable t (part b 2013265921 j p) (Gates.cellOrder w i) := by
  simp only [residues,dite_eq_left i.isLt]
  exact ZMod.val_cast_of_lt (ProposalImage.limb_lt _ t _ _)

theorem aux_val (j : ℕ) (i : Fin (w*1024)) : ((residues b j t p).aux i.val).val =
    imageLimb auxTable t (part b 1811939329 j p) (Gates.cellOrder w i) := by
  simp only [residues,dite_eq_left i.isLt]
  exact ZMod.val_cast_of_lt (ProposalImage.limb_lt _ t _ _)

theorem products (b : ℕ) (t : Secret w) (p : Generated.Coordinates w) :
    NormV.Products b ⟨residues b 0 t p,residues b 1 t p⟩ t p := by
  intro i
  constructor
  · change (residues b 0 t p).image i.val = _
    rw [NormV.Data.image,main_val 0 i,aux_val 0 i,part_zero,part_zero,← firstImage_eq]
    rfl
  · intro hc
    change (residues b 1 t p).image i.val = _
    rw [NormV.Data.image,main_val 1 i,aux_val 1 i,part_one,part_one,← secondImage_eq,
      secondImage,ite_eq_right hc]

theorem norm (out : ProposalImage.Images b lo hi M t p) (hw : w ≤ 60)
    (admit : (NormV.launch w draw work heap).Admits (NormV.selected b w))
    (proposal : draw.Fits heap (16*(imageIndex w+w*1024)))
    (target : work.Fits heap (16*(pitch b w+4*w*DecisionFirst.count b)))
    (aligned : draw.addr%16 = 0)
    (apart : draw.slot ≠ work.slot)
    (feedLo : lo.Feeds M work (NormV.run b w draw work heap).init 4
      (w*Lifting.components b*1024) 0 (2*pitch b w))
    (feedHi : hi.Feeds M work (NormV.run b w draw work heap).init 4
      (w*Lifting.components b*1024) 0 (3*pitch b w)) :
    ∃ d, NormV.Ready b w draw work heap d ∧ NormV.Products b d t p := by
  have cell (i : Fin (w*1024)) (j : ℕ) (hj : j < Lifting.components b) :
      let k := ProposalImage.slot (Lifting.components b) i j
      work.initialized (NormV.run b w draw work heap).init 4 (k+2*pitch b w)
        ((residues b j t p).main i.val).val ∧
      work.initialized (NormV.run b w draw work heap).init 4 (k+3*pitch b w)
        ((residues b j t p).aux i.val).val := by
    let k := ProposalImage.slot (Lifting.components b) i j
    have lt : k < w*Lifting.components b*1024 := by
      have a : i.val/1024+1 ≤ w := by omega
      have l := Nat.mul_le_mul_right (Lifting.components b) a
      rw [Nat.succ_mul] at l
      unfold k ProposalImage.slot
      omega
    dsimp only
    rw [main_val j i,aux_val j i,Nat.add_comm _ (2*pitch b w),Nat.add_comm _ (3*pitch b w)]
    exact ⟨feedLo.read lt (by rw [Nat.zero_add]; exact (out i j hj).1),
      feedHi.read lt (by rw [Nat.zero_add]; exact (out i j hj).2)⟩
  refine ⟨_,?_,products b t p⟩
  unfold NormV.Ready
  unfold NormV.run NormV.selected at cell
  unfold NormV.selected at admit
  by_cases hc : Lifting.components b = 1
  · rw [ite_eq_left hc] at admit cell ⊢
    rw [DecisionFirst.count,hc,show (2*1-1 : ℕ) = 1 by rfl,Nat.mul_one] at target
    refine ⟨hw,admit,proposal,target,aligned,apart,fun i hi => ?_⟩
    have q := cell ⟨i,hi⟩ 0 (components_pos b)
    have eq : ProposalImage.slot (w := w) (Lifting.components b) ⟨i,hi⟩ 0 = i := by
      simp only [ProposalImage.slot,hc,Nat.mul_one,Nat.add_zero]
      omega
    rwa [eq] at q
  · rw [ite_eq_right hc] at admit cell ⊢
    have two : Lifting.components b = 2 := by
      have := components_le b
      have := components_pos b
      omega
    rw [DecisionFirst.count,two,show 4*w*(2*2-1) = 12*w by omega] at target
    refine ⟨hw,admit,proposal,target,aligned,apart,fun i hi j hj => ?_⟩
    have q := cell ⟨i,hi⟩ j (by omega)
    have eq : ProposalImage.slot (w := w) (Lifting.components b) ⟨i,hi⟩ j = Lift.Grid.Split.slot i j := by
      simp only [ProposalImage.slot,two,Lift.Grid.Split.slot]
      ring
    rw [eq] at q
    obtain rfl|rfl : j = 0 ∨ j = 1 := by omega
    · exact q
    · exact q

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.ImageProduct

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormGram
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttRows
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Handoff

/-!
# The transforms around the norm launch of the Gram table

The inverse grid restores the primary limb of the Gram table from its
spectrum, and its destination is the coefficient region read by the norm
launch. After that launch the same region holds the auxiliary residues,
which the forward grid transforms over the auxiliary prime.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.GramTransforms
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile
open Transform

noncomputable section

variable {w : ℕ}

/-- The matrix is passed to the NTT grid as a batch of rows. -/
private def row (j k : Fin w) : Fin (w*w) := finProdFinEquiv (j,k)

private def left (c : Fin (w*w)) : Fin w := (finProdFinEquiv.symm c).1

private def right (c : Fin (w*w)) : Fin w := (finProdFinEquiv.symm c).2

private theorem left_row (j k : Fin w) : left (row j k) = j := by simp [left,row]

private theorem right_row (j k : Fin w) : right (row j k) = k := by simp [right,row]

private theorem place (j k : Fin w) (s : Fin 1024) :
    (row j k).val*1024+s.val = Identity.position j k s := by
  rw [← Identity.slot_val]
  change (row j k).val*1024+s.val = s.val+1024*(row j k).val
  omega

private theorem place_rev (c : Fin (w*w)) (s : Fin 1024) :
    Identity.position (left c) (right c) s = c.val*1024+s.val := by
  rw [← place]
  have he : row (left c) (right c) = c := finProdFinEquiv.apply_symm_apply c
  rw [he]

/-- The primary coefficients in the order of the norm launch. -/
private def coefficients (t : Secret w) : Sum.Norm.Data :=
  Identity.flat (fun j k s => (primary t j k).coeffs s)

private theorem coefficients_position (t : Secret w) (j k : Fin w) (s : Fin 1024) :
    coefficients t (Identity.position j k s) = (primary t j k).coeffs s :=
  Identity.flat_position (fun j k s => (primary t j k).coeffs s) j k s

/-- The inverse grid on the spectrum of the Gram table restores its
primary limb. Whenever the destination is seen by the norm launch as its
coefficient region, that launch has the input of the primary limb. The
remaining hypotheses of the continuation concern only the layout of the
norm launch and its cleared maximum. -/
theorem primary (pos : 0 < w) (hw : w ≤ 60) {t : Secret w} {gram : Buffer} {M : Mem}
    (h : ∀ j k : Fin w, ∀ s : Fin 1024,
      gram.initialized M 4 (Identity.position j k s) (gramSlot t j k s).val)
    (inv : Ntt.Batch (w*w)) (ready : inv.Ready false mainTable)
    (feeds : gram.Feeds M inv.ports.src (inv.start false) 4 (w*w*1024) 0 0) :
    ∃ z, Result (Ntt.machine (w*w) 1 inv.packed inv.heap false) z ∧
      (∀ (key : Buffer) (heap : List Alloc),
        (Sum.Norm.launch w key heap).Admits (Sum.Norm.kernel w) →
        key.Fits heap (4*KeyLayout.flagIndex w+4) →
        key.initialized (Sum.Norm.machine w key heap).init 8 (Sum.Norm.rowIndex w) 0 →
        inv.ports.dst.Feeds z.mem key (Sum.Norm.machine w key heap).init
          4 (w*w*1024) 0 (KeyLayout.gramHi w) →
        ∃ f, Sum.Norm.Input w key heap f ∧ Sum.Norm.fromPrimary f t) ∧
      (∀ l, (∀ c : Fin (w*w), ¬Ntt.shared c.val l ∧ ¬Ntt.rowBytes inv.ports.dst c.val l) →
        z.mem l = inv.start false l) := by
  obtain ⟨z,done,out,frame⟩ := Ntt.Batch.inverse ready
    (fun c => gramSlot t (left c) (right c)) fun c s => by
      have e := h (left c) (right c) s
      have idx := place_rev c s
      rw [idx] at e
      exact feeds.atZero (by have := c.isLt; have := s.isLt; omega) e
  refine ⟨z,done,fun key heap admit target initial next =>
    ⟨coefficients t,⟨pos,hw,admit,target,initial,fun i hi => ?_⟩,coefficients_position t⟩,frame⟩
  obtain ⟨j,k,s,rfl⟩ := Identity.all_positions i hi
  have e := out (row j k) s
  rw [left_row,right_row,place] at e
  rw [coefficients_position]
  exact next.read hi (by rw [Nat.zero_add]; exact e)

/-- The forward grid over the auxiliary prime on the coefficient region
left by the norm launch stores the transform of every auxiliary
polynomial in the order of the Gram table. -/
theorem auxiliary {key : Buffer} {M : Mem}
    (a : Fin w × Fin w → Negacyclic (ZMod 1811939329) 1024)
    (h : ∀ j k : Fin w, ∀ s : Fin 1024,
      key.initialized M 4 ((KeyLayout.gramHi w)+Identity.position j k s) ((a (j,k)).coeffs s).val)
    (fwd : Ntt.Batch (w*w)) (ready : fwd.Ready true auxTable)
    (feeds : key.Feeds M fwd.ports.src (fwd.start true) 4 (w*w*1024) (KeyLayout.gramHi w) 0) :
    ∃ z, Result (Ntt.machine (w*w) 1 fwd.packed fwd.heap true) z ∧
      (∀ j k : Fin w, ∀ s : Fin 1024,
        fwd.ports.dst.initialized z.mem 4 (Identity.position j k s)
          (auxTable.transform (a (j,k)) s).val) ∧
      (∀ l, (∀ c : Fin (w*w), ¬Ntt.shared c.val l ∧ ¬Ntt.rowBytes fwd.ports.dst c.val l) →
        z.mem l = fwd.start true l) := by
  obtain ⟨z,done,out,frame⟩ := Ntt.Batch.forward ready
    (fun c => a (left c,right c)) fun c s => by
      have e := h (left c) (right c) s
      have idx := place_rev c s
      rw [idx] at e
      exact feeds.tail (by have := c.isLt; have := s.isLt; omega) e
  refine ⟨z,done,fun j k s => ?_,frame⟩
  have e := out (row j k) s
  rwa [left_row,right_row,place] at e

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.GramTransforms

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

/-- The row of a Gram entry in a launch over all `31*31` polynomials. -/
private def row (j k : Fin 31) : Fin (31*31) :=
  ⟨j.val*31+k.val,by have := j.isLt; have := k.isLt; omega⟩

private def left (c : Fin (31*31)) : Fin 31 := ⟨c.val/31,by have := c.isLt; omega⟩

private def right (c : Fin (31*31)) : Fin 31 := ⟨c.val%31,by omega⟩

private theorem left_row (j k : Fin 31) : left (row j k) = j :=
  Fin.ext (by have := k.isLt; simp only [left,row]; omega)

private theorem right_row (j k : Fin 31) : right (row j k) = k :=
  Fin.ext (by have := k.isLt; simp only [right,row]; omega)

private theorem place (j k : Fin 31) (s : Fin 1024) :
    (row j k).val*1024+s.val = Identity.position j k s := by
  simp only [row,Identity.position]
  omega

private theorem place_lt (j k : Fin 31) (s : Fin 1024) :
    Identity.position j k s < 31*31*1024 := by
  have := j.isLt
  have := k.isLt
  have := s.isLt
  simp only [Identity.position]
  omega

/-- The primary coefficients in the order of the norm launch. -/
private def coefficients (t : Secret 31) : Sum.Norm.Data := fun i =>
  if h : i < 31*31*1024 then
    (primary t ⟨i/1024/31,by omega⟩ ⟨i/1024%31,by omega⟩).coeffs ⟨i%1024,by omega⟩
  else 0

private theorem coefficients_position (t : Secret 31) (j k : Fin 31) (s : Fin 1024) :
    coefficients t (Identity.position j k s) = (primary t j k).coeffs s := by
  have hj := j.isLt
  have hk := k.isLt
  have hs := s.isLt
  have ej : (⟨Identity.position j k s/1024/31,by
      have := place_lt j k s; omega⟩ : Fin 31) = j :=
    Fin.ext (by simp only [Identity.position]; omega)
  have ek : (⟨Identity.position j k s/1024%31,by omega⟩ : Fin 31) = k :=
    Fin.ext (by simp only [Identity.position]; omega)
  have es : (⟨Identity.position j k s%1024,by omega⟩ : Fin 1024) = s :=
    Fin.ext (by simp only [Identity.position]; omega)
  rw [coefficients,dite_eq_left (place_lt j k s),ej,ek,es]

/-- The inverse grid on the spectrum of the Gram table restores its
primary limb. Whenever the destination is seen by the norm launch as its
coefficient region, that launch has the input of the primary limb. The
remaining hypotheses of the continuation concern only the layout of the
norm launch and its cleared maximum. -/
theorem primary {t : Secret 31} {gram : Buffer} {M : Mem}
    (h : ∀ j k : Fin 31, ∀ s : Fin 1024,
      gram.initialized M 4 (Identity.position j k s) (gramSlot t j k s).val)
    (inv : Ntt.Batch (31*31)) (ready : inv.Ready false mainTable)
    (feeds : gram.Feeds M inv.ports.src (inv.start false) 4 (31*31*1024) 0 0) :
    ∃ z, Result (Ntt.machine (31*31) 1 inv.packed inv.heap false) z ∧
      (∀ (key : Buffer) (heap : List Alloc),
        (Sum.Norm.launch key heap).Admits norm_kernel →
        key.Fits heap 43159628 →
        key.initialized (Sum.Norm.machine key heap).init 8 5394952 0 →
        inv.ports.dst.Feeds z.mem key (Sum.Norm.machine key heap).init
          4 (31*31*1024) 0 9805840 →
        ∃ f, Sum.Norm.Input key heap f ∧ Sum.Norm.fromPrimary f t) ∧
      (∀ l, (∀ c : Fin (31*31), ¬Ntt.shared c.val l ∧ ¬Ntt.rowBytes inv.ports.dst c.val l) →
        z.mem l = inv.start false l) := by
  obtain ⟨z,done,out,frame⟩ := Ntt.Batch.inverse ready
    (fun c => gramSlot t (left c) (right c)) fun c s => by
      have e := h (left c) (right c) s
      have idx : Identity.position (left c) (right c) s = c.val*1024+s.val := by
        simp only [Identity.position,left,right]
        omega
      rw [idx] at e
      exact feeds.atZero (by have := c.isLt; have := s.isLt; omega) e
  refine ⟨z,done,fun key heap admit target initial next =>
    ⟨coefficients t,⟨admit,target,initial,fun i hi => ?_⟩,coefficients_position t⟩,frame⟩
  let j : Fin 31 := ⟨i/1024/31,by omega⟩
  let k : Fin 31 := ⟨i/1024%31,by omega⟩
  let s : Fin 1024 := ⟨i%1024,by omega⟩
  have idx : (row j k).val*1024+s.val = i := by
    simp only [row,j,k,s]
    omega
  have e := out (row j k) s
  rw [left_row,right_row,idx] at e
  have v : (coefficients t i).val = ((mainTable.restore (gramSlot t j k)).coeffs s).val := by
    rw [coefficients,dite_eq_left hi]
    rfl
  rw [v]
  exact next.read hi (by rw [Nat.zero_add]; exact e)

/-- The forward grid over the auxiliary prime on the coefficient region
left by the norm launch stores the transform of every auxiliary
polynomial in the order of the Gram table. -/
theorem auxiliary {key : Buffer} {M : Mem}
    (a : Fin 31 × Fin 31 → Negacyclic (ZMod 1811939329) 1024)
    (h : ∀ j k : Fin 31, ∀ s : Fin 1024,
      key.initialized M 4 (9805840+Identity.position j k s) ((a (j,k)).coeffs s).val)
    (fwd : Ntt.Batch (31*31)) (ready : fwd.Ready true auxTable)
    (feeds : key.Feeds M fwd.ports.src (fwd.start true) 4 (31*31*1024) 9805840 0) :
    ∃ z, Result (Ntt.machine (31*31) 1 fwd.packed fwd.heap true) z ∧
      (∀ j k : Fin 31, ∀ s : Fin 1024,
        fwd.ports.dst.initialized z.mem 4 (Identity.position j k s)
          (auxTable.transform (a (j,k)) s).val) ∧
      (∀ l, (∀ c : Fin (31*31), ¬Ntt.shared c.val l ∧ ¬Ntt.rowBytes fwd.ports.dst c.val l) →
        z.mem l = fwd.start true l) := by
  obtain ⟨z,done,out,frame⟩ := Ntt.Batch.forward ready
    (fun c => a (left c,right c)) fun c s => by
      have e := h (left c) (right c) s
      have idx : Identity.position (left c) (right c) s = c.val*1024+s.val := by
        simp only [Identity.position,left,right]
        omega
      rw [idx] at e
      exact feeds.tail (by have := c.isLt; have := s.isLt; omega) e
  refine ⟨z,done,fun j k s => ?_,frame⟩
  have e := out (row j k) s
  rwa [left_row,right_row,place] at e

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.GramTransforms

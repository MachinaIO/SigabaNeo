import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Norm
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Gram

/-!
# Interpreting the atomic maximum in coefficient order
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

open Recovery KeyLayout

variable {w : ℕ}

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix
open Transform

noncomputable section

variable {t : Secret w} {key : Buffer} {f : Data}

def fromPrimary (f : Data) (t : Secret w) :=
  ∀ j k : Fin w, ∀ s : Fin 1024, f (Identity.position j k s) = (primary t j k).coeffs s

private theorem rectangular (m n : ℕ) (g : ℕ → ℕ) :
    ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range n, g (i*n+j) =
      ∑ k ∈ Finset.range (m*n), g k := by
  rw [← Fin.sum_univ_eq_sum_range g (m*n),← Equiv.sum_comp finProdFinEquiv
    (fun k : Fin (m*n) => g k.val),Fintype.sum_prod_type,← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun j _ => by
    rw [finProdFinEquiv_apply_val,Nat.mul_comm,Nat.add_comm]

theorem rows (h : fromPrimary f t) (c : Group w) :
    total (w := w) f c = normWord t ⟨c.val,by simpa using c.isLt⟩ := by
  let g (k : ℕ) := (centered (f (c.val*(w*1024)+k)).val).natAbs
  change ∑ i ∈ Finset.range 256, ∑ j ∈ Finset.range (4*w), g (j*256+i) = _
  rw [Finset.sum_comm,rectangular (4*w) 256 g,
    show ((4*w)*256 : ℕ) = w*1024 by omega,← rectangular w 1024 g,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have idx : c.val*(w*1024)+(i.val*1024+j.val) = Identity.position (w := w) ⟨c.val,by simpa using c.isLt⟩ i j := by
    change c.val*(w*1024)+(i.val*1024+j.val) = j.val+1024*(c.val*w+i.val)
    rw [← Nat.mul_assoc]
    omega
  unfold g
  rw [idx,h,signed,Negacyclic.coeffs_ofCoeffs]

theorem exact_limit (h : fromPrimary f t) :
    limit w f = Finset.univ.sup (normWord t) := by
  unfold limit
  apply le_antisymm
  · refine Finset.sup_le fun c _ => ?_
    rw [rows h]
    exact Finset.le_sup (f := normWord t) (Finset.mem_univ _)
  · refine Finset.sup_le fun j _ => ?_
    let c : Group w := ⟨j.val,by simp⟩
    have eq : total f c = normWord t j := rows h c
    exact eq ▸ Finset.le_sup (f := total (w := w) f) (Finset.mem_univ c)

theorem below (hp : fromPrimary f t)
    (ht : ∀ j i l, |(t j i).coeffs l| ≤ (2:ℤ)) : limit w f < threshold w := by
  rw [exact_limit hp]
  refine lt_of_le_of_lt (normWord_spec ht).2 ?_
  unfold threshold
  omega

theorem visited (key : Buffer) {i : ℕ} (hi : i < w*w*1024) (l : Loc)
    (a : key.field 4 (gramHi w+i) l) : modified (payload (w := w) key) l := by
  obtain ⟨j,k,s,rfl⟩ := Identity.all_positions i hi
  let t : Id w := (⟨j.val,by simp⟩,⟨s.val%256,by omega⟩)
  let step := k.val*4+s.val/256
  have eq : pos w t.1.val t.2.val step = Identity.position j k s := by
    change j.val*(w*1024)+((k.val*4+s.val/256)*256+s.val%256) =
      s.val+1024*(j.val*w+k.val)
    rw [← Nat.mul_assoc]
    omega
  refine ⟨t.1,.inl ⟨t,rfl,step,by unfold step; have := k.isLt; omega,?_⟩⟩
  rwa [fields,eq]

theorem status (key : Buffer) (l : Loc) (a : key.field 4 (flagIndex w) l) : ¬writes w key l := by
  have := sizes w
  obtain ⟨u,hu,rfl⟩ := a
  rintro (⟨_,⟨t,_,j,hj,v,hv,eq⟩|area⟩|word)
  · have := pos_lt t hj
    have := (Loc.heap.inj eq).2
    omega
  · exact no_heap area rfl
  · obtain ⟨_,_,eq⟩ := (Buffer.maximum_owns _).mp word
    have := (Loc.heap.inj eq).2
    omega

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

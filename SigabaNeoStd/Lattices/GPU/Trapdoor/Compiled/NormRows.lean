import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Norm
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Gram

/-!
# Interpreting the atomic maximum in coefficient order
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 420000

open Recovery

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile _root_.Matrix
open Transform

noncomputable section

variable {w : ℕ} {t : Secret w} {key : Buffer} {f : Data}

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

theorem rows (h : fromPrimary f t) (hw : w = 31) (c : Group) :
    total f c = normWord t ⟨c.val,by omega⟩ := by
  subst w
  let g (k : ℕ) := (centered (f (c.val*31744+k)).val).natAbs
  change ∑ i ∈ Finset.range 256, ∑ j ∈ Finset.range 124, g (j*256+i) = _
  rw [Finset.sum_comm,rectangular 124 256 g,
    show (124*256 : ℕ) = 31*1024 from rfl,← rectangular 31 1024 g,
    ← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Fin.sum_univ_eq_sum_range]
  refine Finset.sum_congr rfl fun j _ => ?_
  have idx : c.val*31744+(i.val*1024+j.val) = Identity.position (w := 31) c i j := by
    unfold Identity.position
    omega
  unfold g
  rw [idx,h,signed,Negacyclic.coeffs_ofCoeffs]

theorem exact_limit (h : fromPrimary f t) (hw : w = 31) :
    limit f = Finset.univ.sup (normWord t) := by
  subst w
  have eq : total f = normWord t := funext (rows h rfl)
  rw [limit,eq]

theorem below (hp : fromPrimary f t) (hw : w = 31)
    (ht : ∀ j i l, |(t j i).coeffs l| ≤ (2:ℤ)) : limit f < 17683185666 := by
  rw [exact_limit hp hw]
  refine lt_of_le_of_lt (normWord_spec ht).2 ?_
  omega

theorem visited (key : Buffer) {i : ℕ} (hi : i < 984064) (l : Loc)
    (a : key.field 4 (9805840+i) l) : modified (payload key) l := by
  let t : Id := (⟨i/31744,by omega⟩,⟨i%256,by omega⟩)
  have eq : pos t.1.val t.2.val (i%31744/256) = i := by
    unfold pos t
    dsimp only
    omega
  refine ⟨t.1,.inl ⟨t,rfl,i%31744/256,by omega,?_⟩⟩
  rwa [fields,eq]

theorem status (key : Buffer) (l : Loc) (a : key.field 4 10789906 l) : ¬writes key l := by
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

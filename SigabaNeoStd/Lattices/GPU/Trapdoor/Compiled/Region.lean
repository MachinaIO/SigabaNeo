import SigabaNeoStd.GPU.PTX.Block.Paint
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Placement

/-! Typed views of the resident buffers. All pointers are byte addresses,
and several disjoint views can come from one allocation. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled

open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

def Region (heap : List Alloc) (k b w n p : ℕ) :=
  ∃ a, heap[k]? = some a ∧ p = a.base+b ∧ p%w = 0 ∧ b+w*n ≤ a.size

def ArrayAt (m : Mem) (k b w n : ℕ) (f : ℕ → ℕ) : Prop :=
  ∀ i < n, Word.At m k (b+w*i) w (f i)

namespace Region

variable {heap : List Alloc} {k b w n p i : ℕ} {ℓ : KLaunch} {d : KDecoded}

theorem end_le (h : Region heap k b w n p) (placed : Placed heap) :
    p+w*n ≤ 2^64 := by
  obtain ⟨a,slot,rfl,_,len⟩ := h
  have := placed.bound _ (List.mem_of_getElem? slot)
  omega

theorem lt (h : Region heap k b w n p) (placed : Placed heap) (hw : 0 < w)
    (hi : i < n) : p+w*i < 2^64 := by
  have := h.end_le placed
  have := Nat.mul_lt_mul_of_pos_left hi hw
  omega

theorem locate (h : Region ℓ.allocs k b w n p) (adm : ℓ.Admits d)
    (ord : Ordinary d) (c t : ℕ) (hw : 0 < w) (hi : i < n) :
    (ℓ.env d c t).elems (.sp .global) w 1 (p+w*i) =
      some [(List.range w).map fun j => .heap k (b+w*i+j)] := by
  obtain ⟨a,slot,rfl,align,len⟩ := h
  have le := Nat.mul_le_mul_left w hi
  rw [Nat.mul_succ] at le
  rw [Nat.add_assoc]
  exact globalOfNoGlobals (ord.globals _) adm c t slot hw
    (by rw [← Nat.add_assoc,Nat.add_mul_mod_self_left,align]) (by omega)

theorem generic (h : Region ℓ.allocs k b w n p) (placed : Placed ℓ.allocs)
    (adm : ℓ.Admits d) (ord : Ordinary d) (cluster : ℓ.cluster = (1,1,1)) (c t : ℕ) (hw : 0 < w) (hi : i < n) :
    (ℓ.env d c t).elems .generic w 1 (p+w*i) =
      some [(List.range w).map fun j => .heap k (b+w*i+j)] := by
  obtain ⟨a,slot,rfl,align,len⟩ := h
  have le := Nat.mul_le_mul_left w hi
  rw [Nat.mul_succ] at le
  have large := placed.lower _ (List.mem_of_getElem? slot)
  have loc (j al : ℕ) (hj : j < w) (ha : (a.base+b+w*i+j)%al = 0) :
      (ℓ.env d c t).locate .generic al (a.base+b+w*i+j) =
        some (.heap k (b+w*i+j)) := by
    have no : (d.vars ℓ.dyn).locateIn ℓ.clusters c t .generic al (a.base+b+w*i+j) = none := by
      rw [Vars.locateIn_generic]
      let x := a.base+b+w*i+j
      change (if sharedGeneric ≤ x ∧ x-sharedGeneric < ℓ.cluster.1*ℓ.cluster.2.1*ℓ.cluster.2.2 * Lachesis.PTX.ctaSharedWindow then _
        else if localGeneric ≤ x ∧ x-localGeneric < slotSpace then _ else _) = _
      simp only [cluster]
      unfold x sharedGeneric localGeneric slotSpace
      unfold ptxHeapBase at large
      unfold Lachesis.PTX.ctaSharedWindow at *
      rw [ite_eq_right (by omega),ite_eq_right (by omega)]
      unfold Vars.locate
      rw [ord.globals]
      rfl
    change ℓ.locate d c t .generic al (a.base+b+w*i+j) = _
    rw [KLaunch.locate,no]
    have got := allocLoc_at adm slot ha (by omega) (by omega)
    rw [show a.base+b+w*i+j-a.base = b+w*i+j by omega] at got
    exact got
  exact elems (loc 0 w hw (by rw [Nat.add_zero,Nat.add_mul_mod_self_left,align]))
    (fun j hj => loc j 1 hj (Nat.mod_one _))

end Region
end SigabaNeo.Lattices.GPU.Trapdoor.Compiled

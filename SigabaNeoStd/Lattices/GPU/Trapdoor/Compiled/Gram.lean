import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Read
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Identity
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Gram

/-!
# Equivalence of the diagonal stores with the Gram table
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Identity
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Transform SigabaNeo.Lattices.Trapdoor.MP12 Profile
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

variable {w : ℕ} {gram : Buffer} {heap : List Alloc} {f : Values}

def position (j k : Fin w) (s : Fin 1024) := s.val + 1024*(j.val*w+k.val)

def products (key : Secret w) (f : Values) :=
  ∀ j k : Fin w, ∀ s : Fin 1024, f (position j k s) =
    Table.inner (fun i ↦ secretSlot key mainTable j i s.rev)
      (fun i ↦ secretSlot key mainTable k i s) 0

/-- The physical order is row, column, coefficient, fastest index last. -/
def slot (w : ℕ) : (Fin w × Fin w) × Fin 1024 ≃ Fin (w*w*1024) :=
  (Equiv.prodCongr finProdFinEquiv (Equiv.refl _)).trans finProdFinEquiv

theorem slot_val (j k : Fin w) (s : Fin 1024) :
    (slot w ((j,k),s)).val = position j k s := by
  change s.val+1024*(k.val+w*j.val) = s.val+1024*(j.val*w+k.val)
  rw [Nat.mul_comm w j.val,Nat.add_comm k.val]

theorem position_lt (j k : Fin w) (s : Fin 1024) : position j k s < w*w*1024 :=
  slot_val j k s ▸ (slot w ((j,k),s)).isLt

/-- A flat device view with a defined value outside the buffer. -/
def flat {α : Type} [Zero α] (a : Fin w → Fin w → Fin 1024 → α) (i : ℕ) : α :=
  if h : i < w*w*1024 then
    let x := (slot w).symm ⟨i,h⟩
    a x.1.1 x.1.2 x.2
  else 0

theorem flat_position {α : Type} [Zero α] (a : Fin w → Fin w → Fin 1024 → α)
    (j k : Fin w) (s : Fin 1024) :
    flat a (position j k s) = a j k s := by
  rw [← slot_val,flat,dite_eq_left (slot w ((j,k),s)).isLt]
  simp only [Fin.eta,Equiv.symm_apply_apply]

theorem all_positions (i : ℕ) (hi : i < w*w*1024) :
    ∃ j k : Fin w, ∃ s : Fin 1024, i = position j k s := by
  obtain ⟨⟨⟨j,k⟩,s⟩,he⟩ := (slot w).surjective ⟨i,hi⟩
  exact ⟨j,k,s,by rw [← slot_val,he]⟩

theorem diagonal (j : Fin w) (s : Fin 1024) :
    ∃ t : Id w, diag t = position j j s := by
  let t : Id w := (⟨j.val*4+s.val/256,by have := j.isLt; omega⟩,⟨s.val%256,by omega⟩)
  have r : row t = j.val := by
    change (j.val*4+s.val/256)/4 = _
    omega
  have c : index t = s.val := by
    change (j.val*4+s.val/256)%4*256+s.val%256 = _
    omega
  exact ⟨t,by rw [diag_eq,c,r]; rfl⟩

theorem unchanged {j k : Fin w} (s : Fin 1024) (h : j ≠ k) (t : Id w) :
    position j k s ≠ diag t := by
  let a : Fin w := ⟨row t,row_bound (by decide) t⟩
  let i : Fin 1024 := ⟨index t,index_bound (by decide) t⟩
  intro eq
  have e : position j k s = position a a i := eq.trans (diag_eq t)
  rw [← slot_val,← slot_val] at e
  have eq' := (slot w).injective (Fin.ext e)
  exact h ((congrArg (fun x => x.1.1) eq').trans (congrArg (fun x => x.1.2) eq').symm)

theorem table {key : Secret w} (h : Input w gram heap f) (hp : products key f)
    (data : ∀ j k : Fin w, j ≠ k → ∀ s : Fin 1024, gram.initialized
      ((launch w gram heap).init (kernel w)) 4 (position j k s) (f (position j k s)).val) :
    ∃ z,
      Result ((launch w gram heap).prog (kernel w)) z ∧ ∀ j k : Fin w, ∀ s : Fin 1024,
        gram.initialized z.mem 4 (position j k s) (gramSlot key j k s).val := by
  obtain ⟨z,ho⟩ := execute h
  refine ⟨z,ho.finished,?_⟩
  intro j k s
  simp only [gramSlot,← hp j k s]
  split
  · rename_i hj
    subst k
    have hv := ho.read (i := position j j s)
      (show values f _ < 2^(8*4) from (increment _).val_lt.trans (by decide))
    apply hv
    obtain ⟨t,ht⟩ := diagonal j s
    refine ⟨t,?_⟩
    change ∀ l, gram.field 4 (position j j s) l → gram.field 4 (diag t) l
    rw [ht]
    exact fun _ => id
  · rename_i hj
    exact ho.keep (data j k hj s) fun t _ he hg => unchanged s hj t (Buffer.unique he hg)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Identity

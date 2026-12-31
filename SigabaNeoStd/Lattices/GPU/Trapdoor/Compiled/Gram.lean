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

theorem diagonal (hw : w = 31) (j : Fin w) (s : Fin 1024) :
    ∃ t : Id, diag t = position j j s := by
  refine ⟨(⟨j.val*4+s.val/256,by omega⟩,⟨s.val%256,by omega⟩),?_⟩
  change (j.val*4+s.val/256)%4*256+s.val%256+(j.val*4+s.val/256)/4*32768 =
    s.val+1024*(j.val*w+j.val)
  rw [congrArg (fun n => j.val*n) hw]
  omega

theorem unchanged (hw : w = 31) {j k : Fin w} (s : Fin 1024) (h : j ≠ k) (t : Id) :
    position j k s ≠ diag t := by
  have := index_bound (by decide) t
  have hv : j.val ≠ k.val := fun e => h (Fin.ext e)
  unfold position diag
  rw [congrArg (fun n => j.val*n) hw]
  omega

theorem table (hw : w = 31) {key : Secret w} (h : Input gram heap f) (hp : products key f)
    (data : ∀ j k : Fin w, j ≠ k → ∀ s : Fin 1024, gram.initialized
      ((launch gram heap).init identity_kernel) 4 (position j k s) (f (position j k s)).val) :
    ∃ d, decodeEntry identityArt = some d ∧ ∃ z,
      Result ((launch gram heap).prog d) z ∧ ∀ j k : Fin w, ∀ s : Fin 1024,
        gram.initialized z.mem 4 (position j k s) (gramSlot key j k s).val := by
  obtain ⟨z,ho⟩ := execute h
  refine ⟨_,identity_ptx_decoded,z,ho.finished,?_⟩
  intro j k s
  simp only [gramSlot,← hp j k s]
  split
  · rename_i hj
    subst k
    have hv := ho.read (i := position j j s)
      (show values f _ < 2^(8*4) from (increment _).val_lt.trans (by decide))
    apply hv
    obtain ⟨t,ht⟩ := diagonal hw j s
    refine ⟨t,?_⟩
    rw [writes,ht]
    exact fun _ => id
  · rename_i hj
    exact ho.keep (data j k hj s) fun t _ he hg => unchanged hw s hj t (Buffer.unique he hg)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Identity

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Memory

/-!
# Reading a completed CUDA grid

A store to word i fixes all of its little-endian bytes. Every other byte,
including untouched portions of an in-place argument, keeps its old value.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {M : Mem} {W : T → WriteSet}
  {x w i j v : ℕ} {p : Buffer} {f : ℕ → ℕ}

variable {z : State T}

theorem Buffer.readImage (hv : f i < 2^(8*w))
    (hm : ∀ l, p.field w i l → M l = p.image w f l) :
    p.initialized M w i (f i) := by
  refine ⟨hv,fun j hj => ?_⟩
  rw [hm _ ⟨j,hj,rfl⟩,Buffer.image,Nat.add_assoc,Nat.add_sub_cancel_left,
    Nat.mul_add_div (by omega),Nat.div_eq_of_lt hj,Nat.add_zero,Nat.mul_add_mod,
    Nat.mod_eq_of_lt hj,Nat.mod_eq_of_lt hv]

theorem Output.readFrom (h : Output P W M z)
    (hm : ∀ b, M (.heap p.slot b) = p.image w f (.heap p.slot b)) (hv : f i < 2^(8*w))
    (hw : ∃ t, ∀ l, p.field w i l → W t l) :
    p.initialized z.mem w i (f i) := by
  obtain ⟨t,hw⟩ := hw
  refine Buffer.readImage hv fun l a => (h.changed _ ⟨t,hw l a⟩).trans ?_
  obtain ⟨_,_,rfl⟩ := a
  exact hm _

theorem Output.read (h : Output P W (p.image w f) z) (hv : f i < 2^(8*w))
    (hw : ∃ t, ∀ l, p.field w i l → W t l) :
    p.initialized z.mem w i (f i) :=
  h.readFrom (fun _ => rfl) hv hw

theorem Output.keep (h : Output P W M z) (hv : p.initialized P.init w i v)
    (hw : ∀ t l, p.field w i l → ¬W t l) :
    p.initialized z.mem w i v := by
  refine ⟨hv.1, fun j hj => ?_⟩
  rw [h.preserved _ (fun ⟨t,e⟩ => hw t _ ⟨j,hj,rfl⟩ e)]
  exact hv.2 j hj

theorem covers (hi : i < x*256) : ∃ t : Threads x 1, index t = i := by
  have h : i/256 < x := by omega
  refine ⟨(⟨i/256,by omega⟩,⟨i%256,by omega⟩),?_⟩
  change i/256%x*256+i%256 = i
  rw [Nat.mod_eq_of_lt h,Nat.mul_comm,Nat.div_add_mod]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled

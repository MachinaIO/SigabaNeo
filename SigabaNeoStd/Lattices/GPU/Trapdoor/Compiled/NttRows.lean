import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttCircuit

/-!
# One-limb NTT grids on the memory shared with neighbouring launches
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 700000

open Transform

open Cslib (Negacyclic)

noncomputable section

/-- A launch over `rows` polynomials of one prime. Every block receives
the same ports and selects its own row. -/
structure Batch (rows : ℕ) where
  packed : ℕ
  heap : List Alloc
  ports : Ports

namespace Batch

variable {n p : ℕ} {b : Batch n} {f : Bool} {tab : Table p}

/-- Memory before the first step of the launch. -/
abbrev start (b : Batch n) (f : Bool) : Mem := (machine n 1 b.packed b.heap f).init

/-- Launch geometry, port assignment and separation of the buffers. -/
structure Layout (b : Batch n) (f : Bool) (p : ℕ) : Prop where
  admit : (launch n 1 b.packed b.heap).Admits (kernel f)
  fields : Fields f b.packed 0 p b.ports
  placed : Placed b.heap n b.ports f
  separate : Separate (rows := n) (count := 1) (fun _ => b.ports) f

/-- Everything `Input` requires except the source values. The only limb
has index zero, so the bound on the number of limbs is automatic. -/
structure Ready (b : Batch n) (f : Bool) (tab : Table p) : Prop extends Layout b f p where
  roots : Roots b.ports f tab (b.start f)

private theorem row (c : Group n 1) : c.val < n := by
  simpa only [Nat.one_mul,Nat.mul_one] using c.isLt

private theorem run [Fact p.Prime] (r : b.Ready f tab) (x : Fin n → ℕ → ZMod p)
    (h : ∀ j : Fin n, rowWords b.ports.src j.val (b.start f) (x j)) :
    ∃ s, Result (machine n 1 b.packed b.heap f) s ∧
      (∀ j : Fin n, rowWords b.ports.dst j.val s.mem (result tab f (x j))) ∧
      (∀ l, (∀ j : Fin n, ¬shared j.val l ∧ ¬rowBytes b.ports.dst j.val l) →
        s.mem l = b.start f l) := by
  have row_eq (c : Group n 1) : poly c = c.val := Nat.mod_eq_of_lt (row c)
  have limb_eq (c : Group n 1) : limb c = 0 := by
    change c.val / (1*n) = 0
    exact Nat.div_eq_of_lt ((row c).trans_eq (Nat.one_mul n).symm)
  obtain ⟨s,hs,out,frame⟩ := execute (tab := fun _ => tab)
    (x := fun c : Group n 1 => x ⟨c.val,row c⟩) r.separate fun c =>
    { admit := r.admit
      limbs := by decide
      fields := (limb_eq c).symm ▸ r.fields
      placed := r.placed
      roots := r.roots
      values := (row_eq c).symm ▸ h ⟨c.val,row c⟩ }
  refine ⟨s,hs,fun j => ?_,fun l hl => frame l ?_⟩
  · let c : Group n 1 := ⟨j.val,by simp only [Nat.one_mul,Nat.mul_one,j.isLt]⟩
    have e := out c
    rwa [row_eq c] at e
  · rintro ⟨c,w⟩
    rw [row_eq c] at w
    exact w.elim (hl ⟨c.val,row c⟩).1 (hl ⟨c.val,row c⟩).2

private theorem index {i : ℕ} (hi : i < 1024) : Fin.ofNat 1024 i = ⟨i,hi⟩ :=
  Fin.ext (Nat.mod_eq_of_lt hi)

/-- The forward grid writes the transform of every supplied row. The frame
covers every byte outside the destination rows and the per-block shared
allocations, hence also a source that is not transformed in place. -/
theorem forward [Fact p.Prime] (r : b.Ready true tab) (x : Fin n → Negacyclic (ZMod p) 1024)
    (h : ∀ j : Fin n, ∀ i : Fin 1024,
      b.ports.src.initialized (b.start true) 4 (j.val*1024+i.val) ((x j).coeffs i).val) :
    ∃ s, Result (machine n 1 b.packed b.heap true) s ∧
      (∀ j : Fin n, ∀ i : Fin 1024,
        b.ports.dst.initialized s.mem 4 (j.val*1024+i.val) (tab.transform (x j) i).val) ∧
      (∀ l, (∀ j : Fin n, ¬shared j.val l ∧ ¬rowBytes b.ports.dst j.val l) →
        s.mem l = b.start true l) := by
  obtain ⟨s,hs,out,frame⟩ := run r (fun j i => (x j).coeffs (Fin.ofNat 1024 i))
    fun j i hi => by simp only [index hi]; exact h j ⟨i,hi⟩
  refine ⟨s,hs,fun j i => ?_,frame⟩
  have e := out j i.val i.isLt
  rwa [forward_values tab (x j) i.val i.isLt,index i.isLt] at e

/-- The inverse grid restores an arbitrary spectrum, not only the image
of the forward transform. -/
theorem inverse [Fact p.Prime] (r : b.Ready false tab) (x : Fin n → Fin 1024 → ZMod p)
    (h : ∀ j : Fin n, ∀ i : Fin 1024,
      b.ports.src.initialized (b.start false) 4 (j.val*1024+i.val) (x j i).val) :
    ∃ s, Result (machine n 1 b.packed b.heap false) s ∧
      (∀ j : Fin n, ∀ i : Fin 1024,
        b.ports.dst.initialized s.mem 4 (j.val*1024+i.val) ((tab.restore (x j)).coeffs i).val) ∧
      (∀ l, (∀ j : Fin n, ¬shared j.val l ∧ ¬rowBytes b.ports.dst j.val l) →
        s.mem l = b.start false l) := by
  obtain ⟨s,hs,out,frame⟩ := run r (fun j i => x j (Fin.ofNat 1024 i))
    fun j i hi => by simp only [index hi]; exact h j ⟨i,hi⟩
  refine ⟨s,hs,fun j i => ?_,frame⟩
  have e := out j i.val i.isLt
  have v : result tab false (fun k => x j (Fin.ofNat 1024 k)) i.val =
      (tab.restore (x j)).coeffs i := by
    simp only [result,lastValues,middle,iterations,Bool.false_eq_true,ite_false]
    exact tab.ascending_restore (x j) i
  rwa [v] at e

end Batch

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

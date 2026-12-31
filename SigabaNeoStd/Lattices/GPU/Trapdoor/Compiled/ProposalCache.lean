import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ProposalColumns
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CombineGrid
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixBatch
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttRows

/-!
# The cached public product of a lifted proposal for every supported profile

After the forward grid, `propose` in `cuda/mp12.cu` multiplies the public row by the
transformed columns of the primary prime, one column per stored part. A profile with
one component restores that column directly. A profile with two components first
launches `combine_kernel` on the two columns and restores its output in place. Either
way the words left in the proposal are the coefficients of `Transform.ap`.

The launches after the product are continuations. Their hypotheses are the launch
layouts, the transform tables and the continuity of the preceding buffer. A caller may
strengthen the final postcondition with facts about the memory before the product,
such as the transformed columns that the image product reads next.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.ProposalCache
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile Transform ImageProduct
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

noncomputable section

variable {base w : ℕ} {v src : Buffer} {M : Mem} {p : Generated.Coordinates w}
  {pub : Public w} {P Q : Buffer → Mem → Prop}

/-- The words stored in the public-product field of a proposal. -/
def Cached (base : ℕ) (v : Buffer) (M : Mem) (pub : Public w)
    (p : Generated.Coordinates w) : Prop :=
  ∀ k : Fin 1024, v.initialized M 4 k.val ((ap base pub p).coeffs k).val

/-- For a proposal within the bound of the sampler the cached words are the
coefficients of the public row applied to the proposal. -/
theorem Cached.product (h : Cached base v M pub p)
    (hp : ∀ i, |p i| ≤ Lifting.proposal base) (hw : w ≤ 60) (k : Fin 1024) :
    v.initialized M 4 k.val
      ((Matrix.mulVec (oneRow pub) (readMod 2013265921 p) ()).coeffs k).val := by
  rw [← ap_eq hp hw]
  exact h k

/-- The inverse grid of the primary prime on one polynomial. -/
def Inverse (src : Buffer) (M : Mem) (post : Buffer → Mem → Prop) : Prop :=
  ∀ inv : Ntt.Batch 1, inv.Ready false mainTable →
    src.Feeds M inv.ports.src (inv.start false) 4 1024 0 0 →
    ∃ s, Result (Ntt.machine 1 1 inv.packed inv.heap false) s ∧ post inv.ports.dst s.mem

/-- The combine grid on two polynomials, then the inverse grid on its output. -/
def Merge (base : ℕ) (src : Buffer) (M : Mem) (post : Buffer → Mem → Prop) : Prop :=
  ∀ (a c : Buffer) (heap : List Alloc), Combine.Grid.Placement base a c heap →
    src.Feeds M a (Combine.Grid.machine base a c heap).init 4 2048 0 0 →
    ∃ z, Result (Combine.Grid.machine base a c heap) z ∧ Inverse c z.mem post

/-- The launches of `propose` between the public product and the cached words. -/
def Restore (base : ℕ) (src : Buffer) (M : Mem) (post : Buffer → Mem → Prop) : Prop :=
  if Lifting.components base = 1 then Inverse src M post else Merge base src M post

theorem Inverse.map (h : Inverse src M P) (step : ∀ dst m, P dst m → Q dst m) :
    Inverse src M Q := by
  intro inv ok link
  obtain ⟨s,run,out⟩ := h inv ok link
  exact ⟨s,run,step _ _ out⟩

theorem Merge.map (h : Merge base src M P) (step : ∀ dst m, P dst m → Q dst m) :
    Merge base src M Q := by
  intro a c heap place link
  obtain ⟨z,run,next⟩ := h a c heap place link
  exact ⟨z,run,next.map step⟩

/-- Use a stronger postcondition for the same launches. -/
theorem Restore.map (h : Restore base src M P) (step : ∀ dst m, P dst m → Q dst m) :
    Restore base src M Q := by
  unfold Restore at h ⊢
  split
  · rename_i hc
    exact Inverse.map ((ite_eq_left hc).mp h) step
  · rename_i hc
    exact Merge.map ((ite_eq_right hc).mp h) step

/-- A profile with one component launches only the inverse grid. -/
theorem Restore.whole (h : Restore base src M P) (hc : Lifting.components base = 1) :
    Inverse src M P := (ite_eq_left hc).mp h

/-- A profile with two components launches the combine grid first. -/
theorem Restore.split (h : Restore base src M P) (hc : ¬Lifting.components base = 1) :
    Merge base src M P := (ite_eq_right hc).mp h

/-- Cells of the primary prime in the only limb. -/
private def one {r s : ℕ} (x : Fin r → Fin s → Fin 1024 → ZMod 2013265921) :
    ∀ z : Fin 1, Fin r → Fin s → Fin 1024 → ZMod (Product.prime z.val)
  | ⟨0,_⟩ => x

/-- The product of the public row with part `j` in the transform domain. -/
private abbrev slots (base : ℕ) (pub : Public w) (p : Generated.Coordinates w) (j : ℕ)
    (k : Fin 1024) : ZMod 2013265921 :=
  publicProduct pub (part base 2013265921 j p) k

/-- The public product launch on the transformed columns, with one column per stored
part and no addend. The same columns remain the operand of the image product. -/
theorem cache (h : Columns base w v M mainTable p)
    (b : Product.Batch 1 (136+w) (Lifting.components base) 1) (ready : b.Ready)
    (op : b.op = .direct) (opR : b.opR = .direct) (acc : b.acc = false)
    (key : Rows (b.left.buf 0) b.job.prog.init mainTable pub)
    (same : v.Feeds M (b.right.buf 0) b.job.prog.init 4 (rows base w*1024) 0 0) :
    Maximum.Executes b.job.prog b.job.visible (fun s =>
      Restore base (b.dst.buf 0) s.mem (fun dst mem => Cached base dst mem pub p)) := by
  let c := Lifting.components base
  refine (b.execute ready
    (one fun _ u k => mainTable.transform (pub (finSumFinEquiv.symm u)) k)
    (one fun u j k => mainTable.transform
      (column base 2013265921 j.val p (finSumFinEquiv.symm u)) k)
    (one fun _ _ _ => 0) ?_ ?_ ?_).map ?_
  · rintro ⟨_|_,hz⟩ i u k
    · obtain rfl : i = 0 := Subsingleton.elim _ _
      rw [op,Product.index_direct]
      simp only [Fin.val_zero,Nat.zero_mul,Nat.zero_add]
      exact key u k
    · omega
  · rintro ⟨_|_,hz⟩ u j k
    · rw [opR,Product.index_direct]
      exact h.operand same u j k
    · omega
  · intro on
    rw [acc] at on
    cases on
  intro s product
  have out (j : Fin c) (k : Fin 1024) :
      (b.dst.buf 0).initialized s.mem 4 (j.val*1024+k.val) (slots base pub p j.val k).val := by
    have e := product 0 0 j k
    simp only [acc,Bool.false_eq_true,↓reduceIte,Fin.val_zero,Nat.zero_mul,Nat.zero_add] at e
    exact e
  have pos : 0 < c := components_pos base
  have low : slots base pub p 0 = publicProduct pub (Lifting.storedLow base 2013265921 p) := by
    funext k
    change publicProduct pub (part base 2013265921 0 p) k = _
    rw [part_zero]
  have high : slots base pub p 1 = publicProduct pub (Lifting.storedHigh base 2013265921 p) := by
    funext k
    change publicProduct pub (part base 2013265921 1 p) k = _
    rw [part_one]
  unfold Restore
  split
  · rename_i hc
    intro inv ok link
    obtain ⟨r,done,restored,-⟩ := Ntt.Batch.inverse ok (fun _ => slots base pub p 0)
      (fun j k => by
        obtain rfl : j = 0 := Subsingleton.elim _ _
        have e := out ⟨0,pos⟩ k
        exact link.atZero (by have := k.isLt; simp only [Fin.val_zero]; omega) e)
    refine ⟨r,done,fun k => ?_⟩
    have e := restored 0 k
    simp only [Fin.val_zero,Nat.zero_mul,Nat.zero_add] at e
    have eq : ap base pub p = mainTable.restore (slots base pub p 0) := by
      rw [ap,ite_eq_left hc,low]
    rw [eq]
    exact e
  · rename_i hc
    have two : c = 2 := Lift.Grid.Split.two hc
    intro a d heap place link
    let first : Combine.Values := fun i => slots base pub p 0 (Fin.ofNat 1024 i)
    let second : Combine.Values := fun i => slots base pub p 1 (Fin.ofNat 1024 i)
    have at' {i : ℕ} (hi : i < 1024) : Fin.ofNat 1024 i = ⟨i,hi⟩ :=
      Fin.ext (Nat.mod_eq_of_lt hi)
    obtain ⟨z,run,words⟩ := Combine.Grid.read (lo := first) (hi := second)
      { toPlacement := place
        left := fun i hi => by
          have e := out ⟨0,pos⟩ ⟨i,hi⟩
          simp only [Nat.zero_mul,Nat.zero_add] at e
          simp only [first,at' hi]
          exact link.atZero (by omega) e
        right := fun i hi => by
          have e := out ⟨1,by omega⟩ ⟨i,hi⟩
          simp only [Nat.one_mul] at e
          rw [Nat.add_comm 1024 i] at e
          simp only [second,at' hi]
          exact link.atZero (by omega) e }
    refine ⟨z,run,?_⟩
    intro inv ok next
    obtain ⟨r,done,restored,-⟩ := Ntt.Batch.inverse ok
      (fun _ k => Transform.merge base (slots base pub p 0 k) (slots base pub p 1 k))
      (fun j k => by
        obtain rfl : j = 0 := Subsingleton.elim _ _
        have e := words k
        simp only [first,second,at' k.isLt] at e
        exact next.atZero (by have := k.isLt; simp only [Fin.val_zero]; omega)
          (by simpa only [Fin.val_zero,Nat.zero_mul,Nat.zero_add] using e))
    refine ⟨r,done,fun k => ?_⟩
    have e := restored 0 k
    simp only [Fin.val_zero,Nat.zero_mul,Nat.zero_add] at e
    have eq : ap base pub p = mainTable.restore fun k =>
        Transform.merge base (slots base pub p 0 k) (slots base pub p 1 k) := by
      rw [ap,ite_eq_right hc,low,high]
    rw [eq]
    exact e

/-- The forward grid of a lifted proposal followed by the launches of the cached public
product. The transformed columns of both primes are stated for the memory after the
forward grid, which is the memory that the public product and then the image product
read through their own views. -/
theorem launch (h : Lifted base w v M p) (hp : ∀ i, |p i| ≤ Lifting.proposal base)
    (n : Ntt.Pair (rows base w)) (ok : n.Ready true)
    (lo : v.Feeds M n.lo.src (n.start true) 4 (rows base w*1024) 0 0)
    (hi : v.Feeds M n.hi.src (n.start true) 4 (rows base w*1024)
      (WorkLayout.pitch base w) 0) :
    ∃ s, Result (Ntt.machine (rows base w) 2 n.packed n.heap true) s ∧
      Columns base w n.lo.dst s.mem mainTable p ∧
      Columns base w n.hi.dst s.mem auxTable p ∧
      ∀ (pub : Public w) (b : Product.Batch 1 (136+w) (Lifting.components base) 1),
        b.Ready → b.op = .direct → b.opR = .direct → b.acc = false →
        Rows (b.left.buf 0) b.job.prog.init mainTable pub →
        n.lo.dst.Feeds s.mem (b.right.buf 0) b.job.prog.init 4 (rows base w*1024) 0 0 →
        Maximum.Executes b.job.prog b.job.visible (fun z =>
          Restore base (b.dst.buf 0) z.mem (fun dst mem => Cached base dst mem pub p)) := by
  obtain ⟨s,run,main,aux⟩ := forward h hp n ok lo hi
  exact ⟨s,run,main,aux,fun _ b ready op opR acc key same =>
    cache main b ready op opR acc key same⟩

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.ProposalCache

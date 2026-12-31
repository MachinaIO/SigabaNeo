import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixPair
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttPair
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVInner
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Images

/-!
# The two-limb image of a proposal under the secret key

The conjugate matrix product of the transformed secret and the upper block of the
transformed proposal, with the lower block as the addend, followed by the inverse
transform grid on its destination, stores both limbs of the image of the proposal.
Both launches are the actual PTX kernels. The values of the product are derived from
the postcondition of the matrix grid, and the words of the result are `imageLimb` in
the physical order of the cells. The same words, seen by `norm_v_kernel` at its two
offsets of the work area, are its input.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.ImageProduct
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile Transform
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

noncomputable section

/-- The polynomials of the stored low component of a proposal modulo `q`, as the
forward transforms load them. -/
abbrev stored (q : ℕ) (p : Generated.Coordinates 31) :
    Fin 136 ⊕ Fin 31 → Negacyclic (ZMod q) 1024 :=
  readMod (ι := Fin 136 ⊕ Fin 31) (N := 1024) q (Lifting.storedLow 2 q p)

/-- The image limb of a physical cell is a coefficient of the restored product row. -/
private theorem cell {q : ℕ} [Fact q.Prime] (tab : Table q) (t : Secret 31)
    (p : Generated.Coordinates 31) (i : Fin (31*1024)) :
    imageLimb tab t (Lifting.storedLow 2 q p) (Gates.cellOrder 31 i) =
      ((tab.restore fun s ↦ Table.inner
        (fun c ↦ secretSlot t tab ⟨i.val/1024,by omega⟩ c s.rev)
        (fun c ↦ tab.transform (stored q p (.inl c)) s)
        (tab.transform (stored q p (.inr ⟨i.val/1024,by omega⟩)) s)).coeffs
          ⟨i.val%1024,Nat.mod_lt _ (by decide)⟩).val := by
  simp only [imageLimb,limbAt,coeffOrder,Gates.cellOrder,Function.comp_apply,
    Equiv.trans_apply,Equiv.symm_apply_apply,flatVec]
  rfl

/-- An image limb is a canonical residue. -/
private theorem limb_lt {q : ℕ} [Fact q.Prime] (tab : Table q) (t : Secret 31)
    (v : Generated.Coordinates 31) (i) : imageLimb tab t v i < q := by
  unfold imageLimb limbAt
  exact ZMod.val_lt _

/-- The product grid and then the inverse transform grid store both limbs of the image
of the proposal in the physical order of the cells. -/
theorem image (b : Product.Batch 31 136 1 2) (h : b.Ready) (op : b.op = .conjugate)
    (opR : b.opR = .direct) (acc : b.acc = true)
    {t : Secret 31} {p : Generated.Coordinates 31}
    (hT₀ : SecretWords (b.left.buf 0) b.job.prog.init mainTable t)
    (hT₁ : SecretWords (b.left.buf 1) b.job.prog.init auxTable t)
    (hP₀ : ∀ (i : Fin 136) (k : Fin 1024),
      (b.right.buf 0).initialized b.job.prog.init 4 (i.val*1024+k.val)
        (mainTable.transform (stored 2013265921 p (.inl i)) k).val)
    (hP₁ : ∀ (i : Fin 136) (k : Fin 1024),
      (b.right.buf 1).initialized b.job.prog.init 4 (i.val*1024+k.val)
        (auxTable.transform (stored 1811939329 p (.inl i)) k).val)
    (hA₀ : ∀ (j : Fin 31) (k : Fin 1024),
      (b.add.buf 0).initialized b.job.prog.init 4 (j.val*1024+k.val)
        (mainTable.transform (stored 2013265921 p (.inr j)) k).val)
    (hA₁ : ∀ (j : Fin 31) (k : Fin 1024),
      (b.add.buf 1).initialized b.job.prog.init 4 (j.val*1024+k.val)
        (auxTable.transform (stored 1811939329 p (.inr j)) k).val) :
    Maximum.Executes b.job.prog b.job.visible (fun z => ∀ n : Ntt.Pair 31,
      n.Ready false →
      (b.dst.buf 0).Feeds z.mem n.lo.src (n.start false) 4 (31*1024) 0 0 →
      (b.dst.buf 1).Feeds z.mem n.hi.src (n.start false) 4 (31*1024) 0 0 →
      ∃ s, Result (Ntt.machine 31 2 n.packed n.heap false) s ∧
        ∀ i : Fin (31*1024),
          n.lo.dst.initialized s.mem 4 i.val
            (imageLimb mainTable t (Lifting.storedLow 2 2013265921 p) (Gates.cellOrder 31 i)) ∧
          n.hi.dst.initialized s.mem 4 i.val
            (imageLimb auxTable t (Lifting.storedLow 2 1811939329 p)
              (Gates.cellOrder 31 i))) := by
  have rev (k : Fin 1024) : k.rev.val = 1023-k.val := by rw [Fin.val_rev]; omega
  refine (b.pair h (fun j i k => secretSlot t mainTable j i k.rev)
    (fun j i k => secretSlot t auxTable j i k.rev)
    (fun i _ k => mainTable.transform (stored 2013265921 p (.inl i)) k)
    (fun i _ k => auxTable.transform (stored 1811939329 p (.inl i)) k)
    (fun j _ k => mainTable.transform (stored 2013265921 p (.inr j)) k)
    (fun j _ k => auxTable.transform (stored 1811939329 p (.inr j)) k)
    (fun j i k => ?_) (fun j i k => ?_) (fun i c k => ?_) (fun i c k => ?_)
    (fun _ j c k => ?_) (fun _ j c k => ?_)).map ?_
  · rw [op,Product.index_conjugate,← rev]
    exact hT₀ j i k.rev
  · rw [op,Product.index_conjugate,← rev]
    exact hT₁ j i k.rev
  · rw [opR,Product.index_direct,show c.val = 0 by omega]
    simpa using hP₀ i k
  · rw [opR,Product.index_direct,show c.val = 0 by omega]
    simpa using hP₁ i k
  · rw [show c.val = 0 by omega]
    simpa using hA₀ j k
  · rw [show c.val = 0 by omega]
    simpa using hA₁ j k
  rintro z ⟨lo,hi⟩ n ready feedLo feedHi
  simp only [acc,↓reduceIte] at lo hi
  obtain ⟨s,run,outLo,outHi⟩ := n.inverse ready
    (fun j k => Table.inner (fun c ↦ secretSlot t mainTable j c k.rev)
      (fun c ↦ mainTable.transform (stored 2013265921 p (.inl c)) k)
      (mainTable.transform (stored 2013265921 p (.inr j)) k))
    (fun j k => Table.inner (fun c ↦ secretSlot t auxTable j c k.rev)
      (fun c ↦ auxTable.transform (stored 1811939329 p (.inl c)) k)
      (auxTable.transform (stored 1811939329 p (.inr j)) k))
    (fun j k => feedLo.atZero (by have := j.isLt; have := k.isLt; omega)
      (by simpa using lo j 0 k))
    (fun j k => feedHi.atZero (by have := j.isLt; have := k.isLt; omega)
      (by simpa using hi j 0 k))
  refine ⟨s,run,fun i => ?_⟩
  have split : i.val/1024*1024+i.val%1024 = i.val := by omega
  have a := outLo ⟨i.val/1024,by omega⟩ ⟨i.val%1024,Nat.mod_lt _ (by decide)⟩
  have c := outHi ⟨i.val/1024,by omega⟩ ⟨i.val%1024,Nat.mod_lt _ (by decide)⟩
  rw [split] at a c
  rw [cell mainTable t p i,cell auxTable t p i]
  exact ⟨a,c⟩

/-- The two limbs of the image, seen at the offsets of the work area that
`norm_v_kernel` reads, are an input of that launch whose data are the products. No
value is assumed beyond the words that the inverse transform grid left. -/
theorem norm {t : Secret 31} {p : Generated.Coordinates 31} {lo hi draw work : Buffer}
    {heap : List Alloc} {M : Mem}
    (out : ∀ i : Fin (31*1024),
      lo.initialized M 4 i.val
        (imageLimb mainTable t (Lifting.storedLow 2 2013265921 p) (Gates.cellOrder 31 i)) ∧
      hi.initialized M 4 i.val
        (imageLimb auxTable t (Lifting.storedLow 2 1811939329 p) (Gates.cellOrder 31 i)))
    (admit : (Sum.NormV.launch 31 draw work heap).Admits norm_v_kernel)
    (proposal : draw.Fits heap (16*(85760+31744)))
    (target : work.Fits heap (16*(349184+124)))
    (aligned : draw.addr%16 = 0)
    (apart : draw.slot ≠ work.slot)
    (feedLo : lo.Feeds M work (Sum.NormV.machine 2 31 draw work heap).init 4 31744 0 698368)
    (feedHi : hi.Feeds M work (Sum.NormV.machine 2 31 draw work heap).init 4 31744 0 1047552) :
    ∃ f, Sum.NormV.Input 2 31 draw work heap f ∧ f.ofProducts t p := by
  let f : Sum.NormV.Data :=
    { main := fun i => if h : i < 31*1024 then
        ((imageLimb mainTable t (Lifting.storedLow 2 2013265921 p)
          (Gates.cellOrder 31 ⟨i,h⟩) : ℕ) : ZMod 2013265921) else 0
      aux := fun i => if h : i < 31*1024 then
        ((imageLimb auxTable t (Lifting.storedLow 2 1811939329 p)
          (Gates.cellOrder 31 ⟨i,h⟩) : ℕ) : ZMod 1811939329) else 0 }
  have main (i : Fin (31*1024)) : (f.main i.val).val =
      imageLimb mainTable t (Lifting.storedLow 2 2013265921 p) (Gates.cellOrder 31 i) := by
    have e : f.main i.val = _ := dite_eq_left i.isLt
    rw [e]
    exact ZMod.val_cast_of_lt (limb_lt _ t _ _)
  have aux (i : Fin (31*1024)) : (f.aux i.val).val =
      imageLimb auxTable t (Lifting.storedLow 2 1811939329 p) (Gates.cellOrder 31 i) := by
    have e : f.aux i.val = _ := dite_eq_left i.isLt
    rw [e]
    exact ZMod.val_cast_of_lt (limb_lt _ t _ _)
  refine ⟨f,⟨by decide,admit,proposal,target,aligned,apart,fun i hi => ?_⟩,fun i => ⟨main i,aux i⟩⟩
  have a := feedLo.read (i := i) hi (by simpa using (out ⟨i,hi⟩).1)
  have c := feedHi.read (i := i) hi (by simpa using (out ⟨i,hi⟩).2)
  rw [← main ⟨i,hi⟩,Nat.add_comm] at a
  rw [← aux ⟨i,hi⟩,Nat.add_comm] at c
  exact ⟨a,c⟩

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.ImageProduct

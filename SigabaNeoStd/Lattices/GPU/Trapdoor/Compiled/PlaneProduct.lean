import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixPair
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttPair
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Refine
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Images

/-!
# The two-limb Gram product of the eleven digit planes

The direct matrix product of the cached Gram matrices and the transformed digit planes,
followed by the inverse transform grid on its destination, stores both limbs of the
refinement product of every plane. Both launches are the actual PTX kernels. The values
of the product are derived from the postcondition of the matrix grid, and the words of
the result are `planeLimb` at the addresses of the digit kernels. The same words, seen
by `advance_kernel` at its two offsets of the work area, are its input.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.PlaneProduct

open SigabaNeo.Lattices.RingMatrix (flatVec)
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile Transform
open scoped SigabaNeo.Lattices.GPU.Trapdoor.Profile

open WorkLayout

noncomputable section

variable {base w : ℕ}

/-- The polynomials of a digit plane modulo `q`, as the forward transforms load them. -/
abbrev stored (q : ℕ) (a : ℕ → Gates.DigitVector w) (l : ℕ) :
    Fin w → Negacyclic (ZMod q) 1024 :=
  readMod (ι := Fin w) (N := 1024) q (Planes.residues a l q)

/-- The plane limb of a physical cell is a coefficient of the restored product row. -/
private theorem cell {q : ℕ} [Fact q.Prime] (tab : Table q)
    (cache : Fin w → Fin w → Fin 1024 → ZMod q) (v : Gates.DigitVector w)
    (i : Fin (w*1024)) :
    planeLimb tab cache v (Gates.cellOrder w i) =
      ((tab.restore fun s ↦ Table.inner
        (fun c ↦ cache ⟨i.val/1024,by omega⟩ c s)
        (fun c ↦ tab.transform (readMod (ι := Fin w) (N := 1024) q v c) s) 0).coeffs
          ⟨i.val%1024,Nat.mod_lt _ (by decide)⟩).val := by
  simp only [planeLimb,limbAt,coeffOrder,Gates.cellOrder,Function.comp_apply,
    Equiv.trans_apply,Equiv.symm_apply_apply,flatVec]
  rfl

/-- A plane limb is a canonical residue. -/
private theorem limb_lt {q : ℕ} [Fact q.Prime] (tab : Table q)
    (cache : Fin w → Fin w → Fin 1024 → ZMod q) (v : Gates.DigitVector w) (i) :
    planeLimb tab cache v i < q := by
  unfold planeLimb limbAt
  exact ZMod.val_lt _

/-- The product grid and then the inverse transform grid store both limbs of the Gram
product of every digit plane at the addresses of the digit kernels. -/
theorem planes (b : Product.Batch w w 11 2) (h : b.Ready) (op : b.op = .direct)
    (opR : b.opR = .direct) (acc : b.acc = false)
    {t : Secret w} {a : ℕ → Gates.DigitVector w}
    (hG₀ : MatrixWords (b.left.buf 0) b.job.prog.init (gramSlot t))
    (hG₁ : MatrixWords (b.left.buf 1) b.job.prog.init (auxiliary t))
    (hP₀ : ∀ (i : Fin w) (l : Fin 11) (k : Fin 1024),
      (b.right.buf 0).initialized b.job.prog.init 4 ((i.val*11+l.val)*1024+k.val)
        (mainTable.transform (stored 2013265921 a l.val i) k).val)
    (hP₁ : ∀ (i : Fin w) (l : Fin 11) (k : Fin 1024),
      (b.right.buf 1).initialized b.job.prog.init 4 ((i.val*11+l.val)*1024+k.val)
        (auxTable.transform (stored 1811939329 a l.val i) k).val) :
    Maximum.Executes b.job.prog b.job.visible (fun z => ∀ n : Ntt.Pair (w*11),
      n.Ready false →
      (b.dst.buf 0).Feeds z.mem n.lo.src (n.start false) 4 ((w*11)*1024) 0 0 →
      (b.dst.buf 1).Feeds z.mem n.hi.src (n.start false) 4 ((w*11)*1024) 0 0 →
      ∃ s, Result (Ntt.machine (w*11) 2 n.packed n.heap false) s ∧
        ∀ (i : Fin (w*1024)) (j : Fin 11),
          n.lo.dst.initialized s.mem 4 (Digits.address i.val j.val)
            (planeLimb mainTable (gramSlot t) (Planes.residues a j.val 2013265921)
              (Gates.cellOrder w i)) ∧
          n.hi.dst.initialized s.mem 4 (Digits.address i.val j.val)
            (planeLimb auxTable (auxiliary t) (Planes.residues a j.val 1811939329)
              (Gates.cellOrder w i))) := by
  refine (b.pair h (fun j i k => gramSlot t j i k) (fun j i k => auxiliary t j i k)
    (fun i l k => mainTable.transform (stored 2013265921 a l.val i) k)
    (fun i l k => auxTable.transform (stored 1811939329 a l.val i) k)
    (fun _ _ _ => 0) (fun _ _ _ => 0)
    (fun j i k => ?_) (fun j i k => ?_) (fun i l k => ?_) (fun i l k => ?_)
    (fun on => ?_) (fun on => ?_)).map ?_
  · rw [op,Product.index_direct]
    exact hG₀ j i k
  · rw [op,Product.index_direct]
    exact hG₁ j i k
  · rw [opR,Product.index_direct]
    exact hP₀ i l k
  · rw [opR,Product.index_direct]
    exact hP₁ i l k
  · rw [acc] at on
    exact absurd on Bool.false_ne_true
  · rw [acc] at on
    exact absurd on Bool.false_ne_true
  rintro z ⟨lo,hi⟩ n ready feedLo feedHi
  simp only [acc,Bool.false_eq_true,↓reduceIte] at lo hi
  have row (m : Fin (w*11)) : m.val/11 < w := by omega
  have digit (m : Fin (w*11)) : m.val%11 < 11 := Nat.mod_lt _ (by decide)
  have word (m : Fin (w*11)) (k : Fin 1024) :
      (m.val/11*11+m.val%11)*1024+k.val = m.val*1024+k.val := by omega
  obtain ⟨s,run,outLo,outHi⟩ := n.inverse ready
    (fun m k => Table.inner (fun c ↦ gramSlot t ⟨m.val/11,row m⟩ c k)
      (fun c ↦ mainTable.transform (stored 2013265921 a (m.val%11) c) k) 0)
    (fun m k => Table.inner (fun c ↦ auxiliary t ⟨m.val/11,row m⟩ c k)
      (fun c ↦ auxTable.transform (stored 1811939329 a (m.val%11) c) k) 0)
    (fun m k => feedLo.atZero (by have := m.isLt; have := k.isLt; omega)
      (by simpa only [word] using lo ⟨m.val/11,row m⟩ ⟨m.val%11,digit m⟩ k))
    (fun m k => feedHi.atZero (by have := m.isLt; have := k.isLt; omega)
      (by simpa only [word] using hi ⟨m.val/11,row m⟩ ⟨m.val%11,digit m⟩ k))
  refine ⟨s,run,fun i j => ?_⟩
  have lt := i.isLt
  have ltj := j.isLt
  have place : (i.val/1024*11+j.val)*1024+i.val%1024 = Digits.address i.val j.val := by
    unfold Digits.address
    omega
  have a₀ := outLo ⟨i.val/1024*11+j.val,by omega⟩ ⟨i.val%1024,Nat.mod_lt _ (by decide)⟩
  have a₁ := outHi ⟨i.val/1024*11+j.val,by omega⟩ ⟨i.val%1024,Nat.mod_lt _ (by decide)⟩
  have poly : (i.val/1024*11+j.val)/11 = i.val/1024 := by omega
  have plane : (i.val/1024*11+j.val)%11 = j.val := by omega
  simp only [poly,plane,place] at a₀ a₁
  rw [cell mainTable _ _ i,cell auxTable _ _ i]
  exact ⟨a₀,a₁⟩

/-- The two limbs of the products, seen at the offsets of the work area that
`advance_kernel` reads, are an input of that launch whose data are the Gram products of
the planes. No value is assumed beyond the words that the inverse transform grid left. -/
theorem advance (hw : w ≤ 60) {t : Secret w} {a : ℕ → Gates.DigitVector w} {lo hi work : Buffer}
    {heap : List Alloc} {M : Mem}
    (out : ∀ (i : Fin (w*1024)) (j : Fin 11),
      lo.initialized M 4 (Digits.address i.val j.val)
        (planeLimb mainTable (gramSlot t) (Planes.residues a j.val 2013265921)
          (Gates.cellOrder w i)) ∧
      hi.initialized M 4 (Digits.address i.val j.val)
        (planeLimb auxTable (auxiliary t) (Planes.residues a j.val 1811939329)
          (Gates.cellOrder w i)))
    (admit : (Digits.Advance.launch w work heap).Admits (Digits.Advance.kernel base w))
    (fits : work.Fits heap (4*(4*pitch base w)))
    (feedLo : lo.Feeds M work (Digits.Advance.machine base w work heap).init 4 (w*11264) 0 (2*pitch base w))
    (feedHi : hi.Feeds M work (Digits.Advance.machine base w work heap).init 4 (w*11264) 0 (3*pitch base w)) :
    ∃ f, Digits.Advance.Input base w work heap f ∧ f.ofGram t a := by
  let f : Digits.Advance.Products :=
    { main := fun i j => if h : i < w*1024 then
        ((planeLimb mainTable (gramSlot t) (Planes.residues a j 2013265921)
          (Gates.cellOrder w ⟨i,h⟩) : ℕ) : ZMod 2013265921) else 0
      aux := fun i j => if h : i < w*1024 then
        ((planeLimb auxTable (auxiliary t) (Planes.residues a j 1811939329)
          (Gates.cellOrder w ⟨i,h⟩) : ℕ) : ZMod 1811939329) else 0 }
  have main (i : Fin (w*1024)) (j : ℕ) : (f.main i.val j).val =
      planeLimb mainTable (gramSlot t) (Planes.residues a j 2013265921)
        (Gates.cellOrder w i) := by
    have e : f.main i.val j = _ := dite_eq_left i.isLt
    rw [e]
    exact ZMod.val_cast_of_lt (limb_lt _ _ _ _)
  have aux (i : Fin (w*1024)) (j : ℕ) : (f.aux i.val j).val =
      planeLimb auxTable (auxiliary t) (Planes.residues a j 1811939329)
        (Gates.cellOrder w i) := by
    have e : f.aux i.val j = _ := dite_eq_left i.isLt
    rw [e]
    exact ZMod.val_cast_of_lt (limb_lt _ _ _ _)
  refine ⟨f,⟨hw,admit,fits,fun i hi j hj => ?_⟩,fun i j _ => ⟨main i j,aux i j⟩⟩
  have inside := Digits.address_lt hi hj
  have x := feedLo.read inside (by simpa only [Nat.zero_add] using (out ⟨i,hi⟩ ⟨j,hj⟩).1)
  have y := feedHi.read inside (by simpa only [Nat.zero_add] using (out ⟨i,hi⟩ ⟨j,hj⟩).2)
  rw [← main ⟨i,hi⟩ j,Nat.add_comm] at x
  rw [← aux ⟨i,hi⟩ j,Nat.add_comm] at y
  exact ⟨x,y⟩

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.PlaneProduct

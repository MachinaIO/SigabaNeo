import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MatrixPair
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttPair
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Images
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Registers

/-!
# The two-limb image of every stored component of a proposal

`propose` in `cuda/mp12.cu` multiplies the conjugate view of the transformed secret
by the upper block of the transformed proposal, with the lower block as the addend,
and then transforms the `W*components` rows of the product back in one paired
launch. The cells of the proposal interleave its stored components, so a product
of `c` columns handles every component in the same launch.

The statement holds for any number of digits `w` and any number of interleaved
components `c`. The words of the operands are read as the transforms of `c` stored
vectors per prime, and the words that the inverse grid leaves are `imageLimb` of
each stored vector in the physical order of the cells. Both launches are the actual
PTX kernels.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.ProposalImage

open SigabaNeo.Lattices.RingMatrix (flatVec)
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile Transform
open scoped SigabaNeo.Lattices.GPU.Trapdoor.Profile

noncomputable section

variable {w c : ℕ}

/-- The polynomials of a stored vector modulo `q`, as the forward transforms load them. -/
abbrev polys (q : ℕ) (v : Generated.Coordinates w) :
    Fin 136 ⊕ Fin w → Negacyclic (ZMod q) 1024 :=
  readMod (ι := Fin 136 ⊕ Fin w) (N := 1024) q v

/-- The row of a physical cell. -/
def row (i : Fin (w*1024)) : Fin w :=
  ⟨i.val/1024,Nat.div_lt_of_lt_mul (Nat.mul_comm w 1024 ▸ i.isLt)⟩

/-- The coefficient of a physical cell. -/
def coeff (i : Fin (w*1024)) : Fin 1024 := ⟨i.val%1024,Nat.mod_lt _ (by decide)⟩

/-- The word of component `j` of a physical cell in a buffer that interleaves `c`
components. -/
def slot (c : ℕ) (i : Fin (w*1024)) (j : ℕ) : ℕ := (i.val/1024*c+j)*1024+i.val%1024

/-- The spectrum of one row of the product for one stored vector. -/
def spectrum {q : ℕ} [Fact q.Prime] (tab : Table q) (t : Secret w)
    (v : Generated.Coordinates w) (i : Fin w) (k : Fin 1024) : ZMod q :=
  Table.inner (fun u ↦ secretSlot t tab i u k.rev)
    (fun u ↦ tab.transform (polys q v (.inl u)) k) (tab.transform (polys q v (.inr i)) k)

/-- The image limb of a physical cell is a coefficient of the restored product row. -/
theorem cell {q : ℕ} [Fact q.Prime] (tab : Table q) (t : Secret w)
    (v : Generated.Coordinates w) (i : Fin (w*1024)) :
    imageLimb tab t v (Gates.cellOrder w i) =
      ((tab.restore (spectrum tab t v (row i))).coeffs (coeff i)).val := by
  simp only [imageLimb,limbAt,coeffOrder,Gates.cellOrder,Function.comp_apply,
    Equiv.trans_apply,Equiv.symm_apply_apply,flatVec]
  rfl

/-- An image limb is a canonical residue. -/
theorem limb_lt {q : ℕ} [Fact q.Prime] (tab : Table q) (t : Secret w)
    (v : Generated.Coordinates w) (i) : imageLimb tab t v i < q := by
  unfold imageLimb limbAt
  exact ZMod.val_lt _

/-- The upper block of the transformed components of one limb, as the right operand
of the product reads it. -/
def Upper {q : ℕ} [Fact q.Prime] (src : Buffer) (M : Mem) (tab : Table q)
    (v : Fin c → Generated.Coordinates w) : Prop :=
  ∀ (u : Fin 136) (j : Fin c) (k : Fin 1024),
    src.initialized M 4 ((u.val*c+j.val)*1024+k.val)
      (tab.transform (polys q (v j) (.inl u)) k).val

/-- The lower block of the transformed components of one limb, as the addend of the
product reads it. -/
def Lower {q : ℕ} [Fact q.Prime] (src : Buffer) (M : Mem) (tab : Table q)
    (v : Fin c → Generated.Coordinates w) : Prop :=
  ∀ (i : Fin w) (j : Fin c) (k : Fin 1024),
    src.initialized M 4 ((i.val*c+j.val)*1024+k.val)
      (tab.transform (polys q (v j) (.inr i)) k).val

/-- The words that the inverse grid leaves in one limb: the image limb of every
stored vector at its component of every physical cell. -/
def Stored {q : ℕ} [Fact q.Prime] (dst : Buffer) (M : Mem) (tab : Table q)
    (t : Secret w) (v : Fin c → Generated.Coordinates w) : Prop :=
  ∀ (i : Fin (w*1024)) (j : Fin c),
    dst.initialized M 4 (slot c i j.val) (imageLimb tab t (v j) (Gates.cellOrder w i))

/-- The words of the product of one limb before the inverse grid. -/
def Spectra {q : ℕ} [Fact q.Prime] (dst : Buffer) (M : Mem) (tab : Table q)
    (t : Secret w) (v : Fin c → Generated.Coordinates w) : Prop :=
  ∀ (i : Fin w) (j : Fin c) (k : Fin 1024),
    dst.initialized M 4 ((i.val*c+j.val)*1024+k.val) (spectrum tab t (v j) i k).val

/-- The conjugate product with accumulation stores the spectra of the images of all
stored vectors of both primes. -/
theorem product (b : Product.Batch w 136 c 2) (h : b.Ready) (op : b.op = .conjugate)
    (opR : b.opR = .direct) (acc : b.acc = true) {t : Secret w}
    (v₀ v₁ : Fin c → Generated.Coordinates w)
    (hT₀ : SecretWords (b.left.buf 0) b.job.prog.init mainTable t)
    (hT₁ : SecretWords (b.left.buf 1) b.job.prog.init auxTable t)
    (hP₀ : Upper (b.right.buf 0) b.job.prog.init mainTable v₀)
    (hP₁ : Upper (b.right.buf 1) b.job.prog.init auxTable v₁)
    (hA₀ : Lower (b.add.buf 0) b.job.prog.init mainTable v₀)
    (hA₁ : Lower (b.add.buf 1) b.job.prog.init auxTable v₁) :
    Maximum.Executes b.job.prog b.job.visible (fun z =>
      Spectra (b.dst.buf 0) z.mem mainTable t v₀ ∧
      Spectra (b.dst.buf 1) z.mem auxTable t v₁) := by
  have rev (k : Fin 1024) : k.rev.val = 1023-k.val := by rw [Fin.val_rev]; omega
  refine (b.pair h (fun i u k => secretSlot t mainTable i u k.rev)
    (fun i u k => secretSlot t auxTable i u k.rev)
    (fun u j k => mainTable.transform (polys 2013265921 (v₀ j) (.inl u)) k)
    (fun u j k => auxTable.transform (polys 1811939329 (v₁ j) (.inl u)) k)
    (fun i j k => mainTable.transform (polys 2013265921 (v₀ j) (.inr i)) k)
    (fun i j k => auxTable.transform (polys 1811939329 (v₁ j) (.inr i)) k)
    (fun i u k => ?_) (fun i u k => ?_) (fun u j k => ?_) (fun u j k => ?_)
    (fun _ i j k => hA₀ i j k) (fun _ i j k => hA₁ i j k)).map ?_
  · rw [op,Product.index_conjugate,← rev]
    exact hT₀ i u k.rev
  · rw [op,Product.index_conjugate,← rev]
    exact hT₁ i u k.rev
  · rw [opR,Product.index_direct]
    exact hP₀ u j k
  · rw [opR,Product.index_direct]
    exact hP₁ u j k
  rintro z ⟨lo,hi⟩
  simp only [acc,↓reduceIte] at lo hi
  exact ⟨lo,hi⟩

/-- The paired inverse grid over the `w*c` rows of the product restores the image
limbs of every stored vector of both primes. -/
theorem restore (pos : 0 < c) {t : Secret w} {v₀ v₁ : Fin c → Generated.Coordinates w}
    {lo hi : Buffer} {M : Mem}
    (outLo : Spectra lo M mainTable t v₀) (outHi : Spectra hi M auxTable t v₁)
    (n : Ntt.Pair (w*c)) (ready : n.Ready false)
    (feedLo : lo.Feeds M n.lo.src (n.start false) 4 (w*c*1024) 0 0)
    (feedHi : hi.Feeds M n.hi.src (n.start false) 4 (w*c*1024) 0 0) :
    ∃ s, Result (Ntt.machine (w*c) 2 n.packed n.heap false) s ∧
      Stored n.lo.dst s.mem mainTable t v₀ ∧ Stored n.hi.dst s.mem auxTable t v₁ := by
  have rowLt (r : Fin (w*c)) : r.val/c < w := Nat.div_lt_of_lt_mul
    (Nat.mul_comm w c ▸ r.isLt)
  have split (r : Fin (w*c)) : r.val/c*c+r.val%c = r.val := Nat.div_add_mod' _ _
  have inside (r : Fin (w*c)) (k : Fin 1024) : r.val*1024+k.val < w*c*1024 := by
    have := r.isLt; have := k.isLt; omega
  obtain ⟨s,run,a,d⟩ := n.inverse ready
    (fun r k => spectrum mainTable t (v₀ ⟨r.val%c,Nat.mod_lt _ pos⟩) ⟨r.val/c,rowLt r⟩ k)
    (fun r k => spectrum auxTable t (v₁ ⟨r.val%c,Nat.mod_lt _ pos⟩) ⟨r.val/c,rowLt r⟩ k)
    (fun r k => feedLo.atZero (inside r k) (by
      have e := outLo ⟨r.val/c,rowLt r⟩ ⟨r.val%c,Nat.mod_lt _ pos⟩ k
      rwa [split r] at e))
    (fun r k => feedHi.atZero (inside r k) (by
      have e := outHi ⟨r.val/c,rowLt r⟩ ⟨r.val%c,Nat.mod_lt _ pos⟩ k
      rwa [split r] at e))
  have place (i : Fin (w*1024)) (j : Fin c) : (row i).val*c+j.val < w*c := by
    have := (row i).isLt
    have := j.isLt
    calc (row i).val*c+j.val < ((row i).val+1)*c := by rw [Nat.succ_mul]; omega
      _ ≤ w*c := Nat.mul_le_mul_right c (by omega)
  have quot (i : Fin (w*1024)) (j : Fin c) : ((row i).val*c+j.val)/c = (row i).val := by
    rw [Nat.add_comm,Nat.add_mul_div_right _ _ pos,Nat.div_eq_of_lt j.isLt,Nat.zero_add]
  have rem (i : Fin (w*1024)) (j : Fin c) : ((row i).val*c+j.val)%c = j.val := by
    rw [Nat.add_comm,Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt j.isLt]
  refine ⟨s,run,fun i j => ?_,fun i j => ?_⟩
  · have e := a ⟨(row i).val*c+j.val,place i j⟩ (coeff i)
    rw [cell mainTable t (v₀ j) i]
    simp only [quot,rem] at e
    exact e
  · have e := d ⟨(row i).val*c+j.val,place i j⟩ (coeff i)
    rw [cell auxTable t (v₁ j) i]
    simp only [quot,rem] at e
    exact e

/-- The product grid and then the inverse transform grid store both limbs of the
image of every stored vector in the physical order of the cells. -/
theorem image (b : Product.Batch w 136 c 2) (h : b.Ready) (op : b.op = .conjugate)
    (opR : b.opR = .direct) (acc : b.acc = true) {t : Secret w}
    (v₀ v₁ : Fin c → Generated.Coordinates w)
    (hT₀ : SecretWords (b.left.buf 0) b.job.prog.init mainTable t)
    (hT₁ : SecretWords (b.left.buf 1) b.job.prog.init auxTable t)
    (hP₀ : Upper (b.right.buf 0) b.job.prog.init mainTable v₀)
    (hP₁ : Upper (b.right.buf 1) b.job.prog.init auxTable v₁)
    (hA₀ : Lower (b.add.buf 0) b.job.prog.init mainTable v₀)
    (hA₁ : Lower (b.add.buf 1) b.job.prog.init auxTable v₁) :
    Maximum.Executes b.job.prog b.job.visible (fun z => ∀ n : Ntt.Pair (w*c),
      n.Ready false →
      (b.dst.buf 0).Feeds z.mem n.lo.src (n.start false) 4 (w*c*1024) 0 0 →
      (b.dst.buf 1).Feeds z.mem n.hi.src (n.start false) 4 (w*c*1024) 0 0 →
      ∃ s, Result (Ntt.machine (w*c) 2 n.packed n.heap false) s ∧
        Stored n.lo.dst s.mem mainTable t v₀ ∧ Stored n.hi.dst s.mem auxTable t v₁) :=
  (product b h op opR acc v₀ v₁ hT₀ hT₁ hP₀ hP₁ hA₀ hA₁).map fun _ out n ready lo hi =>
    restore h.cols_pos out.1 out.2 n ready lo hi

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.ProposalImage

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetPublish

/-!
# The published rows of all coefficients of `gadget_kernel`

The leaders of different coefficients store different rows. One memory
therefore holds the published rows of every coefficient at once.

* The work buffer holds the residues of the digits. Word `Post.first+k+1024*i`
  belongs to row `i` of coefficient `k`.
* The output holds the sums of the digits with the perturbation. Word
  `Entry.rows+k+1024*i` belongs to row `i` of coefficient `k`.

Words outside the 31 rows hold zero. The published rows of a coefficient
depend only on the bytes that its leader owns.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.Trapdoor.MP12 (ZV)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open Entry (Params Id coeff lane)

variable {p : Params} {a : Values}

/-- The word at index `j` of an array whose rows start at word `base`. Row `i`
of coefficient `k` is word `base+k+1024*i`. Words outside the 31 rows are zero. -/
private def cell (base : ℕ) (g : ℕ → Fin 31 → ℕ) (j : ℕ) : ℕ :=
  if h : base ≤ j ∧ (j-base)/1024 < 31 then g ((j-base)%1024) ⟨(j-base)/1024,h.2⟩ else 0

private theorem cell_row (base : ℕ) (g : ℕ → Fin 31 → ℕ) {k : ℕ} (hk : k < 1024)
    (i : Fin 31) : cell base g (base+k+1024*i.val) = g k i := by
  have hi := i.isLt
  have row : (base+k+1024*i.val-base)/1024 = i.val := by omega
  have col : (base+k+1024*i.val-base)%1024 = k := by omega
  unfold cell
  rw [dite_eq_left ⟨by omega,by omega⟩]
  congr 1
  exact Fin.ext row

/-- The residues of the digits of all coefficients. -/
private def residues (z : ℕ → ZV 31) : ℕ → Fin 31 → ℕ :=
  fun k i => (z k i % 2013265921).toNat

/-- The sums of the digits of all coefficients with the perturbation. -/
private def sums (a : Values) (z : ℕ → ZV 31) : ℕ → Fin 31 → ℕ :=
  fun k i => (ofInt 64 (z k i)+a.noise (Entry.rows+k+1024*i.val)) % 2^64

/-- The memory that holds the published rows of all coefficients: the image of
the residues on the allocation of the work buffer and the image of the sums on
every other allocation. -/
private def memory (p : Params) (a : Values) (z : ℕ → ZV 31) : Mem
  | .heap s b =>
    if s = p.work.slot then p.work.image 4 (cell Post.first (residues z)) (.heap s b)
    else p.out.image 8 (cell Entry.rows (sums a z)) (.heap s b)
  | _ => .leftover

/-- One memory holds the published rows of every coefficient. -/
theorem image (sep : Space.Separate p) (a : Values) (z : ℕ → ZV 31) :
    ∃ N : Mem, ∀ k < Entry.degree, Published p a k (z k) N := by
  refine ⟨memory p a z,fun k hk i => ⟨?_,?_⟩⟩
  · have value := cell_row Post.first (residues z) hk i
    have h := Buffer.readImage (p := p.work) (M := memory p a z) (w := 4)
      (f := cell Post.first (residues z)) (i := Post.first+k+1024*i.val)
      (by
        rw [value]
        change (z k i % 2013265921).toNat < 2^(8*4)
        omega)
      (by
        rintro l ⟨j,_,rfl⟩
        exact ite_eq_left rfl)
    rw [value] at h
    exact h
  · have value := cell_row Entry.rows (sums a z) hk i
    have h := Buffer.readImage (p := p.out) (M := memory p a z) (w := 8)
      (f := cell Entry.rows (sums a z)) (i := Entry.rows+k+1024*i.val)
      (by
        rw [value]
        exact Nat.mod_lt _ (Nat.two_pow_pos _))
      (by
        rintro l ⟨j,_,rfl⟩
        exact ite_eq_right (Ne.symm sep.work_out))
    rw [value] at h
    exact h

/-- The published rows of a coefficient depend only on the bytes that its
leader owns. -/
theorem Published.read {k : ℕ} {z : ZV 31} {N M : Mem} (e : Published p a k z N)
    (hk : k < 8*p.blocks) (same : ∀ (t : Entry.Id p) l, Space.published t l → M l = N l) :
    Published p a k z M := by
  obtain ⟨t,ht,lead⟩ := Broadcast.exists_lane (p := p) hk (by decide : 0 < 8)
  obtain rfl : coeff t = k := ht
  intro i
  obtain ⟨work,out⟩ := e i
  refine ⟨⟨work.1,fun c hc => ?_⟩,⟨out.1,fun c hc => ?_⟩⟩
  · exact (same t _ ⟨lead,i.val,i.isLt,.inl ⟨c,hc,rfl⟩⟩).trans (work.2 c hc)
  · exact (same t _ ⟨lead,i.val,i.isLt,.inr ⟨c,hc,rfl⟩⟩).trans (out.2 c hc)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetPublish

/-!
# A common output image for all coefficients and residue planes
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

open SigabaNeo.Lattices.Trapdoor.MP12 (ZV)
open Entry (Params Id coeff lane)
open WorkLayout (pitch)

variable {p : Params} {a : Values} {w : ℕ}

/-- The word at index `j` of an array whose rows start at word `base`. Row `i`
of coefficient `k` is word `base+k+1024*i`. Words outside the requested rows are zero. -/
private def cell (base : ℕ) (g : ℕ → Fin w → ℕ) (j : ℕ) : ℕ :=
  if h : base ≤ j ∧ (j-base)/1024 < w then g ((j-base)%1024) ⟨(j-base)/1024,h.2⟩ else 0

private theorem cell_row (base : ℕ) (g : ℕ → Fin w → ℕ) {k : ℕ} (hk : k < 1024)
    (i : Fin w) : cell base g (base+k+1024*i.val) = g k i := by
  have hi := i.isLt
  have row : (base+k+1024*i.val-base)/1024 = i.val := by omega
  have col : (base+k+1024*i.val-base)%1024 = k := by omega
  unfold cell
  rw [dite_eq_left ⟨by omega,by omega⟩]
  congr 1
  exact Fin.ext row

/-- The base of each plane comes from the same pitch as the kernel. -/
private def plane (p : Params) (z : ℕ → ZV p.width) (j : ℕ) : ℕ → ℕ :=
  cell ((2+j)*pitch p.base p.width)
    (fun k i => (z k i % Roots.modulus (decide (j = 1))).toNat)

private def residues (p : Params) (z : ℕ → ZV p.width) (n : ℕ) : ℕ :=
  if n < 3*pitch p.base p.width then plane p z 0 n else plane p z 1 n

private theorem residue_at (z : ℕ → ZV p.width) {k j : ℕ} (hk : k < 1024)
    (i : Fin p.width) (hj : j < Recovery.corrections p.base p.width) :
    residues p z (Post.index p k i.val j) = (z k i % Roots.modulus (decide (j = 1))).toNat := by
  have e : residues p z (Post.index p k i.val j) = plane p z j (Post.index p k i.val j) := by
    have := Post.count p.base p.width
    have := WorkLayout.planes_le p.base p.width
    have := i.isLt
    have lt : j < 2 := by omega
    interval_cases j
    · exact ite_eq_left (by unfold Post.index; omega)
    · exact ite_eq_right (by unfold Post.index; omega)
  rw [e]
  exact cell_row _ (fun k i => (z k i % Roots.modulus (decide (j = 1))).toNat) hk i

/-- The sums of the digits of all coefficients with the perturbation. -/
private def sums (a : Values) (z : ℕ → ZV w) : ℕ → Fin w → ℕ :=
  fun k i => (ofInt 64 (z k i)+a.noise (Entry.rows+k+1024*i.val)) % 2^64

/-- The memory that holds the published rows of all coefficients: the image of
the residues on the allocation of the work buffer and the image of the sums on
every other allocation. -/
private def memory (p : Params) (a : Values) (z : ℕ → ZV p.width) : Mem
  | .heap s b =>
    if s = p.work.slot then p.work.image 4 (residues p z) (.heap s b)
    else p.out.image 8 (cell Entry.rows (sums a z)) (.heap s b)
  | _ => .leftover

/-- One memory holds the published rows of every coefficient. -/
theorem image (sep : Space.Separate p) (a : Values) (z : ℕ → ZV p.width) :
    ∃ N : Mem, ∀ k < Entry.degree, Published p a k (z k) N := by
  refine ⟨memory p a z,fun k hk i => ⟨?_,?_⟩⟩
  · intro j hj
    have value := residue_at z hk i hj
    have h := Buffer.readImage (p := p.work) (M := memory p a z) (w := 4)
      (f := residues p z) (i := Post.index p k i.val j)
      (by
        rw [value]
        unfold Roots.modulus
        split <;> omega)
      (by
        rintro l ⟨b,_,rfl⟩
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
theorem Published.read {k : ℕ} {z : ZV p.width} {N M : Mem} (e : Published p a k z N)
    (hk : k < 8*p.blocks) (same : ∀ (t : Entry.Id p) l, Space.published t l → M l = N l) :
    Published p a k z M := by
  obtain ⟨t,ht,lead⟩ := Broadcast.exists_lane (p := p) hk (by decide : 0 < 8)
  obtain rfl : coeff t = k := ht
  intro i
  obtain ⟨work,out⟩ := e i
  refine ⟨?_,⟨out.1,fun c hc => ?_⟩⟩
  · intro j hj
    refine ⟨(work j hj).1,fun c hc => ?_⟩
    exact (same t _ ⟨lead,i.val,i.isLt,.inl ⟨j,hj,c,hc,rfl⟩⟩).trans ((work j hj).2 c hc)
  · exact (same t _ ⟨lead,i.val,i.isLt,.inr ⟨c,hc,rfl⟩⟩).trans (out.2 c hc)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

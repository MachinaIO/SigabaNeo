import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Reply
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Handoff

/-!
# Inputs of the last launch assembled from the three arrays

Rows of the proposal and of the inverse product have the same order.
Only the last `w` signed rows and the status word of the gadget launch
pass through the intervening transforms to the last launch. A profile
with two corrections also reads the inverse product modulo the second
prime, one workspace stride after the first.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Finish

open SigabaNeo.Lattices.RingMatrix (reduce)
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile Transform WorkLayout
open scoped SigabaNeo.Lattices.GPU.Trapdoor.Profile

noncomputable section

variable {b w : ℕ}

/-- The polynomial from which the correction words of row `r` are read. -/
def correction (t : Secret w) (z : Digits w) (r : Fin 136) :=
  mainTable.combine (fun j => reduce 1024 2013265921 (t j r))
    (readMod (ι := Fin w) (N := 1024) 2013265921 z) 0

/-- The same polynomial modulo the second prime. -/
def auxCorrection (t : Secret w) (z : Digits w) (r : Fin 136) :=
  auxTable.combine (fun j => reduce 1024 1811939329 (t j r))
    (readMod (ι := Fin w) (N := 1024) 1811939329 z) 0

variable {t : Secret w} {x : Generated.Coordinates w} {ds : Option (Digits w)}
  {z : Digits w} {draw work out : Buffer} {heap : List Alloc} {M : Mem}

private def values (x : Generated.Coordinates w) (t : Secret w) (z : Digits w)
    (ds : Option (Digits w)) : Data where
  status := if ds.isSome then 0 else 1
  proposal := proposalWord x
  upper i :=
    let rk : Fin 136 × Fin 1024 := finProdFinEquiv.symm (Fin.ofNat _ i)
    (correction t z rk.1).coeffs rk.2
  aux i :=
    let rk : Fin 136 × Fin 1024 := finProdFinEquiv.symm (Fin.ofNat _ i)
    (auxCorrection t z rk.1).coeffs rk.2

private theorem position_eq (r : Fin 136) (k : Fin 1024) :
    (offset (w := w) (.inl r) k).val = r.val*1024+k.val := by
  rw [upper_val]; omega

private theorem proposal (r : Fin 136) (k : Fin 1024) :
    (values x t z ds).proposal (r.val*1024+k.val) =
      x (Fintype.equivFin _ (Sum.inl r,k)) := by
  simp only [values,← position_eq (w := w),proposalWord_at,atOffset]

private theorem atIndex (r : Fin 136) (k : Fin 1024) :
    Fin.ofNat (136*1024) (r.val*1024+k.val) = finProdFinEquiv (r,k) := by
  apply Fin.ext
  rw [Fin.val_ofNat,finProdFinEquiv_apply_val,Nat.mod_eq_of_lt (by omega)]
  dsimp; omega

private theorem upper (r : Fin 136) (k : Fin 1024) :
    ((values x t z ds).upper (r.val*1024+k.val)).val = product t z r k := by
  simp only [values,atIndex,Equiv.symm_apply_apply]
  rfl

private theorem second (r : Fin 136) (k : Fin 1024) :
    ((values x t z ds).aux (r.val*1024+k.val)).val = auxiliary t z r k := by
  simp only [values,atIndex,Equiv.symm_apply_apply]
  rfl

private theorem splitIndex {i : ℕ} (hi : i < 139264) :
    ∃ r : Fin 136, ∃ k : Fin 1024, i = r.val*1024+k.val :=
  ⟨⟨i/1024,by omega⟩,⟨i%1024,by omega⟩,by dsimp; omega⟩

def Proposal (draw : Buffer) (M : Mem) (x : Generated.Coordinates w) : Prop :=
  ∀ r : Fin 136, ∀ k : Fin 1024, draw.initialized M 8 (r.val*1024+k.val)
    (ofInt 64 (x (Fintype.equivFin _ (Sum.inl r,k))))

def Products (work : Buffer) (M : Mem) (t : Secret w) (z : Digits w) : Prop :=
  ∀ r : Fin 136, ∀ k : Fin 1024, work.initialized M 4 (r.val*1024+k.val) (product t z r k)

/-- The product modulo the second prime, at the workspace stride of the profile. -/
def Residues (b : ℕ) (work : Buffer) (M : Mem) (t : Secret w) (z : Digits w) : Prop :=
  ∀ r : Fin 136, ∀ k : Fin 1024,
    work.initialized M 4 (pitch b w+(r.val*1024+k.val)) (auxiliary t z r k)

/-- The status and every signed lower word are taken from the earlier
gadget reply. On exhaustion, the product is ignored and all output words
are cleared. The second residue is required only with two corrections. -/
theorem assemble (h : Placement b w draw work out heap)
    (hp : Proposal draw (machine b w draw work out heap).init x)
    (hz : Products work (machine b w draw work out heap).init t z)
    (ha : Recovery.corrections b w ≠ 1 →
      Residues b work (machine b w draw work out heap).init t z)
    (good : ∀ d, ds = some d → z = d)
    (hs : out.initialized M 4 (ap w) (if ds.isSome then 0 else 1))
    (lo : Lower x ds out M)
    (carry : out.Feeds M out (machine b w draw work out heap).init 8 (w*1024) 139264 139264)
    (flag : out.Feeds M out (machine b w draw work out heap).init 4 1 (ap w) (ap w)) :
    ∃ s, Result (machine b w draw work out heap) s ∧ Matches out s.mem
      (Layout.encode (ds.map fun d => x + Recovery.outputCorrection b t d)) := by
  have ready : Ready b t x ds out (machine b w draw work out heap).init (values x t z ds) := by
    refine ⟨?_,?_,?_,?_,?_⟩
    · cases ds <;> simp [values]
    · intro r k
      rw [position_eq,proposal]
    · intro d hd r k
      rw [position_eq,upper,good d hd]
    · intro _ d hd r k
      rw [position_eq,second,good d hd]
    · intro d hd j k
      have pos : (offset (.inr j) k).val = 139264+(j.val*1024+k.val) := by
        rw [lower_val]; omega
      rw [pos]
      apply carry.read (by have := j.isLt; have := k.isLt; omega)
      rw [← pos]
      exact lo d hd j k
  refine reply ?_ ready
  refine ⟨h,flag.read (i := 0) (by decide) hs,?_,?_,?_⟩
  · intro _ i hi
    obtain ⟨r,k,rfl⟩ := splitIndex hi
    rw [proposal]
    exact hp r k
  · intro _ i hi
    obtain ⟨r,k,rfl⟩ := splitIndex hi
    rw [upper]
    exact hz r k
  · intro _ hc i hi
    obtain ⟨r,k,rfl⟩ := splitIndex hi
    rw [second]
    exact ha hc r k

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Finish

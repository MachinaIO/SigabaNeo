import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.InitDigits
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Advance
import SigabaNeoStd.Lattices.GPU.Trapdoor.Circuit.Advance
import SigabaNeoStd.Lattices.GPU.Trapdoor.Transform.Images

/-!
# Digit buffers and the 264-bit registers of the Fixed subcircuits
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Recovery WorkLayout

open Cslib SigabaNeo.Lattices.Trapdoor.MP12 Profile Transform
open SigabaNeo.Fixed.Unsigned (Context)
open scoped SigabaNeo.Lattices.Trapdoor.MP12.Profile

noncomputable section

variable {C : Context} {r : C.Input} {base w : ℕ} {work draw : Buffer} {heap : List Alloc}
  {v : Gates.DigitVector w} {pub : Public w} {t : Secret w}

structure Represents (base : ℕ) (work : Buffer) (M : Mem) (a : ℕ → Gates.DigitVector w)
    (bits : BitVec (264*(w*1024))) : Prop where
  fits : Planes.Fits a
  reg : bits = Gates.vectorBits 264 (Planes.unpack a)
  arrays : ∀ i : Fin (w*1024), ∀ j < 11, let x := a j (Gates.cellOrder w i)
    work.initialized M 4 (address i.val j) (residue x 2013265921) ∧
    work.initialized M 4 (address i.val j+pitch base w) (residue x 1811939329)

/-- The memory left by init_digits_kernel. No circuit register is mentioned. -/
theorem Init.physical {src : ℕ → ℤ} (h : Init.Input base w draw work heap src)
    (hv : ∀ i : Fin (w*1024), src i.val = v (Gates.cellOrder w i))
    (lim : ∀ i, |v i| ≤ 2^(44+Decision.shift base)) :
    ∃ z, Result (Init.machine base w draw work heap) z ∧
      Represents base work z.mem (Planes.initial v (Decision.shift base))
        (Gates.vectorBits 264 (Planes.unpack (Planes.initial v (Decision.shift base)))) := by
  obtain ⟨z,ho⟩ := Init.execute h
  refine ⟨z,ho.finished,Planes.fits_initial (Decision.shift_le base) lim,
    rfl,?_⟩
  intro i j hj
  have H := digits ho i.isLt hj
  have eq : Init.initial (Decision.shift base) src i.val j = Planes.initial v (Decision.shift base) j (Gates.cellOrder w i) := by
    simp only [Init.initial,Planes.initial,hv i]
  rw [eq] at H
  exact H

theorem Init.vector {src : ℕ → ℤ} (h : Init.Input base w draw work heap src)
    (hv : ∀ i : Fin (w*1024), src i.val = v (Gates.cellOrder w i))
    {a : Gates.VectorReg C 80 w} (ha : a.bits r = Gates.vectorBits 80 v)
    (lim : ∀ i, |v i| ≤ 2^(44+Decision.shift base)) :
    ∃ z, Result (Init.machine base w draw work heap) z ∧
      Represents base work z.mem (Planes.initial v (Decision.shift base)) ((Gates.initialVector base a).bits r) := by
  obtain ⟨z,hz,rep⟩ := Init.physical h hv lim
  exact ⟨z,hz,rep.fits,Gates.initialVector_eq ha lim,rep.arrays⟩

def Advance.Products.ofGram (f : Advance.Products) (t : Secret w) (a : ℕ → Gates.DigitVector w) :=
  ∀ i : Fin (w*1024), ∀ j < 11,
    (f.main i.val j).val = planeLimb mainTable (gramSlot t)
      (Planes.residues a j 2013265921) (Gates.cellOrder w i) ∧
    (f.aux i.val j).val = planeLimb auxTable (auxiliary t)
      (Planes.residues a j 1811939329) (Gates.cellOrder w i)

private theorem agree {f : Advance.Products} (h : Generated base pub t)
    {a : ℕ → Gates.DigitVector w} (hp : f.ofGram t a) (i : Fin (w*1024)) (j : ℕ) :
    f.next i.val j = Planes.advance (flatFin (rowX t)) a j (Gates.cellOrder w i) := by
  have eq : Planes.input (f.coeff i.val) =
      Planes.input (Planes.recovered (flatFin (rowX t)) a (Gates.cellOrder w i)) := by
    funext k
    rw [← Transform.plane_eq h]
    unfold Planes.input
    split
    · rename_i hk
      rw [Advance.Products.coeff,Transform.plane,(hp i k hk).1,(hp i k hk).2]
    · rfl
  have e : Planes.acc (f.coeff i.val) =
      Planes.acc (Planes.recovered (flatFin (rowX t)) a (Gates.cellOrder w i)) := by
    funext k
    induction k with
    | zero => simp only [Planes.acc,eq]
    | succ k ih => simp only [Planes.acc,eq,ih]
  simp only [Advance.Products.next,Planes.advance,Planes.stored,Planes.word,Planes.digit,e]
  rfl

/-- The memory left by the advance kernel. No circuit register is mentioned. -/
theorem Advance.physical {f : Advance.Products} (h : Generated base pub t)
    (ha : Advance.Input base w work heap f) {k : ℕ}
    (hp : f.ofGram t (Planes.state (flatFin (rowX t)) (Decision.shift base) v k))
    (lim : ∀ i, |v i| ≤ 2^(44+Decision.shift base)) :
    ∃ z, Result (Advance.machine base w work heap) z ∧
      Represents base work z.mem (Planes.state (flatFin (rowX t)) (Decision.shift base) v (k+1))
        (Gates.vectorBits 264
          (Planes.unpack (Planes.state (flatFin (rowX t)) (Decision.shift base) v (k+1)))) := by
  obtain ⟨z,ho⟩ := Advance.execute ha
  refine ⟨z,ho.finished,
    Planes.fits_state (rowBound_le h) (Decision.shift_le base) lim _,rfl,?_⟩
  intro i j hj
  have H := digits ho i.isLt hj
  rw [agree h hp i j] at H
  exact H

theorem Advance.vector {f : Advance.Products} (h : Generated base pub t)
    (ha : Advance.Input base w work heap f) {k : ℕ}
    (hp : f.ofGram t (Planes.state (flatFin (rowX t)) (Decision.shift base) v k))
    {g ga : Gates.Cache C w}
    (hg : g.bits r = Gates.tiles mainTable finProdFinEquiv (Gates.gramLimb 2013265921 t))
    (hd : ga.bits r = Gates.tiles auxTable finProdFinEquiv (Gates.gramLimb 1811939329 t))
    {y : Gates.VectorReg C 264 w} (hy : y.bits r = Gates.vectorBits 264
      (Planes.unpack (Planes.state (flatFin (rowX t)) (Decision.shift base) v k)))
    (lim : ∀ i, |v i| ≤ 2^(44+Decision.shift base)) :
    ∃ z, Result (Advance.machine base w work heap) z ∧
      Represents base work z.mem (Planes.state (flatFin (rowX t)) (Decision.shift base) v (k+1))
        ((Gates.advanceVector g ga y).bits r) := by
  obtain ⟨z,hz,rep⟩ := Advance.physical h ha hp lim
  exact ⟨z,hz,rep.fits,Gates.nextVector_eq h hg hd hy lim,rep.arrays⟩

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits

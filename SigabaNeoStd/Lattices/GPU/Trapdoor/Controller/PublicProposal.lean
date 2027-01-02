import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Towers
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Project

/-! # A proposal evaluated at every public modulus -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled Area

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000

variable {s : Shape} {u : Buffers} {B : Bank} {i j n z : ℕ} {t : Modulus}

def liftNTT (s : Shape) (t : Modulus) (i : ℕ) :=
  publicTransform s .sample true i t (left s 0) s.dim 1

def apProduct (s : Shape) (t : Modulus) (i : ℕ) :=
  publicProduct s i t (row s .sample i) (left s 0) (ap s i) 1 s.dim 1

def apNTT (s : Shape) (t : Modulus) (i : ℕ) :=
  publicTransform s .sample false i t (ap s i) 1 1

def publicOne (s : Shape) (u : Buffers) (t : Modulus) (i : ℕ) (B : Bank) :=
  let A := project s u t B
  let C := (liftNTT s t i).apply u A
  let D := (apProduct s t i).execute u 0 1 C
  (apNTT s t i).apply u D

def publicAll (s : Shape) (u : Buffers) (B : Bank) :=
  s.basis.zipIdx.foldl (fun b e => publicOne s u e.1 e.2 b) B

theorem leftPtr (s : Shape) (u : Buffers) (i : ℕ) :
    ptr u (left s i) = Launch.left s (u.addresses .sample) i := (Nat.add_assoc ..).symm

theorem apPtr (s : Shape) (u : Buffers) (i : ℕ) :
    ptr u (ap s i) = (u.addresses .sample).draw+s.ap+8*i*s.n := (Nat.add_assoc ..).symm

theorem dim_pos (h : s.Valid) : 0 < s.dim :=
  lt_of_lt_of_le h.m_range.1 (Nat.le_add_right ..)

theorem lift_valid (h : Setup s .sample u) (g : Tower s t i) : (liftNTT s t i).Valid u := by
  refine public_valid h g ?_ (by decide) (.inl (show 3 ≠ 7 by decide)) rfl
  rw [extent_dense _ _ _ (dim_pos h.shape)]
  simpa only [Nat.one_mul] using h.liftWindow

theorem ap_valid (h : Setup s .sample u) (g : Tower s t i) : (apNTT s t i).Valid u := by
  refine public_valid h g ?_ (by decide) (.inl (show 3 ≠ 7 by decide)) rfl
  rw [extent_dense _ _ _ (by decide), Nat.mul_one]
  exact h.apWindow g.index

theorem product_valid (h : Setup s .sample u) (g : Tower s t i) :
    (apProduct s t i).Part u 0 1 := by
  have win : Window u (ap s i) 8 (extent 8 s.n 1 1) := by
    rw [extent_dense _ _ _ (by decide), Nat.mul_one]
    exact h.apWindow g.index
  refine public_part h g (by decide) ⟨dim_pos h.shape,h.shape.dim⟩ (by decide)
    (h.rowWindow g.index (dim_pos h.shape) le_rfl) h.liftWindow win rfl
    (.inl (show 3 ≠ 7 by decide)) (.inr (.inl ?_))
  rw [extent_dense _ _ _ (by decide), Nat.mul_one]
  exact (ap_end s g.index).trans ((v_le s).trans (Nat.le_add_right ..))

theorem publicOne_run (h : Setup s .sample u) (g : Tower s t i)
    (fit : Launch.All SampleOp.sizes (Launch.proposeTower s (u.addresses .sample) t i)) (B : Bank) :
    Runs u SampleOp.artifact (Launch.proposeTower s (u.addresses .sample) t i) B
      (publicOne s u t i B) := by
  let A := project s u t B
  let C := (liftNTT s t i).apply u A
  let D := (apProduct s t i).execute u 0 1 C
  simp only [Launch.proposeTower,Launch.all_append,Launch.all_cons,Launch.all_nil,and_true] at fit
  have ptrEq : Launch.left s (u.addresses .sample) 0 = u.base 3+s.drawBytes := by
    simp only [Launch.left,Addresses.work,Buffers.addresses,Shape.left,Nat.mul_zero,Nat.zero_mul,
      Nat.add_zero]
  have ft := fit.1.1.1
  rw [ptrEq] at ft
  have first := project_run h (g.valid h.shape) ft B
  have f := (lift_valid h g).sampleRuns A
  have mul := public_run h.shape (product_valid h g) C SampleOp.common SampleOp.artifact
    (fun _ => rfl)
  have inv := (ap_valid h g).sampleRuns D
  rw [liftNTT,public_calls,leftPtr] at f
  rw [Key.rowPtr,leftPtr,apPtr] at mul
  rw [apNTT,public_calls,apPtr] at inv
  unfold Launch.proposeTower
  dsimp only
  rw [ptrEq] at f mul ⊢
  exact ((((Runs.one first).append f).append (.one mul)).append inv)

theorem publicAll_run (h : Setup s .sample u)
    (fit : Launch.All SampleOp.sizes
      (s.basis.zipIdx.flatMap fun (t,i) => Launch.proposeTower s (u.addresses .sample) t i))
    (B : Bank) :
    Runs u SampleOp.artifact
      (s.basis.zipIdx.flatMap fun (t,i) => Launch.proposeTower s (u.addresses .sample) t i) B
      (publicAll s u B) :=
  Runs.towers (P:=fun _ _ => True) (update:=publicOne s u) trivial fit
    (fun _ _ g f b _ => ⟨publicOne_run h g f b,trivial⟩)

end SigabaNeo.Lattices.GPU.Trapdoor.Driver.Sample

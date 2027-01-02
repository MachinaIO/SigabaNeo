import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Views
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Transform
import SigabaNeoStd.Lattices.GPU.Trapdoor.Controller.Windows

/-! # The two signed limbs and the one-limb fast paths -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Driver

open PtxSym
open PtxSym.Block hiding Span
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Compiled Area

set_option maxRecDepth 24000
set_option maxHeartbeats 3500000


def smallTransform (s : Shape) (m : Role) (forward : Bool) (rows count : ℕ)
    (src dst : ℕ → Span) (first := 0) : Fourier :=
  ⟨s,m,forward,4,rows,1,count,fun i => first+i,fun i => Launch.scratch (first+i),
    fun i => src (first+i),fun i => dst (first+i)⟩

theorem small_calls (s : Shape) (m : Role) (f : Bool) (n cnt : ℕ)
    (x y : ℕ → Span) (first : ℕ) (u : Buffers) {κ : Type} (common : Shared → κ) :
    (smallTransform s m f n cnt x y first).calls u common =
      Launch.ntt s (u.addresses m) common f n cnt (nativePair u x) (nativePair u y) first := rfl

variable {s : Shape} {u : Buffers} {m : Role} {x y d : ℕ → Span}
  {a b : Span} {n cnt first r k c : ℕ} {f : Bool} {op : Launch.Op} {tr : Bool}
  {extra : Option (ℕ → Span)}

theorem scratch_modulus (z : ℕ) : 0 < Launch.scratch z ∧ Launch.scratch z < 2^64 := by
  unfold Launch.scratch; split <;> decide

theorem small_valid (h : Setup s m u) (hn : 0 < n)
    (count : 0 < cnt ∧ first+cnt ≤ 2)
    (src : ∀ j < cnt, Window u (x (first+j)) 4 (4*s.n*n))
    (dst : ∀ j < cnt, Window u (y (first+j)) 4 (4*s.n*n))
    (key : ∀ j < cnt, (y (first+j)).slot ≠ m.keySlot ∨ s.row ≤ (y (first+j)).start)
    (output : ∀ j < cnt, isWritableAllocIdx 1 (y (first+j)).slot)
    (disjoint : ∀ j < cnt, ∀ l < cnt, j ≠ l →
      apart (y (first+j)) (4*s.n*n) (y (first+l)) (4*s.n*n))
    (aliasing : ∀ j < cnt, ∀ l < cnt, (j = l ∧ y (first+j) = x (first+l)) ∨
      apart (y (first+j)) (4*s.n*n) (x (first+l)) (4*s.n*n)) :
    (smallTransform s m f n cnt x y first).Valid u := by
  have lim : n < 2^64 := by
    have lt := (src _ count.1).less h.valid
    exact (Nat.le_mul_of_pos_left _ (Nat.mul_pos (by decide) h.shape.n_pos)).trans_lt lt
  have e : (smallTransform s m f n cnt x y first).len = 4*s.n*n :=
    extent_dense _ _ _ hn
  refine ⟨h,Or.inl rfl,⟨count.1,show cnt ≤ 16 by omega⟩,show 0 < 1 by decide,
    degree_bound h.shape (show 4 ≤ 8 by decide) (show 1 ≤ 64 by decide),lim,?_,
    fun z _ => (scratch_modulus _).2,?_,?_,key,output,?_,?_⟩
  · intro j hj; change j < cnt at hj; change first+j < s.count+2; omega
  · rw [e]; exact src
  · rw [e]; exact dst
  · rw [e]; exact disjoint
  · rw [e]; exact aliasing

theorem in_place (h : Setup s m u) (hn : 0 < n)
    (count : 0 < cnt ∧ first+cnt ≤ 2)
    (src : ∀ j < 2, Window u (x j) 4 (4*s.n*n))
    (key : ∀ j < 2, (x j).slot ≠ m.keySlot ∨ s.row ≤ (x j).start)
    (output : ∀ j < 2, isWritableAllocIdx 1 (x j).slot)
    (free : (x 0).start + 4*s.n*n ≤ (x 1).start) :
    (smallTransform s m f n cnt x x first).Valid u := by
  have miss (j : ℕ) (hj : j < cnt) (l : ℕ) (hl : l < cnt) (ne : j ≠ l) :
      apart (x (first+j)) (4*s.n*n) (x (first+l)) (4*s.n*n) := by
    rcases (show (first+j=0 ∧ first+l=1) ∨ (first+j=1 ∧ first+l=0) by omega) with
      ⟨a,b⟩|⟨a,b⟩ <;> rw [a,b]
    · exact .inr (.inl free)
    · exact .inr (.inr free)
  refine small_valid h hn count (fun j hj => src _ (by omega)) (fun j hj => src _ (by omega))
    (fun j hj => key _ (by omega)) (fun j hj => output _ (by omega)) miss ?_
  intro j hj l hl
  by_cases eq : j = l
  · subst l; exact .inl ⟨rfl,rfl⟩
  · exact .inr (miss j hj l hl eq)

theorem signed_valid (h : Setup s m u) (count : cnt ≤ 2)
    (hr : 0 < r ∧ r < 2^32) (hk : 0 < k ∧ k < 2^32) (hc : 0 < c ∧ c < 2^32)
    (lhs : ∀ z < cnt, Window u (x z) 4 (4*s.n*(r*k)))
    (rhs : ∀ z < cnt, Window u (y z) 4 (4*s.n*(k*c)))
    (out : ∀ z < cnt, Window u (d z) 4 (4*s.n*(r*c)))
    (acc : ∀ z < cnt, extra.isSome → Window u (extra.getD d z) 4 (4*s.n*(r*c)))
    (allow : ∀ z < cnt, isWritableAllocIdx 1 (d z).slot)
    (distinct : (d 0).start+4*s.n*(r*c) ≤ (d 1).start)
    (apartX : ∀ z < cnt, ∀ l < cnt, apart (d z) (4*s.n*(r*c)) (x l) (4*s.n*(r*k)))
    (apartY : ∀ z < cnt, ∀ l < cnt, apart (d z) (4*s.n*(r*c)) (y l) (4*s.n*(k*c)))
    (apartA : ∀ z < cnt, ∀ l < cnt, extra.isSome →
      apart (d z) (4*s.n*(r*c)) (extra.getD d l) (4*s.n*(r*c))) :
    (signed s cnt x y d r k c op tr extra).Valid u := by
  have l : s.n < 2^32 := by have := h.shape.n_le; omega
  refine ⟨h.valid,hr.2,hk,hc,⟨h.shape.n_pos,l⟩,show cnt ≤ 16 by omega,
    fun z _ => scratch_modulus z,fun z hz => signed_mu s z (lt_of_lt_of_le hz count),
    fun z hz => Operand.dense h.valid (.inl rfl) h.shape.n_pos hr.1 hk.1 rfl (lhs z hz),
    fun z hz => Operand.dense h.valid (.inl rfl) h.shape.n_pos hk.1 hc.1 rfl (rhs z hz),
    fun z hz => Operand.dense h.valid (.inl rfl) h.shape.n_pos hr.1 hc.1 rfl (out z hz),
    fun e z hz => Operand.dense h.valid (.inl rfl) h.shape.n_pos hr.1 hc.1 rfl (acc z hz e),
    allow,?_,?_⟩
  · change ∀ z < cnt, ∀ t < cnt, z ≠ t → apart (d z) (extent 4 s.n 1 (r*c)) (d t)
      (extent 4 s.n 1 (r*c))
    rw [extent_dense _ _ _ (Nat.mul_pos hr.1 hc.1)]
    intro z hz t ht ne
    rcases (show (z=0 ∧ t=1) ∨ (z=1 ∧ t=0) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inr (.inl distinct)
    · exact .inr (.inr distinct)
  · intro z hz t ht
    simp only [signed,Multiply.outLen,Multiply.x,Multiply.y,Multiply.plus,Operand.len,
      extent_dense _ _ _ (Nat.mul_pos hr.1 hc.1),extent_dense _ _ _ (Nat.mul_pos hk.1 hc.1),
      extent_dense _ _ _ (Nat.mul_pos hr.1 hk.1)]
    exact ⟨apartX z hz t ht,apartY z hz t ht,apartA z hz t ht⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Driver

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormReduction
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SharedLaunch
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.AtomicWord

/-!
# Layout of (kernel w) and its in-place coefficient visits
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1400000

open Recovery KeyLayout

variable {w : ℕ}

abbrev Id (w : ℕ) := Threads w 1
abbrev Group (w : ℕ) := Fin (w*1*1)
abbrev Data := ℕ → ZMod 2013265921

def launch (w : ℕ) (key : Buffer) (heap : List Alloc) := grid w 1 [key.addr] heap
abbrev machine (w : ℕ) (key : Buffer) (heap : List Alloc) := (launch w key heap).prog (kernel w)
abbrev bound (w : ℕ) (key : Buffer) := key.maximum 8 (rowIndex w) (.inr rfl)

def pos (w : ℕ) (c lane j : ℕ) := c*(w*1024) + (j*256+lane)

def accum (w : ℕ) (f : Data) (c lane j : ℕ) :=
  ∑ k ∈ Finset.range j, (centered (f (pos w c lane k)).val).natAbs

def terms (w : ℕ) (f : Data) : Terms := fun c lane => accum w f c lane (4*w)

def fields (key : Buffer) (t : Id w) (j : ℕ) :=
  key.field 4 (gramHi w+pos w t.1.val t.2.val j)

def payload (key : Buffer) (t : Id w) (l : Loc) := ∃ j < (4*w), fields key t j l

def values (w : ℕ) (f : Data) (i : ℕ) := residue (centered (f (i-gramHi w)).val) aux

def memory (w : ℕ) (key : Buffer) (f : Data) := install (terms w f) (key.image 4 (values w f))

structure Input (w : ℕ) (key : Buffer) (heap : List Alloc) (f : Data) : Prop where
  positive : 0 < w
  width : w ≤ 60
  admit : (launch w key heap).Admits (kernel w)
  target : key.Fits heap (4*flagIndex w+4)
  initial : key.initialized (machine w key heap).init 8 (rowIndex w) 0
  data : ∀ i < w*w*1024, key.initialized (machine w key heap).init 4 (gramHi w+i) (f i).val

variable {key : Buffer} {heap : List Alloc} {f : Data} {j k : ℕ} {t s : Id w} {l : Loc}

theorem pos_lt (t : Id w) (hj : j < (4*w)) : pos w t.1.val t.2.val j < w*w*1024 := by
  have hc : t.1.val < w := by simpa using t.1.isLt
  have hl : t.2.val < 256 := t.2.isLt
  have h := Nat.mul_le_mul_right (w*1024) (show t.1.val+1 ≤ w from hc)
  rw [Nat.succ_mul,← Nat.mul_assoc w] at h
  unfold pos
  omega

theorem pos_div (t : Id w) (hj : j < 4*w) :
    pos w t.1.val t.2.val j / (w*1024) = t.1.val := by
  have hl : t.2.val < 256 := t.2.isLt
  unfold pos
  exact Nat.div_eq_of_lt_le (by omega) (by rw [Nat.succ_mul t.1.val]; omega)

theorem acc_le (f : Data) (c i j : ℕ) : accum w f c i j ≤ j * 2^30 := by
  unfold accum
  refine (Finset.sum_le_sum (g := fun _ => 2^30) (fun k _ => ?_)).trans (by simp)
  have := abs_le.mp ((centered_range (f (pos w c i k)).val_lt).trans (by decide : (_ : ℤ) ≤ 2^30))
  omega

theorem exclusive (hj : j < (4*w)) (hk : k < (4*w)) (a : fields key t j l) (b : fields key s k l) :
    t = s ∧ j = k := by
  have ht : t.2.val < 256 := t.2.isLt
  have hs : s.2.val < 256 := s.2.isLt
  have eq := Buffer.unique a b
  have same : t.1.val = s.1.val := by
    rw [← pos_div t hj,← pos_div s hk,Nat.add_left_cancel eq]
  unfold pos at eq
  rw [same] at eq
  exact ⟨Prod.ext (Fin.ext same) (Fin.ext (by omega)),by omega⟩

theorem privateData (key : Buffer) :
    Private (n := w*1*1) argsOnly (payload (w := w) key) where
  free := by
    rintro t _ ⟨_,_,_,_,rfl⟩
    exact id
  unique := by
    rintro _ _ _ ⟨_,hj,a⟩ ⟨_,hk,b⟩
    exact (exclusive hj hk a b).1
  inputs _ _ h := by
    obtain ⟨_,h⟩ := h
    obtain ⟨_,_,rfl⟩ := owns h
    exact id
  outputs := by
    rintro _ _ _ a ⟨_,_,_,_,rfl⟩
    exact no_heap a rfl

theorem apart (a : payload (w := w) key t l) : ¬(bound w key).owns l := by
  rintro h
  obtain ⟨j,hj,b,hb,rfl⟩ := a
  obtain ⟨i,hi,eq⟩ := (Buffer.maximum_owns _).mp h
  have := (Loc.heap.inj eq).2
  have := pos_lt t hj
  have := sizes w
  omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

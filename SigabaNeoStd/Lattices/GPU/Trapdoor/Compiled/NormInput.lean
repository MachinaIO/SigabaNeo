import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SharedLaunch
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.AtomicWord

/-!
# Layout of norm_kernel and its in-place coefficient visits
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 420000

open Recovery

abbrev Id := Threads 31 1
abbrev Group := Fin (31*1*1)
abbrev Data := ℕ → ZMod 2013265921

def launch (key : Buffer) (heap : List Alloc) := grid 31 1 [key.addr] heap
abbrev machine (key : Buffer) (heap : List Alloc) := (launch key heap).prog norm_kernel
abbrev bound (key : Buffer) := key.maximum 8 5394952 (.inr rfl)

def pos (c lane j : ℕ) := c*31744 + (j*256+lane)

def accum (f : Data) (c lane j : ℕ) :=
  ∑ k ∈ Finset.range j, (centered (f (pos c lane k)).val).natAbs

def terms (f : Data) : Terms := fun c lane => accum f c lane 124

def fields (key : Buffer) (t : Id) (j : ℕ) :=
  key.field 4 (9805840+pos t.1.val t.2.val j)

def payload (key : Buffer) (t : Id) (l : Loc) := ∃ j < 124, fields key t j l

def values (f : Data) (i : ℕ) := residue (centered (f (i-9805840)).val) aux

def memory (key : Buffer) (f : Data) := install (terms f) (key.image 4 (values f))

structure Input (key : Buffer) (heap : List Alloc) (f : Data) : Prop where
  admit : (launch key heap).Admits norm_kernel
  target : key.Fits heap 43159628
  initial : key.initialized (machine key heap).init 8 5394952 0
  data : ∀ i < 984064, key.initialized (machine key heap).init 4 (9805840+i) (f i).val

variable {key : Buffer} {heap : List Alloc} {f : Data} {j k : ℕ} {t s : Id} {l : Loc}

theorem pos_lt (t : Id) (hj : j < 124) : pos t.1.val t.2.val j < 984064 := by
  have hc : t.1.val < 31 := t.1.isLt
  have hl : t.2.val < 256 := t.2.isLt
  unfold pos
  omega

theorem acc_le (f : Data) (c i j : ℕ) : accum f c i j ≤ j * 2^31 := by
  unfold accum
  refine (Finset.sum_le_sum (g := fun _ => 2^31) (fun k _ => ?_)).trans (by simp)
  have := abs_lt.mp (centered_lt (f (pos c i k)))
  omega

theorem exclusive (hj : j < 124) (hk : k < 124) (a : fields key t j l) (b : fields key s k l) :
    t = s ∧ j = k := by
  have ht : t.2.val < 256 := t.2.isLt
  have hs : s.2.val < 256 := s.2.isLt
  have eq := Buffer.unique a b
  unfold pos at eq
  exact ⟨Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega)),by omega⟩

theorem privateData (key : Buffer) :
    Private (n := 31*1*1) argsOnly (payload key) where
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

theorem apart (a : payload key t l) : ¬(bound key).owns l := by
  rintro h
  obtain ⟨j,hj,b,hb,rfl⟩ := a
  obtain ⟨i,hi,eq⟩ := (Buffer.maximum_owns _).mp h
  have := (Loc.heap.inj eq).2
  have := pos_lt t hj
  omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

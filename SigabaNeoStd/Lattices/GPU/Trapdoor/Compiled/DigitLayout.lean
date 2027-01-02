import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Plane
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Region
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Cell
import SigabaNeoStd.Lattices.GPU.Trapdoor.Iteration

/-! # Coefficient-major ownership of the eleven planes in both scratch fields -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Plane

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

abbrev Values := ℕ → ℕ → ℤ

variable {s : Shape} {i j d e n : ℕ} {z y : Bool} {x : Values} {a : Word.Edit}

def atIndex (s : Shape) (i d : ℕ) := cell s.n planes i d
def store (s : Shape) (x : Values) (i d : ℕ) (z : Bool) : Word.Edit :=
  ⟨3,start s z+4*atIndex s i d,4,(x i d % (prime z : ℤ)).toNat⟩

def edits (s : Shape) (x : Values) (i : ℕ) : ℕ → List Word.Edit
  | 0 => []
  | d+1 => edits s x i d ++ [store s x i d false,store s x i d true]

def writes (s : Shape) (x : Values) (i : ℕ) := edits s x i planes

def updated (s : Shape) (M : Mem) (x : Values) :=
  Word.scatter M s.cells (writes s x)

structure Output (s : Shape) (dst : ℕ) (heap : List Alloc) : Prop where
  lo : Region heap 3 s.drawBytes 4 (s.stride*s.n) dst
  hi : Region heap 3 (s.drawBytes+4*(s.stride*s.n)) 4 (s.stride*s.n) (dst+4*(s.stride*s.n))

theorem mem : a ∈ edits s x i n ↔ ∃ d < n, ∃ z, a = store s x i d z := by
  induction n with
  | zero => simp [edits]
  | succ n ih =>
    rw [edits,List.mem_append,ih]
    simp only [List.mem_cons,List.not_mem_nil,or_false]
    constructor
    · rintro (⟨d,hd,z,rfl⟩|rfl|rfl)
      · exact ⟨d,by omega,z,rfl⟩
      · exact ⟨n,by omega,false,rfl⟩
      · exact ⟨n,by omega,true,rfl⟩
    · rintro ⟨d,hd,z,rfl⟩
      by_cases top : d = n
      · subst d
        right
        cases z <;> simp
      exact .inl ⟨d,by omega,z,rfl⟩

theorem at_lt (h : s.Valid) (hi : i < s.cells) (hd : d < planes) :
    atIndex s i d < s.stride*s.n :=
  (cell_lt (dim:=s.width) h.n_pos hi hd).trans_le (Nat.mul_le_mul_right _ (le_max_left ..))

theorem store_lt (s : Shape) (x : Values) (i d : ℕ) (z : Bool) :
    (store s x i d z).val < 2^32 := by
  have hp : 0 < (prime z:ℤ) ∧ (prime z:ℤ) < 2^32 := by cases z <;> decide
  have lt := Int.emod_lt_of_pos (x i d) hp.1
  dsimp only [store]
  omega

theorem overlap {l : Loc} (h : s.Valid) (hi : i < s.cells) (hd : d < planes)
    (hj : j < s.cells) (he : e < planes) (a : (store s x i d z).covers l)
    (b : (store s x j e y).covers l) : i = j ∧ d = e ∧ z = y :=
  Plane.overlap (dim:=s.width) h (le_max_left ..) hi hd hj he a b

theorem exclusive (h : s.Valid) (hi : i < s.cells) (hj : j < s.cells) (l : Loc)
    (a : Word.touches (writes s x i) l) (b : Word.touches (writes s x j) l) : i = j := by
  obtain ⟨_,ha,u⟩ := a
  obtain ⟨_,hb,v⟩ := b
  obtain ⟨d,hd,z,rfl⟩ := mem.mp ha
  obtain ⟨e,he,y,rfl⟩ := mem.mp hb
  exact (overlap h hi hd hj he u v).1

def outputByte (s : Shape) (l : Loc) :=
  bytes 3 s.drawBytes (8*(s.stride*s.n)) l

theorem contains {l : Loc} (h : s.Valid) (hi : i < s.cells) (hn : n ≤ planes)
    (touch : Word.touches (edits s x i n) l) : outputByte s l := by
  obtain ⟨a,ha,r,hr,rfl⟩ := touch
  obtain ⟨d,hd,z,rfl⟩ := mem.mp ha
  have lt := at_lt h hi (hd.trans_le hn)
  dsimp only [store] at hr
  cases z
  · exact ⟨4*atIndex s i d+r,by omega,by simp [store,start,Nat.add_assoc]⟩
  · exact ⟨4*(s.stride*s.n)+4*atIndex s i d+r,by omega,by simp [store,start,Nat.add_assoc]⟩

theorem after {M : Mem} (h : s.Valid) (hi : i < s.cells) (hd : d < planes) (z : Bool) :
    Word.At (updated s M x) 3 (start s z+4*atIndex s i d) 4
      (x i d % (prime z : ℤ)).toNat := by
  refine Word.scatter_at (e:=store s x i d z) hi (mem.mpr ⟨d,hd,z,rfl⟩) (store_lt ..) ?_
  intro j hj b hb l left right
  obtain ⟨e,he,y,rfl⟩ := mem.mp hb
  obtain ⟨rfl,rfl,rfl⟩ := overlap h hi hd hj he left right
  exact ⟨rfl,rfl⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits

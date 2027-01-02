import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.AdvanceWord
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DigitArguments
import SigabaNeoStd.GPU.PTX.Block.Preserve

/-! # The pending carry and the two views of the refinement workspace -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits.Advance

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Plane

set_option maxRecDepth 16384
set_option maxHeartbeats 3000000

open Planes Rows

def base (s : Shape) (dst i j : ℕ) : Bindings :=
  [(4,dst),(10,i),(11,262160),(16,dst),(21,skip s),(24,shift s),(25,limit s),
   (26,index s j),(27,24-shift s),(28,j)]

def saved (s : Shape) (dst i j : ℕ) (r : ℕ → ℤ) : Bindings :=
  (29,prev r j)::base s dst i j

def beginAt (s : Shape) (dst i j : ℕ) (r : ℕ → ℤ) :=
  point 28 ((18,ofInt 64 (carry r j))::saved s dst i j r)

def selected (s : Shape) (dst i j : ℕ) (r : ℕ → ℤ) :=
  point 30 ((18,ofInt 64 (carry r j))::saved s dst i j r)

def readAt (s : Shape) (dst i j : ℕ) (r : ℕ → ℤ) :=
  point 45 ((31,s.n)::(34,i/s.n)::(36,i%s.n)::(18,ofInt 64 (carry r j))::saved s dst i j r)

def carriedAt (s : Shape) (dst i j : ℕ) (r : ℕ → ℤ) :=
  point 78 ((18,ofInt 64 (acc r j))::saved s dst i j r)

def emitting (s : Shape) (dst i j : ℕ) (r : ℕ → ℤ) : Bindings :=
  (75,low r j)::(18,ofInt 64 (acc r j))::saved s dst i j r

def writeAt (s : Shape) (dst i j : ℕ) (r : ℕ → ℤ) := point 83 (emitting s dst i j r)

def ready (s : Shape) (dst i j : ℕ) (r : ℕ → ℤ) :=
  point 98 ((77,s.n)::(80,i/s.n)::(82,i%s.n)::emitting s dst i j r)

def again (s : Shape) (dst i j : ℕ) (r : ℕ → ℤ) :=
  point 128 ((75,low r j)::(18,ofInt 64 (acc r j))::base s dst i j)

def fromRight (s : Shape) (z : Bool) :=
  s.drawBytes+(if z then 12 else 8)*(s.stride*s.n)

def extra (s : Shape) (l : Loc) :=
  Word.Param l ∨ bytes 3 (s.drawBytes+8*(s.stride*s.n)) (8*(s.stride*s.n)) l

structure Input (s : Shape) (dst : ℕ) (heap : List Alloc) : Prop where
  lo : Region heap 3 (fromRight s false) 4 (s.stride*s.n) (dst+8*(s.stride*s.n))
  hi : Region heap 3 (fromRight s true) 4 (s.stride*s.n) (dst+12*(s.stride*s.n))

def before (s : Shape) (M : Mem) (f : Source) :=
  ∀ i < s.cells, ∀ j < planes, ∀ z,
    Word.At M 3 (fromRight s z+4*atIndex s i j) 4 (f i j z)

variable {s : Shape} {i j k dst : ℕ} {heap : List Alloc} {M : Mem} {f : Source}

theorem separate {l : Loc} (a : outputByte s l) : ¬extra s l := by
  obtain ⟨_,_,rfl⟩ := a
  rintro (⟨_,_,e⟩|⟨_,_,e⟩)
  · contradiction
  · have := (Loc.heap.inj e).2
    omega

theorem sourceByte (h : s.Valid) (hi : i < s.cells) (hj : j < planes)
    (z : Bool) (l : Loc) (hl : bytes 3 (fromRight s z+4*atIndex s i j) 4 l) :
    extra s l := by
  have := at_lt h hi hj
  obtain ⟨b,hb,rfl⟩ := hl
  right
  cases z
  · exact ⟨4*atIndex s i j+b,by omega,by simp [fromRight,Nat.add_assoc]⟩
  · exact ⟨4*(s.stride*s.n)+4*atIndex s i j+b,by omega,by
      apply congrArg (Loc.heap 3)
      simp [fromRight]; ring⟩

theorem untouched (h : s.Valid) (hi : i < s.cells) (hj : j < planes) (hk : k < limit s)
    (old : before s M f) (z : Bool) :
    Word.At (Word.patch M (edits s (value s f) i (target s k)))
      3 (fromRight s z+4*atIndex s i j) 4 (f i j z) :=
  (old _ hi _ hj z).patch_of fun l hl he =>
    separate (contains h hi (target_lt hk).le he) (sourceByte h hi hj z l hl)

def rightBase (s : Shape) (dst : ℕ) (z : Bool) :=
  let n := (s.stride*s.n)%2^64
  let off := if z then (n*12)%2^64 else (n <<< 3)%2^64
  (off+dst)%2^64

theorem right_lo (lt : dst+8*(s.stride*s.n)+4*k < 2^64) :
    ptr (rightBase s dst false) k 2 = dst+8*(s.stride*s.n)+4*k := by
  have eq : rightBase s dst false = dst+8*(s.stride*s.n) := by
    simp only [rightBase,Bool.false_eq_true,ite_false,Nat.shiftLeft_eq,Nat.mod_mul_mod,Nat.mod_add_mod]
    omega
  rw [eq]
  exact ptr_eq lt

theorem right_hi (lt : dst+12*(s.stride*s.n)+4*k < 2^64) :
    ptr (rightBase s dst true) k 2 = dst+12*(s.stride*s.n)+4*k := by
  have eq : rightBase s dst true = dst+12*(s.stride*s.n) := by
    simp only [rightBase,ite_true,Nat.mod_mul_mod,Nat.mod_add_mod]
    omega
  rw [eq]
  exact ptr_eq lt

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Digits.Advance

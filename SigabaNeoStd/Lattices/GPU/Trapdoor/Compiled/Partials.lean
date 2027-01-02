import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Product128
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DigitArguments
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SumGrid

/-! # Storage of the two signed limbs produced by a reduction tile -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

def origin (s : Shape) := s.drawBytes+16*(s.stride*s.n)
def location (s : Shape) (i : ℕ) := origin s+16*i

def halves (s : Shape) (i : ℕ) (a : ℤ) : List Word.Edit :=
  [⟨3,location s i,8,lo a⟩,⟨3,location s i+8,8,hi a⟩]

def partials (s : Shape) (v : ℕ → ℕ → ℤ) (i : ℕ) := halves s i (Reduction.block (v i))

def Buffer (s : Shape) (dst : ℕ) (heap : List Alloc) :=
  Region heap 3 (origin s) 8 (2*(planes*s.tiles)) (dst+16*(s.stride*s.n))

variable {s : Shape} {l : Loc} {i j dst : ℕ} {a b : ℤ} {heap : List Alloc}
  {e f : Word.Edit} {M : Mem}

theorem byte (h : Word.touches (halves s i a) l) :
    ∃ k < 16, l = .heap 3 (location s i+k) := by
  obtain ⟨e,he,h⟩ := h
  simp only [halves,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with rfl | rfl <;> obtain ⟨k,hk,rfl⟩ := h
  · exact ⟨k,by change k < 8 at hk; omega,rfl⟩
  · exact ⟨8+k,by change k < 8 at hk; omega,by simp [Nat.add_assoc]⟩

theorem same_tile (h : Word.touches (halves s i a) l)
    (w : Word.touches (halves s j b) l) : i = j := by
  obtain ⟨k,hk,rfl⟩ := byte h
  obtain ⟨p,hp,eq⟩ := byte w
  have := (Loc.heap.inj eq).2
  unfold location at this
  omega

theorem read_partial {n : ℕ} {v : ℕ → ℕ → ℤ} (hi : i < n) :
    signedPair (Word.scatter M n (partials s v)) 3 (location s i) (Reduction.block (v i)) := by
  have unique (e : Word.Edit) (he : e ∈ partials s v i) (j : ℕ) (_ : j < n)
      (f : Word.Edit) (hf : f ∈ partials s v j) (l : Loc)
      (a : e.covers l) (b : f.covers l) : i = j ∧ e = f := by
    obtain rfl := same_tile (s:=s) (i:=i) (j:=j) ⟨e,he,a⟩ ⟨f,hf,b⟩
    simp only [partials,halves,List.mem_cons,List.not_mem_nil,or_false] at he hf
    refine ⟨rfl,?_⟩
    rcases he with rfl | rfl <;> rcases hf with rfl | rfl <;> try rfl
    all_goals
      obtain ⟨u,hu,rfl⟩ := a
      obtain ⟨p,hp,eq⟩ := b
      have := (Loc.heap.inj eq).2
      dsimp only at this hu hp
      omega
  let x := Reduction.block (v i)
  have first : (⟨3,location s i,8,lo x⟩ : Word.Edit) ∈ partials s v i := .head _
  have last : (⟨3,location s i+8,8,Sum.hi x⟩ : Word.Edit) ∈ partials s v i := .tail _ (.head _)
  exact ⟨Word.scatter_at hi first (lo_lt x) (unique _ first),
    Word.scatter_at hi last (hi_lt x) (unique _ last)⟩

set_option exponentiation.threshold 1024 in
theorem tiles_field (h : s.Valid) : s.packed / 2^(8*80) % 2^64 = s.tiles :=
  field64 s.fields 20 s.tiles rfl rfl (by have := h.tiles_range; omega)

theorem Buffer.bounds (buf : Buffer s dst heap) (placed : Placed heap)
    (lt : i < planes*s.tiles) : dst+16*(s.stride*s.n+i)+8 < 2^64 := by
  have := Region.end_le buf placed
  omega

theorem installed_load {e : Env Reg Loc} {w q val n : ℕ} {v : ℕ → ℕ → ℤ}
    {R : Loc → Prop} (h : Load e Word.Param M (.sp .param) w q val)
    (sub : ∀ l, Word.Param l → R l) :
    Load e R (install n v M) (.sp .param) w q val := by
  obtain ⟨ls,loc,len,perm,bound,mem⟩ := h
  refine ⟨_,loc,len,fun l hl => sub l (perm l hl),bound,fun j l hl => ?_⟩
  obtain ⟨name,k,eq⟩ := perm l (List.mem_of_getElem? hl)
  subst l
  exact mem _ _ hl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum

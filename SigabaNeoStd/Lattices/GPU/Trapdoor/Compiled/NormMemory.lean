import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormConvert
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GramAddress
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormArguments
import SigabaNeoStd.GPU.PTX.Block.Cuts

/-! # Private Gram-plane updates and the strided row accumulator -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Recovery

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

structure Data (s : Shape) (M : Mem) (f g : ℕ → ℕ) : Prop where
  fst : s.wideGram = true → ArrayAt M 6 (s.gram 0) 4 (span s) f
  snd : ArrayAt M 6 (s.gram 1) 4 (span s) g

def reads (s : Shape) (l : Loc) :=
  Word.Param l ∨ bytes 6 (s.gram 0) (4*span s) l ∨
    (s.wideGram = true ∧ bytes 6 (s.gram 1) (4*span s) l)

def writes (s : Shape) (t : Lanes s) (l : Loc) :=
  s.wideGram = false ∧ ∃ j < visits s t.2, bytes 6 (s.gram 1+4*pos s t.1 t.2 j) 4 l

def localRead (s : Shape) (t : Lanes s) (l : Loc) := reads s l ∨ writes s t l

def edits (s : Shape) (f g : ℕ → ℕ) (t : Lanes s) (j : ℕ) : List Word.Edit :=
  if s.wideGram then [] else (List.range j).map fun d =>
    let i := pos s t.1 t.2 d
    ⟨6,s.gram 1+4*i,4,normalize (value s f g i)⟩

def acc (s : Shape) (f g : ℕ → ℕ) (c k : ℕ) : ℕ → ℤ
  | 0 => 0
  | j+1 => acc s f g c k j + |value s f g (pos s c k j)|

def terms (s : Shape) (f g : ℕ → ℕ) (c k : ℕ) := acc s f g c k (visits s k)

variable {s : Shape} {key j i : ℕ} {heap : List Alloc} {t : Lanes s}
  {f g : ℕ → ℕ}

theorem allow (l : Loc) (h : Word.Param l) : localRead s t l := .inl (.inl h)

theorem touches_iff {l : Loc} :
    Word.touches (edits s f g t j) l ↔
      s.wideGram = false ∧ ∃ d < j, bytes 6 (s.gram 1+4*pos s t.1 t.2 d) 4 l := by
  unfold edits Word.touches
  cases e : s.wideGram
  · simp only [Bool.false_eq_true,ite_false,List.mem_map,List.mem_range,true_and]
    constructor
    · rintro ⟨_,⟨d,hd,rfl⟩,k⟩
      exact ⟨d,hd,k⟩
    · rintro ⟨d,hd,k⟩
      exact ⟨_,⟨d,hd,rfl⟩,k⟩
  · simp

theorem writes_mem {l : Loc} (hw : writes s t l) : bytes 6 (s.gram 1) (4*span s) l := by
  obtain ⟨_,j,hj,b,hb,rfl⟩ := hw
  have := inside t.1 ((active t.2.isLt).mp hj)
  exact ⟨4*pos s t.1 t.2 j+b,by omega,by rw [Nat.add_assoc]⟩

theorem writes_disjoint {l : Loc} (hw : writes s t l) : ¬reads s l := by
  have base := gram_eq s 1
  have wide := hw.1
  obtain ⟨i,hi,rfl⟩ := writes_mem hw
  rintro (⟨_,_,e⟩|⟨k,hk,e⟩|⟨e,_⟩)
  · cases e
  · injection e with _ he; omega
  · simp [wide] at e

theorem writes_unique {l : Loc} {u : Lanes s} (hw : writes s t l)
    (hu : writes s u l) : t = u := by
  obtain ⟨_,j,hj,b,hb,rfl⟩ := hw
  obtain ⟨_,i,hi,d,hd,e⟩ := hu
  injection e with _ he
  exact (unique hj hi (by omega)).1

theorem available {M : Mem} (v : Data s M f g) (hj : j < visits s t.2) :
    let i := pos s t.1 t.2 j
    Word.At (Word.patch M (edits s f g t j)) 6 (s.gram 1+4*i) 4 (g i) := by
  refine (v.snd _ (inside t.1 ((active t.2.isLt).mp hj))).patch_of ?_
  rintro _ ⟨b,hb,rfl⟩ ht
  obtain ⟨_,i,hi,d,hd,e⟩ := touches_iff.mp ht
  injection e with _ he
  exact hi.ne (unique hj (hi.trans hj) (by omega)).2.symm

theorem right {l : Loc} (hj : j < visits s t.2)
    (hb : bytes 6 (s.gram 1+4*pos s t.1 t.2 j) 4 l) : localRead s t l := by
  cases e : s.wideGram
  · exact .inr ⟨e,j,hj,hb⟩
  · obtain ⟨b,hb,rfl⟩ := hb
    have := inside t.1 ((active t.2.isLt).mp hj)
    exact .inl (.inr (.inr ⟨e,4*pos s t.1 t.2 j+b,by omega,by rw [Nat.add_assoc]⟩))

theorem edit_wide (hw : s.wideGram = true) : edits s f g t j = [] := by
  simp [edits,hw]

theorem edit_one (hw : s.wideGram = false) :
    let i := pos s t.1 t.2 j
    edits s f g t (j+1) = edits s f g t j ++
      [⟨6,s.gram 1+4*i,4,normalize (value s f g i)⟩] := by
  simp [edits,hw,List.range_succ]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

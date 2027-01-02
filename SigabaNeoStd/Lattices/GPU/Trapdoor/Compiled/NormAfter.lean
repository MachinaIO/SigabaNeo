import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormMaximum
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormLoop

/-! # The final Gram planes and the two fields updated by the leaders -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Recovery

set_option maxRecDepth 16384
set_option maxHeartbeats 3500000

def select (s : Shape) (i : ℕ) := !s.wideGram && decide (i < span s)

def image (s : Shape) (f g : ℕ → ℕ) (M : Mem) :=
  Word.paint M 6 (s.gram 1) 4 (select s) (fun i => normalize (value s f g i))

def record (s : Shape) (q : ℕ × ℕ) (M : Mem) :=
  Word.put (Word.put M 6 s.bound 8 q.1) 6 s.keyStatus 4 q.2

def after (s : Shape) (M : Mem) (f g : ℕ → ℕ) (seed : ℕ × ℕ) :=
  let v := terms s f g
  install (size s) v (record s (cap s v seed) (image s f g M))

variable {s : Shape} {key j i : ℕ} {heap : List Alloc} {t : Lanes s}
  {f g : ℕ → ℕ}

variable {M : Mem} {l : Loc} {seed q : ℕ × ℕ}

theorem cap_bytes (a : (targets s).owns l) :
    bytes 6 s.bound 8 l ∨ bytes 6 s.keyStatus 4 l := by
  change (limit s).owns l ∨ (status s).owns l at a
  rwa [limit,status,Word.target_owns,Word.target_owns] at a

theorem outside (a : ¬(targets s).owns l) : record s q M l = M l := by
  change ¬((limit s).owns l ∨ (status s).owns l) at a
  rw [limit,status,Word.target_owns,Word.target_owns,not_or] at a
  rw [record,← Word.frame l a.2,← Word.frame l a.1]

theorem in_key (a : (targets s).owns l) :
    ∃ i, s.bound ≤ i ∧ l = .heap 6 i := by
  rcases cap_bytes a with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
  · exact ⟨_,by omega,rfl⟩
  · exact ⟨_,by unfold Shape.keyStatus; omega,rfl⟩

theorem after_has (h : s.Valid) (a : seed.1 < 2^64) (b : seed.2 < 2^32) :
    (targets s).Has (after s M f g seed) (cap s (terms s f g) seed) := by
  let q := cap s (terms s f g) seed
  let N := image s f g M
  obtain ⟨lt,ht⟩ := cap_lt h (terms s f g) a b
  have low : Word.At (Word.put N 6 s.bound 8 q.1) 6 s.bound 8 q.1 :=
    ⟨lt,fun _ hi => Word.hit _ _ _ _ _ hi⟩
  have low' : Word.At (record s q N) 6 s.bound 8 q.1 := low.put_of (by
    rintro _ ⟨i,hi,rfl⟩ ⟨j,hj,e⟩
    injection e with _ eq
    unfold Shape.keyStatus at eq
    omega)
  have high : Word.At (record s q N) 6 s.keyStatus 4 q.2 :=
    ⟨ht,fun _ hi => Word.hit _ _ _ _ _ hi⟩
  apply (targets s).same (m:=record s q N) ⟨low'.target_has,high.target_has⟩
  intro l hl
  obtain ⟨_,_,rfl⟩ := in_key hl
  rfl

theorem patch_image (M : Mem) (f g : ℕ → ℕ)
    (hj : j ≤ visits s t.2) (hi : i < j) (e : s.wideGram = false)
    (hb : bytes 6 (s.gram 1+4*pos s t.1 t.2 i) 4 l) :
    Word.patch M (edits s f g t j) l = image s f g M l := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [edit_one e,Word.patch,List.foldl_append,List.foldl_cons,List.foldl_nil]
    by_cases same : i = j
    · subst i
      have sel : select s (pos s t.1 t.2 j) := by
        simp [select,e,inside t.1 ((active t.2.isLt).mp (show j < visits s t.2 from hj))]
      have p := Word.paint_eq (M:=M) (f:=fun i => normalize (value s f g i)) sel l hb
      obtain ⟨d,hd,rfl⟩ := hb
      rw [Word.hit _ _ _ _ _ hd] at p
      exact (Word.hit _ _ _ _ _ hd).trans p
    · have sep : ¬bytes 6 (s.gram 1+4*pos s t.1 t.2 j) 4 l := by
        obtain ⟨b,hb,rfl⟩ := hb
        rintro ⟨d,hd,eq⟩
        injection eq with _ he
        exact same (unique (hi.trans_le hj) (show j < visits s t.2 from hj) (by omega)).2
      exact (Word.frame _ sep).symm.trans (ih (Nat.le_of_succ_le hj) (by omega))

theorem excluded (a : (targets s).owns l) : ¬reads s l := by
  obtain ⟨k,hk,rfl⟩ := in_key a
  have b := bound_eq s
  have g := gram_eq s 1
  rintro (⟨_,_,e⟩|⟨i,hi,e⟩|⟨_,i,hi,e⟩)
  · cases e
  all_goals injection e with _ eq; omega

theorem separateWrites (a : writes s t l) : ¬(targets s).owns l := by
  intro z
  obtain ⟨k,hk,rfl⟩ := in_key z
  obtain ⟨i,hi,e⟩ := writes_mem a
  have b := bound_eq s
  have g := gram_eq s 1
  injection e with _ eq
  omega

theorem coincide (a : writes s t l) :
    after s M f g seed l = Word.patch M (edits s f g t (visits s t.2)) l := by
  have ne := separateWrites a
  obtain ⟨e,i,hi,hb⟩ := a
  rw [patch_image M f g le_rfl hi e hb,after]
  obtain ⟨b,hb,rfl⟩ := hb
  exact outside ne

theorem frame (h : s.Valid) (hw : ¬∃ c, published (writes s) c l)
    (a : ¬(targets s).owns l) : after s M f g seed l = M l := by
  rw [after,installed_frame (fun ⟨c,h⟩ => hw ⟨c,.inr h⟩),outside a]
  apply Word.paint_miss _ _ (by decide)
  intro i hs hb
  simp only [select,Bool.and_eq_true,decide_eq_true_eq] at hs
  obtain ⟨t,j,hj,rfl⟩ := cover h hs.2
  exact hw ⟨t.1,.inl ⟨t,rfl,by simpa using hs.1,j,hj,hb⟩⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Norm

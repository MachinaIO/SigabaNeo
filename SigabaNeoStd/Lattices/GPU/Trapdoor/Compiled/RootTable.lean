import SigabaNeoStd.GPU.PTX.Block.Scatter
import SigabaNeoStd.GPU.PTX.Block.Coordinates
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Shoup
import SigabaNeoStd.Lattices.GPU.Trapdoor.Bounds

/-! # Two root tables in the generated key -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots

open PtxSym PtxSym.Block Lachesis Lachesis.Front

variable {s : Shape} {m : Modulus} {tag dir i j : ℕ}

def offset (s : Shape) (tag dir : ℕ) := (2*tag+dir)*s.rootsSize

def exponent (s : Shape) (dir i : ℕ) := if dir = 0 then i else 2*s.n-i
def root (s : Shape) (m : Modulus) (dir i : ℕ) := m.psi^exponent s dir i % m.p

def edit (s : Shape) (tag dir j v : ℕ) : Word.Edit :=
  ⟨6,offset s tag dir+8*j,8,v⟩

def rowEdits (s : Shape) (tag : ℕ) (m : Modulus) (dir i : ℕ) :=
  let w := root s m dir i
  let a := edit s tag dir
  [a i w,a (s.n+i) (Barrett.shoup w m.p)] ++
    if i = 0 then [a (2*s.n) (m.inv s.n),a (2*s.n+1) (Barrett.shoup (m.inv s.n) m.p)] else []

def edits (s : Shape) (tag : ℕ) (m : Modulus) (k : ℕ) :=
  rowEdits s tag m (k/s.n) (k%s.n)

theorem offset_eq (s : Shape) (tag : ℕ) (backward : Bool) :
    offset s tag backward.toNat = s.roots tag backward := rfl

theorem inv_lt (h : s.Valid) (valid : m.Valid s.n) : m.inv s.n < m.p := by
  have le := Nat.le_of_dvd (by have := valid.1; omega : 0 < m.p-1) valid.2.2.2.1
  have ht := Nat.div_pos (show s.n ≤ m.p-1 by omega) h.n_pos
  unfold Modulus.inv
  have := valid.1
  omega

theorem exponent_lt (h : s.Valid) (hi : i < s.n) : exponent s dir i < 2^32 := by
  have := h.n_le
  unfold exponent
  split <;> omega

theorem root_lt (valid : m.Valid s.n) (dir i : ℕ) : root s m dir i < m.p :=
  Nat.mod_lt _ (lt_of_lt_of_le (by decide) valid.1)

theorem shoup_lt (m : Modulus) (v : ℕ) : Barrett.shoup v m.p < 2^64 :=
  Nat.mod_lt _ (by decide)

theorem writes {e : Word.Edit} (hi : i < s.n) (he : e ∈ rowEdits s tag m dir i) :
    ∃ j < 2*s.n+2, ∃ v, e = edit s tag dir j v ∧
      (j = i ∨ j = s.n+i ∨ (i = 0 ∧ 2*s.n ≤ j)) := by
  simp only [rowEdits,List.mem_append,List.mem_cons,List.not_mem_nil,or_false] at he
  rcases he with (rfl|rfl)|tail
  · exact ⟨i,by omega,_,rfl,.inl rfl⟩
  · exact ⟨s.n+i,by omega,_,rfl,.inr (.inl rfl)⟩
  split at tail
  · rename_i zero
    simp only [List.mem_cons,List.not_mem_nil,or_false] at tail
    rcases tail with rfl|rfl
    · exact ⟨2*s.n,by omega,_,rfl,.inr (.inr ⟨zero,le_rfl⟩)⟩
    · exact ⟨2*s.n+1,by omega,_,rfl,.inr (.inr ⟨zero,by omega⟩)⟩
  · contradiction

theorem compatible {dir' : ℕ} {a b : Word.Edit} {l : Loc} (hi : i < s.n) (hj : j < s.n)
    (ha : a ∈ rowEdits s tag m dir i) (hb : b ∈ rowEdits s tag m dir' j)
    (la : a.covers l) (lb : b.covers l) : dir = dir' ∧ i = j ∧ a = b := by
  obtain ⟨k,hk,v,rfl,f⟩ := writes hi ha
  obtain ⟨q,hq,w,rfl,g⟩ := writes hj hb
  obtain ⟨u,hu,rfl⟩ := la
  obtain ⟨t,ht,eq⟩ := lb
  have eql := (Loc.heap.inj eq).2
  simp only [edit,offset] at hu ht eql
  have unit (d : ℕ) : (2*tag+d)*s.rootsSize = s.rootsSize*(2*tag+d) := Nat.mul_comm ..
  rw [unit dir,unit dir'] at eql
  obtain ⟨dirs,words⟩ := Coordinates.split_eq
    (show 8*k+u < s.rootsSize by unfold Shape.rootsSize; omega)
    (show 8*q+t < s.rootsSize by unfold Shape.rootsSize; omega)
    (by simpa only [Nat.add_assoc] using eql :
      s.rootsSize*(2*tag+dir)+(8*k+u) = s.rootsSize*(2*tag+dir')+(8*q+t))
  have de : dir = dir' := by omega
  have same : k = q := by omega
  have pos : i = j := by omega
  subst dir' q j
  refine ⟨rfl,rfl,?_⟩
  simp only [rowEdits,List.mem_append,List.mem_cons,List.not_mem_nil,or_false, edit,
    Word.Edit.mk.injEq] at ha hb
  split at ha <;> split at hb <;>
    simp only [List.mem_cons,List.not_mem_nil,or_false,Word.Edit.mk.injEq] at ha hb <;>
    congr 1 <;> omega

theorem exclusive (h : s.Valid) (l : Loc)
    (a : Word.touches (edits s tag m i) l) (b : Word.touches (edits s tag m j) l) : i = j := by
  obtain ⟨e,he,le⟩ := a
  obtain ⟨u,hu,lu⟩ := b
  obtain ⟨x,y,_⟩ := compatible (Nat.mod_lt i h.n_pos) (Nat.mod_lt j h.n_pos) he hu le lu
  rw [← Nat.div_add_mod i s.n,x,y,Nat.div_add_mod]

structure TableAt (M : Mem) (s : Shape) (m : Modulus) (b dir : ℕ) : Prop where
  twiddle : ∀ i < s.n, Word.At M 6 (b+8*i) 8 (root s m dir i)
  factor : ∀ i < s.n, Word.At M 6 (b+8*(s.n+i)) 8 (Barrett.shoup (root s m dir i) m.p)
  inverse : Word.At M 6 (b+8*(2*s.n)) 8 (m.inv s.n)
  inverseFactor : Word.At M 6 (b+8*(2*s.n+1)) 8 (Barrett.shoup (m.inv s.n) m.p)

theorem after (M : Mem) (h : s.Valid) (valid : m.Valid s.n) (hd : dir < 2) :
    TableAt (Word.scatter M (s.n*2) (edits s tag m)) s m (offset s tag dir) dir := by
  have read (i j v : ℕ) (hi : i < s.n) (hv : v < 2^64)
      (he : edit s tag dir j v ∈ rowEdits s tag m dir i) :
      Word.At (Word.scatter M (s.n*2) (edits s tag m)) 6 (offset s tag dir+8*j) 8 v := by
    have a := Coordinates.high hi dir
    have b := Coordinates.low hi dir
    refine Word.scatter_at (e:=edit s tag dir j v) (Coordinates.bound hi hd)
      (by rw [edits,a,b]; exact he) hv ?_
    intro k _ e he' l hl hl'
    obtain ⟨x,y,z⟩ := compatible hi (Nat.mod_lt k h.n_pos) he he' hl hl'
    exact ⟨by rw [x,y,Nat.div_add_mod],z⟩
  refine ⟨fun i hi => read _ _ _ hi ((root_lt valid dir i).trans valid.2.1) ?_,
    fun i hi => read _ _ _ hi (shoup_lt ..) ?_,
    read _ _ _ h.n_pos ((inv_lt h valid).trans valid.2.1) ?_,read _ _ _ h.n_pos (shoup_lt ..) ?_⟩ <;>
    simp [rowEdits]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Roots

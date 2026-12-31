import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NttTile

/-!
# The bytes read and written by one pass of either transform
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 680000

open Transform
noncomputable section

variable {p : ℕ} {s l g k c i : ℕ}

/-- Both tables stay fixed while the 1024 coefficients change in place. -/
structure Resident (t : Table p) (f : Bool) (c : ℕ) (x : ℕ → ZMod p) (M : Mem) : Prop where
  data : ∀ i < 1024, stored M c i (value x i)
  powers : ∀ i < 512, stored M c (1024+i) (factor t f i)
  shoup : ∀ i < 512, stored M c (1536+i) (quotient t f i)

variable {t : Table p} {f : Bool} {x : ℕ → ZMod p} {M : Mem} {e : Env Reg Loc}
  {R : WriteSet}

theorem Resident.load (m : Resident t f c x M) (arr : Tile e c)
    (hs : Ownership.Pass s) (hg : g < 256) (hk : k < 4) :
    Load e (reads c s g) M (.sp .shared) 4 (atSlot (Ownership.position s g k))
      (value x (Ownership.position s g k)).toNat :=
  (m.data _ (Ownership.position_lt hs hg hk)).load arr
    ((Ownership.position_lt hs hg hk).trans (by decide))
    fun _ w => .inr (written_iff.mpr ⟨k,hk,w⟩)

theorem Resident.table (m : Resident t f c x M) (arr : Tile e c)
    (hs : Ownership.Pass s) (hl : l = 0 ∨ l = 1) (hk : k < 4) (h : Ownership.Lower l k) :
    let j := Ownership.twiddle s l (Ownership.position s g k)
    Load e (reads c s g) M (.sp .shared) 4 (atSlot (1024+j)) (factor t f j).toNat ∧
    Load e (reads c s g) M (.sp .shared) 4 (atSlot (1536+j)) (quotient t f j).toNat := by
  have hj := twiddle_lt (g := g) hs hl hk h
  exact ⟨(m.powers _ hj).load arr (by omega) (fun _ h => .inl ⟨_,by omega,by omega,h⟩),
    (m.shoup _ hj).load arr (by omega) fun _ h => .inl ⟨_,by omega,by omega,h⟩⟩

theorem Resident.store (m : Resident t f c x M) (arr : Tile e c)
    (hs : Ownership.Pass s) (hg : g < 256) (hk : k < 4) :
    let i := Ownership.position s g k
    Store e M (.sp .shared) 4 (atSlot i) (value x i).toNat (slot c i) :=
  (m.data _ (Ownership.position_lt hs hg hk)).store arr
    ((Ownership.position_lt hs hg hk).trans (by decide))

/-- A concrete memory image for the data and the two small lookup tables. -/
def content (t : Table p) (f : Bool) (x : ℕ → ZMod p) (i : ℕ) :=
  if i < 1024 then value x i else
  if i < 1536 then factor t f (i-1024) else quotient t f (i-1536)

def image (t : Table p) (f : Bool) (c : ℕ) (x : ℕ → ZMod p) (m : Mem) : Mem
  | loc@(.byte name (some (d,none)) off) =>
    if name = symbol ∧ c = d ∧ off < 8192 then
      .num (bits (content t f x (off / 4)).toNat (8*(off%4)) 8)
    else m loc
  | loc => m loc

theorem resident [Fact p.Prime] (t : Table p) (f : Bool) (c : ℕ) (x : ℕ → ZMod p) (m : Mem) :
    Resident t f c x (image t f c x m) := by
  have aux (i : ℕ) (hi : i < 2048) (w : UInt64) (he : content t f x i = w)
      (hw : w.toNat < 2^32) : stored (image t f c x m) c i w := by
    refine ⟨hw,fun j hj => ?_⟩
    simp only [sharedLoc,image,show 4*i+j < 8192 by omega,and_self,↓reduceIte,
      Nat.mul_add_div (by decide : 4 > 0),Nat.div_eq_of_lt hj,Nat.add_zero,
      Nat.mul_add_mod,Nat.mod_eq_of_lt hj,he]
  have word (i : ℕ) (hi : i < 2^32) : (u i).toNat < 2^32 := by
    rw [toNat_ofNat_lt (by omega)]
    exact hi
  constructor
  · intro i hi
    exact aux _ (by omega) _ (ite_eq_left hi) (word _ ((x i).val_lt.trans (t.small.trans (by decide))))
  · intro i hi
    refine aux (1024+i) (by omega) _ ?_ ?_
    · simp only [content,ite_eq_right (by omega : ¬ 1024+i < 1024),
        ite_eq_left (by omega : 1024+i < 1536),Nat.add_sub_cancel_left]
    · exact word _ ((t.entry_lt f (Ownership.staged_lt hi)).trans (t.small.trans (by decide)))
  · intro i hi
    refine aux (1536+i) (by omega) _ ?_ ?_
    · simp only [content,ite_eq_right (by omega : ¬ 1536+i < 1024),
        ite_eq_right (by omega : ¬ 1536+i < 1536),Nat.add_sub_cancel_left]
    · exact word _ (shoupWord_lt _)

end

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt

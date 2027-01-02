import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileIndex
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileUpdate

/-! # Input, output and twiddle accesses of one group -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}


def cells (c s j g : ℕ) (l : Loc) := ∃ k < 2^j, cell c (slot s (2^j) g k) l
def fetch (b : Plan) (c s j g : ℕ) (l : Loc) := tables b c l ∨ cells c s j g l

structure JobPass (κ : Bool) (b : Plan) (d : Job) (heap : List Alloc) (c : b.Index)
    (s j : ℕ) (v : ℕ → ℕ) (M N : Mem) : Prop where
  u : Ready κ b d heap c
  levels : s+j ≤ b.n.log2
  lim : Small v
  src : contents b d c v M
  dst : contents b d c (Tile.pass d.toRow b.n κ s j v) N

namespace JobPass

variable {p x y a' q : ℕ}

theorem inside (w : JobPass κ b d heap c s j v M N) (hg : g < b.n/2^j)
    (hk : k < 2^j) : slot s (2^j) g k < b.n :=
  (groups w.u.h.powers w.levels).inside hg hk

theorem bound (w : JobPass κ b d heap c s j v M N) (hg : g < b.n/2^j)
    (hk : k < 2^j) : slot s (2^j) g k < 8192 :=
  ((w.inside hg hk).trans_le w.u.h.hi).trans (by decide)

theorem read (w : JobPass κ b d heap t.1 s j v M N) (hg : g < b.n/2^j)
    (hk : k < 2^j) (e : x = addr (slot s (2^j) g k)) :
    Load ((b.fast κ heap).env t) (fetch b t.1 s j g) M (.sp .shared) 4 (atShared x)
      (v (slot s (2^j) g k)) :=
  byLoad (w.src.value (t:=t) w.u.h (w.inside hg hk) w.lim (fun _ u => .inr ⟨_,hk,u⟩))
    (atShared_eq (w.bound hg hk) e)

theorem write (w : JobPass κ b d heap t.1 s j v M N) (hg : g < b.n/2^j)
    (hk : k < 2^j) (e : x = addr (slot s (2^j) g k))
    (f : y = Tile.pass d.toRow b.n κ s j v (slot s (2^j) g k)) :
    Store ((b.fast κ heap).env t) N (.sp .shared) 4 (atShared x) y
      (cell t.1 (slot s (2^j) g k)) :=
  byStore (w.dst.write (t:=t) w.u.h (w.inside hg hk) (pass_small _ _ _ _ _ _))
    (atShared_eq (w.bound hg hk) e) f

/-- Each level reads only the first half of its group. The stored table
has exactly half as many words as the coefficient row. -/
theorem tw (w : JobPass κ b d heap t.1 s j v M N) (g : ℕ) (h : p ≤ j)
    (hk : 2*(k%2^p+1) ≤ 2^p) (e : x = slot s (2^j) g k)
    (m : a' = mask (s+p)) (n : q = b.n.log2-(s+p)) :
    let z := twiddle b.n.log2 (s+p) (slot s (2^j) g k)
    let f := twOp x a' q
    let E := (b.fast κ heap).env t
    Load E (fetch b t.1 s j g) M (.sp .shared) 4 (sh 1024 f b.n)
      (root d.toRow (2*z)) ∧
    Load E (fetch b t.1 s j g) M (.sp .shared) 4 (sh 1024 f (b.n/2+b.n))
      (factor d.toRow b.n (2*z)) ∧ factor d.toRow b.n (2*z) < 2^32 := by
  have le := w.levels
  have hj : s+p ≤ b.n.log2 := by omega
  have lt := twiddle_lt w.u.h.powers hj (pow_dvd_pow 2 h) hk g
  have top := w.u.h.hi
  have f := twOp_eq hj (by have := w.u.h.high; omega) (lt.trans_le (by omega)) e m n
  have small := w.u.factor_lt (show 2*twiddle b.n.log2 (s+p) (slot s (2^j) g k) < b.n by omega)
  dsimp only
  rw [f,sh_eq rfl (by omega),sh_eq rfl (by omega)]
  exact ⟨w.src.getRoot w.u.h lt (fun _ => Or.inl),
    w.src.getFactor w.u.h lt small (fun _ => Or.inl),small⟩

end JobPass

theorem cellPair (l : Loc) :
    cell i (slot s 2 g 0) l ∨ cell i (slot s 2 g 1) l ∨ False ↔ cells i s 1 g l := by
  constructor
  · rintro (x|x|x)
    · exact ⟨0,by decide,x⟩
    · exact ⟨1,by decide,x⟩
    · exact x.elim
  · rintro ⟨k,hk,x⟩
    change k < 2 at hk
    interval_cases k <;> tauto

theorem cellFour (l : Loc) :
    cell i (slot s 4 g 0) l ∨ cell i (slot s 4 g 1) l ∨ cell i (slot s 4 g 2) l ∨
    cell i (slot s 4 g 3) l ∨ False ↔ cells i s 2 g l := by
  constructor
  · rintro (x|x|x|x|x)
    · exact ⟨0,by decide,x⟩
    · exact ⟨1,by decide,x⟩
    · exact ⟨2,by decide,x⟩
    · exact ⟨3,by decide,x⟩
    · exact x.elim
  · rintro ⟨k,hk,x⟩
    change k < 4 at hk
    interval_cases k <;> tauto

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

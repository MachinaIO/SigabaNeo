import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.SplitInput
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormV

/-!
# Three columns of partial sums and a single shared reduction table
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open WorkLayout
open NormV (reads save Group args_read)

def tile (w j c : ℕ) := 4*w*j+c
def Data.columns (d : Data) (w : ℕ) : Terms :=
  fun i => d.terms w (i/(4*w)) (i%(4*w))

def column (base w : ℕ) (work : Buffer) (j : ℕ) (c : Group w) :=
  duo work (pitch base w+tile w j c)

def columns (base w : ℕ) (work : Buffer) (c : Group w) (l : Loc) :=
  ∃ j < 3, column base w work j c l

def writes (base w : ℕ) (draw work : Buffer) : NormV.Id w → WriteSet :=
  output (save w draw) (columns base w work)

def world (base w : ℕ) (draw work : Buffer) (heap : List Alloc) (d : Data) : Mem :=
  fun l => match l with
    | .heap k _ => if k = draw.slot then draw.image 8 (halves (imageIndex w) (d.image base)) l
      else work.image 8 (sums (pitch base w) (d.columns w)) l
    | _ => (machine base w draw work heap).init l

/-- The snapshots differ only in the eight shared pairs of each block.
Heap writes have an effect only on the write set of each segment. -/
def memory (base w : ℕ) (draw work : Buffer) (heap : List Alloc) (d : Data) (j : ℕ) :=
  install (d.terms w j) (world base w draw work heap d)

variable {base w j k : ℕ} {draw work : Buffer} {heap : List Alloc} {d : Data}
    {c : Group w} {l : Loc}

theorem same {b i : ℕ} : memory base w draw work heap d j (.heap b i) =
    memory base w draw work heap d k (.heap b i) := rfl

theorem preserved (base w : ℕ) (draw work : Buffer) (heap : List Alloc) (d : Data) (j : ℕ)
    (l : Loc) (a : argsOnly l) :
    (machine base w draw work heap).init l = memory base w draw work heap d j l := by
  cases l with
  | byte _ idx _ =>
    cases idx
    · rfl
    · exact False.elim a
  | _ => exact False.elim a

theorem saved (base w : ℕ) (draw work : Buffer) (heap : List Alloc) (d : Data) (j : ℕ) :
    backed draw (memory base w draw work heap d j) (halves (imageIndex w) (d.image base)) := by
  intro b
  simp only [memory,install,world,ite_true]

theorem partials (h : Input base w draw work heap d) (j : ℕ) :
    backed work (memory base w draw work heap d j) (sums (pitch base w) (d.columns w)) := by
  intro b
  simp only [memory,install,world,ite_eq_right h.apart.symm]

theorem block_lt (c : Group w) : c.val < 4*w := by have := c.isLt; omega

theorem tile_mod (j : ℕ) (c : Group w) : tile w j c % (4*w) = c.val := by
  rw [tile,Nat.add_comm,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (block_lt c)]

theorem tile_div (j : ℕ) (c : Group w) : tile w j c / (4*w) = j := by
  rw [tile,Nat.add_comm,Nat.add_mul_div_left _ _ (by have := block_lt c; omega),
    Nat.div_eq_of_lt (block_lt c),zero_add]

theorem tile_lt (hj : j < 3) (c : Group w) : tile w j c < 12*w := by
  have := block_lt c
  unfold tile
  interval_cases j <;> omega

theorem term (d : Data) (j : ℕ) (c : Group w) :
    chunks (d.columns w) (tile w j c) = Reduction.block (d.terms w j c) := by
  rw [chunks,Data.columns,tile_div,tile_mod]

theorem separate (apart : draw.slot ≠ work.slot) :
    Separate (n := (4*w)*1*1) (reads base w draw work) (save w draw) (columns base w work) where
  inputs := NormV.privateData base w draw work
  writes c l a b := by
    obtain ⟨j,lim,hj⟩ := a
    exact source_free (start := pitch base w) (p := work) (⟨tile w j c,tile_lt lim c⟩ :
      Fin (12*w)) l hj b.1
  exclusive c e l a b := by
    obtain ⟨j,_,hj⟩ := a
    obtain ⟨k,_,hk⟩ := b
    have h : tile w j c = tile w k e := Nat.add_left_cancel (duo_unique hj hk)
    exact Fin.ext ((tile_mod _ _).symm.trans ((congrArg (·%(4*w)) h).trans (tile_mod _ _)))
  different _ _ l a b := by
    obtain ⟨_,_,ha⟩ := a
    obtain ⟨i,hi,_⟩ := duo_heap ha
    obtain ⟨j,hj,_⟩ := duo_heap b
    exact apart (Loc.heap.inj (hj.symm.trans hi)).1
  heap _ _ _ a := by obtain ⟨_,_,ha⟩ := a; exact duo_shared ha

def resultPtr (base w : ℕ) (work : Buffer) (c : Group w) :=
  u work.addr + wide (u (c.val%(4*w))) 16 + u (16*pitch base w)

theorem cells (h : Input base w draw work heap d) (t : NormV.Id w) (c : Group w) (hj : j < 3) :
    let p := resultPtr base w work c
    Stores (pitch base w) ((machine base w draw work heap).env t) (memory base w draw work heap d j)
      work (tile w j c) (Reduction.block (d.terms w j c)) (off p (16*(4*w*j))) (off p (16*(4*w*j)+8)) := by
  have addr : resultPtr base w work c = addPtr work.addr (16*(c.val+pitch base w)) := by
    rw [resultPtr,NormV.offset h.width work c,addPtr,UInt64.add_assoc,← UInt64.ofNat_add,
      Nat.mul_add,addPtr]
  have size := tile_lt hj c
  have out := stores (i := tile w j c) h.target h.admit rfl (partials h j) (by omega) t _ rfl
  rw [term] at out
  dsimp only
  rw [addr]
  simp only [off_eq,addPtr,u,← UInt64.ofNat_add] at out ⊢
  convert out using 1
  · rfl
  all_goals exact congrArg UInt64.ofNat (by unfold tile; omega)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Split

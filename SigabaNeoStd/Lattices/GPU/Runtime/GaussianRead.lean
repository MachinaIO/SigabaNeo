import SigabaNeoStd.Lattices.GPU.Runtime.GaussianFields
import SigabaNeoStd.Lattices.GPU.Runtime.Correction
import SigabaNeoStd.Lattices.GPU.Runtime.GaussianBounds

namespace SigabaNeo.Lattices.GPU.Runtime.GaussianSample
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4500000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
local notation "D" => (B*B)
variable {j k n m a y f w : ℕ} {c : Cursor} {r : Draw}

/-! One read, including a possible word boundary or an empty tape. -/
open IntOp

def cursorAddr (v : Input) (L : PtxHeapLayout 0 1) (i : ℕ) (c : Cursor) :=
  atWord L.coinsAddr i v.words c.used

theorem initialPtr (v : Input) (L : PtxHeapLayout 0 1) (i : ℕ) :
    plus L.coinsAddr (scaled (low i v.words) 3) = cursorAddr v L i .empty := by
  simp only [cursorAddr,Cursor.empty,atWord,plus_eq,zero_add,low_eq,Nat.mod_mod]

theorem left_lt (h : Valid v) (c : Cursor) : c.left v.words < B :=
  (Nat.sub_le ..).trans_lt h.words

theorem short (ok : c.Valid v.words) (l : n ≤ 64) :
    taken (ltU 32 c.avail n) = decide (c.avail < n) := by
  have := ok.avail
  exact lt_branch (by omega) (by omega)

theorem read_empty (v : Input) (i : ℕ) (lt : c.avail < n) (z : c.left v.words = 0) :
    v.read i c n = ⟨0,c,false⟩ := by
  rw [Input.read,ite_eq_right (by unfold Input.budget Cursor.remaining;omega)]

theorem buffered (v : Input) (i : ℕ) (ok : c.Valid v.words) (l : n ≤ 64) (a : ¬c.avail < n) :
    let next := (v.read i c n).cur
    mask c.buffer (2^n-1) = (v.read i c n).value ∧
    c.used = next.used ∧ sub32 c.avail n = next.avail ∧
    shr c.buffer n = next.buffer ∧ (v.read i c n).ok = true := by
  have := ok.avail
  have e : n ≤ v.budget c := by unfold Input.budget Cursor.remaining;omega
  simp only [Input.read,e,ite_true,Cursor.after,Cursor.take,Cursor.source,a,ite_false,
    mask_eq _ l,sub32_eq (show c.avail < 2^32 by omega) (Nat.le_of_not_gt a),
    shr_eq ok.buffer l,and_self]

theorem refill (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work)
    (access : Accesses P.init M R) (ok : c.Valid v.words)
    (l : n ≤ 64) (a : c.avail < n) (nz : c.left v.words ≠ 0) :
    let next := (v.read i c n).cur
    let x := v.xs i c.used
    let used := sub32 n c.avail
    Load (P.env t) R M (.sp .global) 8 (Regs.offset (cursorAddr v L i c) 0) x ∧
    mask (join (scaled x c.avail) c.buffer) (2^n-1) = (v.read i c n).value ∧
    plus (cursorAddr v L i c) 8 = cursorAddr v L i next ∧
    plus (c.left v.words) 18446744073709551615 = next.left v.words ∧
    sub32 64 used = next.avail ∧ leftover x used = next.buffer ∧ (v.read i c n).ok = true := by
  have e : n ≤ v.budget c := by unfold Input.budget Cursor.remaining;omega
  have use := ok.more e a
  have lt := left_lt h c
  have hx : v.xs i c.used < B := coin_lt ..
  refine ⟨readCoin d t access (x:=v.x) (words:=v.words) rfl hi use,?_⟩
  simp only [Input.read,e,ite_true,Cursor.after,Cursor.take,Cursor.source,a,
    sub32_eq (show n < 2^32 by omega) a.le]
  refine ⟨?_,Cursor.ptrNext _ _ _ _,?_,sub32_eq (by decide) (by omega),leftover_eq hx (by omega),trivial⟩
  · rw [mask_eq _ l,join_eq _ ok.small ok.avail.le,Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 l)]
  · rw [plus_eq];unfold base Cursor.left at *;dsimp only;omega

def alive (x : ℕ) := AluOp.apply (.setp .ne 16 true) [AluOp.apply (.and 16) [x,255],0]
def dead (x : ℕ) := AluOp.apply (.setp .eq 16 true) [AluOp.apply (.and 16) [x,255],0]
def zero16 (x : ℕ) := AluOp.apply (.setp .eq 16 true) [x,0]
def parity (x : ℕ) := AluOp.apply (.and 16) [AluOp.apply (.cvt 16 64 false) [x],1]

theorem alive_eq (b : Bool) : alive b.toNat = bit b := by cases b <;> rfl
theorem dead_eq (b : Bool) : dead b.toNat = bit (!b) := by cases b <;> rfl
theorem zero16_eq (l : x < 2) : zero16 x = bit (decide (x=0)) := by
  interval_cases x <;> rfl
theorem parity_eq (n : ℕ) : parity n = n%2 := by
  change ((n%B%2^16) &&& 1)%2^16 = _
  rw [Nat.and_one_is_mod];omega

theorem reject_eq (l : x < B) (b : n < B) (ok : Bool) :
    taken (both (alive ok.toNat) (geU 64 x n)) = (ok && decide (n ≤ x)) := by
  rw [alive_eq,geU_eq l b,both_eq,taken_bit]

end SigabaNeo.Lattices.GPU.Runtime.GaussianSample

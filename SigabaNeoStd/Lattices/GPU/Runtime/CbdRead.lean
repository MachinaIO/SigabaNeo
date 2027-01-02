import SigabaNeoStd.Lattices.GPU.Runtime.CbdPass

namespace SigabaNeo.Lattices.GPU.Runtime.Cbd
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

open Regs Reduction DoubleWord BitOps Sample
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 0 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}
variable {j k n : ℕ} {c : Cursor}

/-! Register values immediately after a variable-width tape read. -/
def ptr (v : Input) (L : PtxHeapLayout 0 1) (i : ℕ) (c : Cursor) :=
  atWord L.coinsAddr i v.words c.used

theorem initialPtr (v : Input) (L : PtxHeapLayout 0 1) (i : ℕ) :
    plus L.coinsAddr (scaled (low i v.words) 3) = ptr v L i .empty := by
  simp only [ptr,Cursor.empty,atWord,plus_eq,zero_add,low_eq,Nat.mod_mod]

theorem available (h : Valid v) (i : ℕ) (e : enough v c) (hj : j < v.rounds) :
    let a := (v.pass i c j).cursor
    a.Valid v.words ∧ v.width j ≤ a.remaining v.words := by
  obtain ⟨b,z⟩ := validPass h i e hj.le
  have := e.2
  have := (h.active hj).1
  exact ⟨b,by unfold Input.width;omega⟩

theorem test (h : Valid v) (hj : j < v.rounds) (b : c.Valid v.words) :
    IntOp.taken (IntOp.ltU 32 c.avail (chunk v j)) = decide (c.avail < v.width j) := by
  have := b.avail
  have := (h.active hj).2.2.1
  rw [chunk_eq h hj,IntOp.lt_branch (by omega) (by omega)]

theorem buffered (h : Valid v) (i : ℕ) (hj : j < v.rounds) (b : c.Valid v.words)
    (a : ¬c.avail < v.width j) :
    let next := c.after (v.xs i) (v.width j)
    lowMask c.buffer (rawWidth v j) = c.take (v.xs i) (v.width j) ∧
    c.used = next.used ∧ sub32 c.avail (chunk v j) = next.avail ∧
    shr c.buffer (chunk v j) = next.buffer := by
  have := b.avail
  have hn := (h.active hj).2.2.1
  simp only [Cursor.after,Cursor.take,Cursor.source,a,ite_false,chunk_eq h hj,rawWidth_eq h hj,
    lowMask_eq _ hn,sub32_eq (show c.avail < 2^32 by omega) (Nat.le_of_not_gt a),
    shr_eq b.buffer hn,and_self]

theorem refill (h : Valid v) (d : Device v.call P L code) (hi : i < v.fmt.work)
    (r : Accesses P.init M R) (hj : j < v.rounds) (b : c.Valid v.words)
    (draw : v.width j ≤ c.remaining v.words) (a : c.avail < v.width j) :
    let next := c.after (v.xs i) (v.width j)
    let x := v.xs i c.used
    let used := sub32 (chunk v j) c.avail
    IntOp.taken (AluOp.apply (.setp .eq 64 true) [c.left v.words,0]) = false ∧
    Load (P.env t) R M (.sp .global) 8 (Regs.offset (ptr v L i c) 0) x ∧
    lowMask (join (scaled x c.avail) c.buffer) (rawWidth v j) = c.take (v.xs i) (v.width j) ∧
    plus (ptr v L i c) 8 = ptr v L i next ∧
    plus (c.left v.words) 18446744073709551615 = next.left v.words ∧
    sub32 64 used = next.avail ∧ leftover x used = next.buffer := by
  have use := b.more draw a
  have lt : c.left v.words < B := (Nat.sub_le ..).trans_lt h.words
  have nz : c.left v.words ≠ 0 := by unfold Cursor.left;omega
  have hx : v.xs i c.used < B := coin_lt ..
  have hn := (h.active hj).2.2.1
  refine ⟨(zero64 lt).trans (decide_eq_false nz),
    readCoin d t r (x:=v.x) (words:=v.words) rfl hi use,?_⟩
  simp only [Cursor.after,Cursor.take,Cursor.source,a,ite_true,chunk_eq h hj,rawWidth_eq h hj,
    sub32_eq (show v.width j < 2^32 by omega) a.le]
  refine ⟨?_,Cursor.ptrNext _ _ _ _,?_,sub32_eq (by decide) (by omega),leftover_eq hx (by omega)⟩
  · rw [lowMask_eq _ hn,join_eq _ b.small b.avail.le,
      Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 hn)]
  · rw [plus_eq];unfold base Cursor.left at *;dsimp only;omega

end SigabaNeo.Lattices.GPU.Runtime.Cbd

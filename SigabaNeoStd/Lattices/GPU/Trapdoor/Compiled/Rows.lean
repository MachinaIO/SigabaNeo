import SigabaNeoStd.GPU.PTX.Block.Coordinates
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Limits

/-! # A grid of fixed-width rows with a partial last block in each row -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Rows

open Lachesis Lachesis.Front PtxSym.Block.Coordinates Launch

abbrev dims (n r : ℕ) := (blocks n,r,1)
abbrev Threads (n r : ℕ) := Fin (Lachesis.PTX.vol (dims n r)) × Fin 256

variable {n r : ℕ}

def x (t : Threads n r) := (pos (dims n r) t.1).1*256+t.2.val%256
def y (t : Threads n r) := (pos (dims n r) t.1).2.1

/-- Inactive threads receive distinct indices beyond the logical extent. -/
def index (t : Threads n r) :=
  if x t < n then n*y t+x t else n*r+(t.1.val*256+t.2.val)

theorem x_lt (hn : 0 < n) (t : Threads n r) : x t < n+256 := by
  have b : 0 < blocks n := by unfold blocks; omega
  have c : (pos (dims n r) t.1.val).1 < blocks n := Nat.mod_lt _ b
  unfold x
  unfold blocks at c
  omega

theorem y_lt (hr : 0 < r) (t : Threads n r) : y t < r := Nat.mod_lt _ hr

theorem active (hr : 0 < r) (t : Threads n r) : index t < n*r ↔ x t < n := by
  unfold index
  split
  · rename_i h
    exact iff_of_true (bound h (y_lt hr t)) h
  · exact iff_of_false (not_lt.mpr (Nat.le_add_right ..)) (by assumption)

theorem column {t : Threads n r} (h : x t < n) : index t%n = x t := by
  rw [index,ite_eq_left h,low h]

theorem row {t : Threads n r} (h : x t < n) : index t/n = y t := by
  rw [index,ite_eq_left h,high h]

theorem unique (hr : 0 < r)
    (t u : Threads n r) (eq : index t = index u) : t = u := by
  have ht := t.2.isLt
  have hu := u.2.isLt
  by_cases hit : x t < n
  · have hit' : x u < n := (active hr u).mp (eq ▸ (active hr t).mpr hit)
    have a : y t = y u := by rw [← row hit,eq,row hit']
    have b : x t = x u := by rw [← column hit,eq,column hit']
    have ct : t.1.val / blocks n < r := by
      apply (Nat.div_lt_iff_lt_mul (by unfold blocks; omega)).2
      simpa [Lachesis.PTX.vol,dims,Nat.mul_comm] using t.1.isLt
    have cu : u.1.val / blocks n < r := by
      apply (Nat.div_lt_iff_lt_mul (by unfold blocks; omega)).2
      simpa [Lachesis.PTX.vol,dims,Nat.mul_comm] using u.1.isLt
    simp only [y,x,pos,dims,Nat.mod_eq_of_lt ht,Nat.mod_eq_of_lt hu,
      Nat.mod_eq_of_lt ct,Nat.mod_eq_of_lt cu] at a b
    have same : t.1.val % blocks n = u.1.val % blocks n := by omega
    have sameBlock : t.1.val = u.1.val := by
      rw [← Nat.div_add_mod t.1.val (blocks n),a,same,Nat.div_add_mod]
    exact Prod.ext (Fin.ext sameBlock) (Fin.ext (by omega))
  · have miss : ¬x u < n := by rw [← active hr u,← eq,active hr t]; assumption
    rw [index,ite_eq_right hit,index,ite_eq_right miss] at eq
    exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem cover (hn : 0 < n) {i : ℕ} (hi : i < n*r) : ∃ t : Threads n r, index t = i := by
  have a := Nat.mod_lt i hn
  have b : i/n < r := (Nat.div_lt_iff_lt_mul hn).mpr (by rwa [Nat.mul_comm])
  have c : (i%n)/256 < blocks n := by unfold blocks; omega
  let p := ((i%n)/256,i/n,0)
  let t : Threads n r := (⟨linearIndex (dims n r) p,volume c b (by decide : 0 < 1)⟩,
    ⟨i%n%256,Nat.mod_lt _ (by decide)⟩)
  have back : pos (dims n r) t.1.val = p := reconstruct c b
  have hx : x t = i%n := by
    rw [x,back]
    change i%n/256*256+i%n%256%256 = _
    omega
  have hy : y t = i/n := by rw [y,back]
  exact ⟨t,by rw [index,ite_eq_left (hx.trans_lt a),hx,hy,Nat.div_add_mod]⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Rows

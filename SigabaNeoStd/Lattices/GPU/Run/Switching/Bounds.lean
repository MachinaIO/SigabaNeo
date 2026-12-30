import SigabaNeoStd.Lattices.GPU.Run.Switching.Transform

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


/-! Bounds for block and table indices. These are independent of the
numeric entries in the table. -/

namespace Dimensions

variable {m : Mode} (p : Dimensions m) (c : Fin p.grid)

theorem tiles : p.grid = 4*(p.rows*p.cols) := by rw [grid_eq,count,Nat.mul_assoc]

theorem pair_lt : c.val/4 < p.rows*p.cols := by
  have h := c.isLt
  have := p.tiles
  omega

theorem row_lt : p.row c < p.rows := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm];exact p.pair_lt c)

theorem col_lt : p.col c < p.cols := Nat.mod_lt _ p.cols_pos

theorem col_table : p.col c < m.tables p.l := by
  have h := p.col_lt c
  cases m <;> simp only [cols,Mode.cols,Mode.tables] at * <;> omega

theorem rows_le : p.rows < 2^30 := by have := p.bound; have := p.small; omega
theorem cols_le : p.cols < 2^30 := by have := p.bound; have := p.small; omega

theorem row_le : p.row c < 2^30 := (p.row_lt c).trans p.rows_le
theorem col_le : p.col c < 2^30 := (p.col_lt c).trans p.cols_le

theorem tables_le : m.tables p.l ≤ 2^30 := by
  have := p.cols_le
  cases m <;> simp only [cols,Mode.cols,Mode.tables] at * <;> omega

theorem inv_table (hc : c.val < 4*p.rows) : p.invLimb c < m.tables p.l := by
  have := p.enough
  cases m <;> simp only [rows,Mode.rows,Mode.cols,Mode.tables,invLimb,Mode.inverse] at * <;> omega

theorem inv_small (hc : c.val < 4*p.rows) : p.invLimb c < 2^30 :=
  (p.inv_table c hc).trans_le p.tables_le

theorem src_lt (hc : c.val < 4*p.rows) : p.srcRow c < m.srcRows p.l := by
  cases m with
  | up =>
    change c.val < 4*p.l at hc
    change c.val/4 < 3*p.l
    omega
  | down =>
    change c.val < 8 at hc
    change c.val/4*(p.l+1)+p.l < 2*(p.l+1)
    have h : c.val/4 = 0 ∨ c.val/4 = 1 := by omega
    rcases h with h|h <;> rw [h] <;> simp <;> omega

theorem read_lt : p.readBlock c < 4*p.rows := by
  have := p.row_lt c
  unfold readBlock
  omega

theorem source_lt {i : ℕ} (hc : c.val < 4*p.rows) (hi : i < 2048) :
    8192*p.srcRow c + Tile.line.pos c i < p.srcLen := by
  have := p.src_lt c hc
  have := Tile.line.pos_lt c hi
  unfold srcLen
  omega

theorem table_lt {j i : ℕ} (hj : j < m.tables p.l) (hi : i < 49168) :
    49168*j + i < p.tabLen := by unfold tabLen;omega

theorem out_lt (a : Tile) {i : ℕ} (hi : i < 2048) : a.word c i < p.outLen :=
  a.word_lt (by rw [← p.tiles];exact c.isLt) hi

theorem skip_line (i : ℕ) : p.skip (Tile.line.owner i) ↔ p.skip (Tile.column.owner i) := by
  unfold skip row col
  have eq : Tile.line.owner i / 4 = Tile.column.owner i / 4 := by simp [Tile.owner];omega
  rw [eq]

theorem skip_word (a : Tile) {i : ℕ} (hi : i < 2048) :
    p.skip (Tile.column.owner (a.word c i)) ↔ p.skip c := by
  cases a
  · rw [← p.skip_line,Tile.owner_word _ _ hi]
  · rw [Tile.owner_word _ _ hi]

end Dimensions

end SigabaNeo.Lattices.GPU.Switching

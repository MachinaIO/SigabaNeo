import SigabaNeoStd.Lattices.GPU.Run.Raw.Matrix
import SigabaNeoStd.Lattices.GPU.Run.WordIO
import SigabaNeoStd.Lattices.GPU.Run.Dwords
import SigabaNeoStd.GPU.PTX.Native.Heap

namespace SigabaNeo.Lattices.GPU.Raw
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

/-! Exact-width views for packed matrix words. -/

def truncate (w : ℕ) (x : UInt64) : UInt64 := if w = 4 then low32 x else x

def array (w n : ℕ) (f : ℕ → UInt64) :=
  if w = 4 then ofDwords n f else ofWords n f

variable {w n i j : ℕ} {f : ℕ → UInt64} {e : Env Reg Loc} {m : Mem}
  {L : Native.Layout} {ins : Native.Inputs} {sz : Native.Sizes}

theorem length (hw : w = 4 ∨ w = 8) (n : ℕ) (f : ℕ → UInt64) :
    (array w n f).size = w*n := by
  rcases hw with rfl|rfl <;> simp [array,ofWords_size]

theorem truncate_val (hw : w = 4 ∨ w = 8) (x : UInt64) :
    (truncate w x).toNat = x.toNat % 2^(8*w) := by
  rcases hw with rfl|rfl
  · exact low32_toNat x
  · exact (Nat.mod_eq_of_lt x.toNat_lt).symm

theorem byte (hw : w = 4 ∨ w = 8) (hi : i < n) (hj : j < w) :
    ((array w n f).data.getD (w*i+j) 0).toNat =
      bits (truncate w (f i)).toNat (8*j) 8 := by
  rcases hw with rfl|rfl
  · exact ofDwords_byte hi j hj
  · exact ofWords_byte f hi hj

theorem load (h : Native.Heap e m L ins sz) (hw : w = 4 ∨ w = 8) (a : Fin 2)
    (input : ins a = array w n f) (hi : i < n) :
    Load e (Block.ro 1) m .generic w (addPtr (L.inAddrs a) (w*i)).toNat
      (truncate w (f i)).toNat := by
  refine h.load _ _ _ hw (Nat.mul_mod_right _ _) ?_ _ ?_ ?_
  · rw [input,length hw,← Nat.mul_succ]
    exact Nat.mul_le_mul_left w hi
  · rw [truncate_val hw]
    exact Nat.mod_lt _ (by positivity)
  · rw [input]
    exact fun j hj => byte hw hi hj

theorem store (h : Native.Heap e m L ins sz) (hw : w = 4 ∨ w = 8)
    (size : sz 0 = w*n) (hi : i < n) :
    Store e (results m 0 (fun _ : Fin 1 => array w n f)) .generic w
      (addPtr (L.outAddrs 0) (w*i)).toNat (truncate w (f i)).toNat (bytes 6 (w*i) w) := by
  refine h.store _ _ hw (Nat.mul_mod_right _ _) ?_ _ _ ?_
  · rw [size,← Nat.mul_succ]
    exact Nat.mul_le_mul_left w hi
  · intro j hj
    rw [byte hw hi hj,truncate_val hw,Nat.mod_mod]

end SigabaNeo.Lattices.GPU.Raw

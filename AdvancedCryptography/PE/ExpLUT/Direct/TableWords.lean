import PE.ExpLUT.Impl.TableSpec
import SigabaNeoStd.Circuit.Ops.Direct.Field
import SigabaNeoStd.Circuit.RingOps.Direct.Routing

/-! Address and bit-order laws for the NAND table decoder. -/
namespace AdvancedCryptography.ExpLUT.Arch.NAND

open SigabaNeo.Circuit.Direct.Kernels
open Cslib SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open SigabaNeo.Lattices SigabaNeo.Lattices.Algo
open Block Mersenne Compiler
set_option autoImplicit false
set_option maxHeartbeats 800000
open AdvancedCryptography.PE.BranchingProgram Growing
namespace Tables
open TableSpec


variable {s a n t i j k : Nat} {x : Bus} {bs : List Bool}

theorem width_eq (hs : 0 < s) : (s*256-1).log2+1 = tableAddress s := by
  apply Nat.le_antisymm
  · have := le_pow_tableAddress s
    exact (Nat.log2_lt (by omega : s*256-1 ≠ 0)).mpr (by omega)
  · rw [tableAddress,Nat.clog_le_iff_le_pow (by decide)]
    have h : s*256-1 < 2^((s*256-1).log2+1) := Nat.lt_log2_self
    omega

theorem read_bits (u : Nat) (hi : i<a) :
    stream (toBits a u) i = u.testBit i := by
  rw [← testBit_eq_toBits]
  simp [stream,List.getD,hi]

theorem read_value (bs : List Bool) (i : Nat) : (val bs).testBit i = stream bs i := by
  by_cases hi : i < bs.length
  · simpa only [toBits_val] using (read_bits (val bs) hi).symm
  · rw [stream_after (Nat.le_of_not_lt hi),Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le
      (val_lt bs) (Nat.pow_le_pow_right (by decide) (by omega : bs.length ≤ i)))]

theorem read_blocks {f : Nat → List Bool} (hl : ∀ j < n, (f j).length = a)
    (hj : j<n) (hi : i<a) : stream (concatN n f) (j*a+i) = stream (f j) i := by
  have step := block_concatN hl j
  rw [ite_eq_left hj] at step
  rw [← step,block,stream_take,ite_eq_left hi,stream_drop]

theorem reduced (hs : 0 < s) (hs' : s < 2^a) (hx : ∀ u, x u = stream bs u)
    (p : Nat) (hi : i<a) :
    (reduceBy a a s).run (Pin.read x ∘ pins p) i = (blkv a bs p % s).testBit i := by
  let z := (bs.drop p).take a
  have hz : val z < 2^a := Nat.lt_of_lt_of_le (val_lt z)
    (Nat.pow_le_pow_right (by decide) (by simp [z]))
  rw [← val_take_drop,reduceBy,seq_run,pair_run,wire_id]
  apply rem_exact _ hz hs' hs _ _ _ hi
  · intro j hj
    simp only [append_left hj,pin_read,hx,read_value,z,stream_take,ite_true,hj,stream_drop]
  · intro j _
    rw [append_right,constant_run]

theorem address_lt (hs : 0 < s) (u : Nat) :
    address s u < 2^tableAddress s := by
  rw [address,tableIndex_eq]
  exact (Nat.mod_lt _ (by omega : 0<256*s)).trans_le (le_pow_tableAddress s)

/-- Canonical transitions and final-layer bits in one ordered bus. -/
def canonical (hs : 0 < s) (t : Nat) (bs : List Bool) :=
  layerTableWord hs (decodeLayerTable hs t bs)

theorem size (hs : 0 < s) (t : Nat) (bs : List Bool) :
    (canonical hs t bs).length = t*2^tableAddress s*tableAddress s + 2^tableAddress s := by
  simp only [canonical,layerTableWord,List.length_append,List.length_map,List.length_range]
  rw [length_concatN (K:=tableAddress s) (by intros;simp)]

theorem transition (hs : 0 < s) (bs : List Bool) (hj : j<t*2^tableAddress s)
    (hi : i<tableAddress s) :
    stream (canonical hs t bs) (j*tableAddress s+i) =
      (tableEntry hs (decodeLayerTable hs t bs) (j/2^tableAddress s) (j%2^tableAddress s)).testBit i := by
  rw [canonical,layerTableWord,stream_append,length_concatN (K:=tableAddress s) (by intros;simp),
    append_left (word_index hj hi),read_blocks (by intros;simp) hj hi,read_bits _ hi]

theorem final_bit (hs : 0 < s) (t : Nat) (bs : List Bool) (hi : i<2^tableAddress s) :
    stream (canonical hs t bs) (t*2^tableAddress s*tableAddress s+i) =
      stream bs (t*2^tableAddress s*tableAddress s+address s i) := by
  rw [canonical,layerTableWord,stream_append,length_concatN (K:=tableAddress s) (by intros;simp),
    append_right]
  simp [stream,List.getD,hi,tableEntry_decode,address,tableIndex_eq,rd]

end Tables

end AdvancedCryptography.ExpLUT.Arch.NAND

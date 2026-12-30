import SigabaNeoStd.GPU.PTX.Block.Output
import SigabaNeoStd.Lattices.GPU.Run.Words

namespace SigabaNeo.Lattices.GPU
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front

/-! Eight-byte transfers through the descriptors of a parallel kernel. -/

variable {n i j : ℕ}

theorem ofWords_byte (v : ℕ → UInt64) (hi : i < n) (hj : j < 8) :
    ((ofWords n v).data.getD (8*i+j) 0).toNat = bits (v i).toNat (8*j) 8 := by
  have h : 8*i+j < (ofWords n v).data.size := by
    change 8*i+j < (ofWords n v).size
    rw [ofWords_size]
    omega
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem h,Option.getD_some,
      ofWords_get,show (8*i+j)/8 = i by omega,show (8*i+j)%8 = j by omega]
  rw [← UInt8.toNat_toUInt64]
  exact u64_byte_extract_toNat _ j hj

variable {I O : ℕ} {L : PtxHeapLayout I O} {params : List UInt64}
  {ins : Fin I → ByteArray} {sizes : Fin O → ℕ} {e : Env Reg Loc} {M : Mem}

theorem read64 (v : View e M L params ins sizes) (a : Fin I) (hi : 8*i+8 ≤ (ins a).size) :
    Load e (ro O) M (.sp .global) 8 (addPtr (L.inAddrs a) (8*i)).toNat
      (wordAt (ins a) i).toNat := by
  apply v.read a _ _ (.inr rfl) (by omega) hi _ (UInt64.toNat_lt _)
  have h : readU64LE (ins a) (8*i) = some (wordAt (ins a) i) := by
    change 8*i+8 ≤ (ins a).data.size at hi
    unfold wordAt readU64LE
    rw [dite_eq_left hi]
    rfl
  intro j hj
  obtain ⟨hk,eq⟩ := readU64LE_byte_bits h j hj
  rw [Array.getD_eq_getD_getElem?,Array.getElem?_eq_getElem hk,Option.getD_some]
  exact eq

theorem write64 (v : View e M L params ins sizes) (a : Fin O)
    {outs : Fin O → ByteArray} {status : UInt32} {base : Mem} {f : ℕ → UInt64}
    (out : outs a = ofWords n f) (sz : sizes a = 8*n) (hi : i < n) :
    Store e (results base status outs) (.sp .global) 8 (addPtr (L.outAddrs a) (8*i)).toNat
      (f i).toNat (bytes (6+a.val) (8*i) 8) := by
  apply v.store (.inr rfl) (by omega) (by omega)
  intro k hk
  rw [out,ofWords_byte f hi hk,Nat.mod_eq_of_lt (f i).toNat_lt]

end SigabaNeo.Lattices.GPU

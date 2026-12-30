import SigabaNeoStd.GPU.PTX.Stores
import SigabaNeoStd.Lattices.GPU.Run.Check

namespace SigabaNeo.Lattices.GPU

def oneByte (x : UInt8) : ByteArray := ⟨#[x]⟩

def byteAt (b : ByteArray) (k : ℕ) := b.data.getD k 0

abbrev byteWord (x : UInt8) := UInt64.ofNat x.toNat

theorem byteWord_nat (x : UInt8) : (byteWord x).toNat = x.toNat :=
  (UInt64.toNat_ofNat').trans (Nat.mod_eq_of_lt (by have := x.toNat_lt; omega))

theorem byteAt_eq (b : ByteArray) (k : ℕ) (h : k < b.data.size) :
    b.data[k] = byteAt b k := by
  rw [byteAt, Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem h, Option.getD_some]

theorem oneByte_eq (x : UInt8) (o : ℕ) (ho : o < (oneByte x).data.size) :
    (oneByte x).data[o] = x := by
  change o < 1 at ho
  obtain rfl : o = 0 := by omega
  rfl

end SigabaNeo.Lattices.GPU

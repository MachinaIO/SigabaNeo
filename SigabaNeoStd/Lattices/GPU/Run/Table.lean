import SigabaNeoStd.GPU.PTX.Sym

/-! Shared layout and raw u64 operations of the ABI v1 RNS table kernels. -/
namespace SigabaNeo.Lattices.GPU

def address (x : UInt64) (i : ℕ) := x + UInt64.ofNat (8*i)

def correct (q z : UInt64) := z - (if z.toNat < q.toNat then 0 else q)

/-- Word operations after nvcc's single conditional correction. The input
type is raw u64, so this also specifies unreduced and overflowing inputs. -/
def Matrix.add (q a b : UInt64) : UInt64 :=
  correct q (a + b)

def Matrix.sub (q a b : UInt64) : UInt64 :=
  a - b + (if a.toNat < b.toNat then q else 0)

def Matrix.neg (q a : UInt64) : UInt64 := (if a = 0 then 0 else q) - a

end SigabaNeo.Lattices.GPU

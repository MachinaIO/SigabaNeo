import SigabaNeoStd.Lattices.GPU.Run.Dwords
import SigabaNeoStd.Lattices.GPU.Run.Words
import SigabaNeoStd.GPU.PTX.Block.Symbolic

namespace AdvancedCryptography.ExpLUT.GPU
open SigabaNeo SigabaNeo.Lattices SigabaNeo.Lattices.GPU
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 16384
set_option maxHeartbeats 2100000

/-! The two output planes encode the full 16 by 16 bit product, including
the largest input pair. Each remainder uses the exact reciprocal and shift
selected by nvcc for its modulus. -/

abbrev Plane := ℕ → UInt16

def widen (a : UInt16) := u a.toNat

theorem widen_nat (a : UInt16) : (widen a).toNat = a.toNat :=
  toNat_ofNat_lt (by have := a.toNat_lt; omega)

def limbs (x : Plane) : ByteArray :=
  ⟨Array.ofFn fun i : Fin 512 => UInt8.ofNat (bits (x (i.val / 2)).toNat (8*(i.val % 2)) 8)⟩

@[simp] theorem limbs_size (x : Plane) : (limbs x).size = 512 := by
  simp [limbs,ByteArray.size]

theorem limbs_byte (x : Plane) {i : ℕ} (hi : i < 256) (j : ℕ) (hj : j < 2) :
    ((limbs x).data.getD (2*i+j) 0).toNat = bits (widen (x i)).toNat (8*j) 8 := by
  have hb : 2*i+j < (limbs x).data.size := by
    change 2*i+j < (limbs x).size; rw [limbs_size]; omega
  rw [Array.getD_eq_getD_getElem?, Array.getElem?_eq_getElem hb, Option.getD_some,widen_nat]
  simp only [limbs,Array.getElem_ofFn,show (2*i+j)/2 = i by omega,
    show (2*i+j)%2 = j by omega,UInt8.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))

def product (x y : UInt16) := x.toNat * y.toNat

theorem bound (x y : UInt16) : product x y < 2^32 := by
  have h := Nat.mul_lt_mul'' x.toNat_lt y.toNat_lt
  exact h

theorem product_eq (x y : UInt16) : wide16 (widen y) (widen x) = u (product x y) := by
  rw [wide16,widen_nat,widen_nat,Nat.mod_eq_of_lt (y.toNat_lt : y.toNat < 2^16),
    Nat.mod_eq_of_lt (x.toNat_lt : x.toNat < 2^16),Nat.mul_comm]
  rfl

def raw (z r s p : UInt64) :=
  low32 (z - low32 (low32 (shrw 64 (wide z r) s) * p))

theorem raw_eq {z r s p : ℕ} (hz : z < 2^32) (hr : r < 2^32) (hs : s < 64)
    (hp : 0 < p) (lo : 2^s ≤ r*p) (hi : z * (r*p-2^s) < 2^s) :
    raw (u z) (u r) (u s) (u p) = u (z%p) := by
  have hd := recip_div hp (by positivity : 0 < 2^s) lo hi
  have hm : z*r < 2^64 := by have h := Nat.mul_lt_mul'' hz hr; exact h
  have hq : z/p < 2^32 := lt_of_le_of_lt (Nat.div_le_self z p) hz
  have hle := Nat.div_mul_le_self z p
  have he : wide (u z) (u r) = u (z*r) := by
    rw [wide,toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega),
      Nat.mod_eq_of_lt hz,Nat.mod_eq_of_lt hr]
  rw [raw,he,shr_ofNat hm hs,hd,low32_ofNat hq,← UInt64.ofNat_mul,
    low32_ofNat (lt_of_le_of_lt hle hz),← UInt64.ofNat_sub hle,low32_ofNat (by omega)]
  have := Nat.div_add_mod z p
  rw [Nat.mul_comm] at this
  exact congrArg u (by omega)

theorem first (x y : UInt16) :
    raw (wide16 (widen y) (widen x)) 4294901761 48 65537 = u (product x y % 65537) := by
  rw [product_eq]
  have hz := bound x y
  exact raw_eq (r := 4294901761) (s := 48) hz (by decide) (by decide) (by decide)
    (by decide) (by norm_num; omega)

theorem second (x y : UInt16) :
    raw (wide16 (widen y) (widen x)) 1431653945 50 786433 = u (product x y % 786433) := by
  rw [product_eq]
  have hz := bound x y
  exact raw_eq (r := 1431653945) (s := 50) hz (by decide) (by decide) (by decide)
    (by decide) (by norm_num; omega)

def plane (x y : Plane) (p i : ℕ) := u (product (x i) (y i) % p)

def inputs (x y : Plane) : Fin 2 → ByteArray := ![limbs x,limbs y]
def outputs (x y : Plane) : Fin 2 → ByteArray :=
  ![ofDwords 256 (plane x y 65537), ofDwords 256 (plane x y 786433)]

def sizes : Fin 2 → ℕ := fun _ => 1024
def config := launch 1 256 0
abbrev Layout := PtxHeapLayout 2 2

theorem read16 {e : Env Reg Loc} {M : Mem} {L : Layout} {x y : Plane}
    (v : View e M L [] (inputs x y) sizes) {i : ℕ} (hi : i < 256)
    (t : Fin 2) (z : Plane) (inp : inputs x y t = limbs z) :
    Load e (ro 2) M (.sp .global) 2 (addPtr (L.inAddrs t) (2*i)).toNat
      (widen (z i)).toNat := by
  apply v.readAligned t _ _ (.inr (.inl rfl)) (by omega)
  · rw [inp,limbs_size]; omega
  · rw [widen_nat]; exact (z i).toNat_lt
  · rw [inp]; exact limbs_byte z hi

end AdvancedCryptography.ExpLUT.GPU

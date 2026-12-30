import SigabaNeoStd.Lattices.GPU.Run.Concat.Device

namespace SigabaNeo.Lattices.GPU.Concat
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

open Raw

variable {p : Param} {P : Machine (Id p)} {t : Id p} {L : Layout}
  {f : Data} {s : Thread} {N : Mem} {j : ℕ}

/-! The two windows have different row strides but identical local
coordinates. Their pointers may be placed anywhere in the allowed heap. -/

def descPtr (t : Id p) := u 262144 + u (z t) * 48
def displacement (b : Bool) := if b then 768 else 0

def addressOf (t : Id p) (L : Layout) (b : Bool) :=
  u (p.width*p.colsFor b (z t)*p.degree) * u (cell t).row +
    u (p.base L b (z t)) + u (p.width*p.degree) * u (cell t).col +
    u p.width * u (k t)

theorem small (t : Id p) : z t < 16 ∧ y t < 2^32 ∧ (shape t).cols < 2^32 ∧ k t < 2^64 := by
  have hx := xlt t
  have hy := ylt t
  have hz := zlt t
  have := p.gzMax
  have := p.gy.toNat_lt
  have := p.gx.toNat_lt
  have lm : (shape t).polys ≤ 65535 := p.gyMax _
  have hc : (shape t).cols ≤ (shape t).polys := Nat.le_mul_of_pos_left _ (p.rows _)
  rw [p.zeq] at hz
  unfold k
  omega

theorem param_word (D : Device p P L f) (t : Id p) (dest : Bool) (a : ℕ) (ha : a < 4) :
    Load (P.env t) (Block.ro 1) P.init (.sp .param) 8
      (off (descPtr t) (displacement dest+8*a)).toNat (p.descriptor L dest (z t) a).toNat := by
  have hz := (small t).1
  have few : (if dest then 96 else 0)+6*z t+a < 224 := by split_ifs <;> omega
  have rd := (D.batch t).word few
  rw [p.desc L dest (zlt t) (by omega)] at rd
  rw [descPtr,at_desc,toNat_ofNat_lt (by unfold displacement;split_ifs <;> omega)]
  rw [show 262144+48*z t+displacement dest+8*a =
    262144+8*((if dest then 96 else 0)+6*z t+a) by cases dest <;> simp [displacement] <;> omega]
  exact rd

theorem param_width (D : Device p P L f) (t : Id p) (dest : Bool) :
    Load (P.env t) (Block.ro 1) P.init (.sp .param) 4
      (off (descPtr t) (displacement dest+8*4)).toNat (u p.width).toNat := by
  have hz := (small t).1
  have few : (if dest then 96 else 0)+6*z t+4 < 224 := by split_ifs <;> omega
  have rd := (D.batch t).dword few
  rw [p.desc L dest (zlt t) (by decide),Param.descriptor,field,
    width_field (by have := p.hw;omega)] at rd
  rw [descPtr,at_desc,toNat_ofNat_lt (by unfold displacement;split_ifs <;> omega)]
  rw [show 262144+48*z t+displacement dest+8*4 =
    262144+8*((if dest then 96 else 0)+6*z t+4) by cases dest <;> simp [displacement] <;> omega]
  exact rd

theorem fromAddress (L : Layout) (t : Id p) :
    addressOf t L false = addPtr (L.inAddrs (slot (side t))) (p.width*srcIndex t) := by
  rw [addressOf,Param.base,linear]
  simp only [Param.offset,Param.colsFor,srcIndex,shape,side,Dim.encode,Dim.polys,cell,Bool.false_eq_true,↓reduceIte]
  congr 2
  ring

theorem toAddress (L : Layout) (t : Id p) :
    addressOf t L true = addPtr (L.outAddrs 0) (p.width*dstIndex t) := by
  rw [addressOf,Param.base,linear]
  simp only [Param.offset,Param.colsFor,dstIndex,shape,side,Dim.encode,Dim.polys,
    Param.translate,cell,↓reduceIte]
  congr 2
  ring

def value (t : Id p) (f : Data) := truncate p.width (f (side t) (srcIndex t))
def chunk (t : Id p) := bytes 6 (p.width*dstIndex t) p.width

theorem input (D : Device p P L f) (h : Active t) :
    Load (P.env t) (Block.ro 1) P.init .generic p.width
      (addressOf t L false).toNat (value t f).toNat := by
  rw [fromAddress]
  refine Raw.load (D.heap t) p.hw _ ?_ (Dim.encode_lt (active_cell h))
  unfold shape
  cases side t <;> rfl

theorem output (D : Device p P L f) (h : Active t) :
    Store (P.env t) (results P.init 0 (fun _ : Fin 1 => p.output f)) .generic p.width
      (addressOf t L true).toNat (value t f).toNat (chunk t) := by
  have hit := Param.get_hit 0 f (active_cell h)
  have wr := Raw.store (f := p.get 0 f) (D.heap t) p.hw rfl
    (Dim.encode_lt (Param.translate_valid (active_cell h)))
  rw [hit] at wr
  rw [toAddress]
  exact wr

end SigabaNeo.Lattices.GPU.Concat

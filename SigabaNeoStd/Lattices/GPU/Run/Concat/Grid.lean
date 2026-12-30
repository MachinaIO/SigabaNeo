import SigabaNeoStd.Lattices.GPU.Run.Concat.Param
import SigabaNeoStd.GPU.PTX.Grid.Launch
import SigabaNeoStd.GPU.PTX.Block.Warps
import SigabaNeoStd.GPU.PTX.Native.Launch

namespace SigabaNeo.Lattices.GPU.Concat
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

open Raw

namespace Param
variable (p : Param)

def gx := Grid.blocksFor p.degree
def gy := UInt32.ofNat (max (p.a false).polys (p.a true).polys)
def gz := UInt32.ofNat (2*p.limbs)

theorem xeq : p.gx.toNat = (p.degree+255)/256 := Grid.blocks_exact p.gxMax
theorem yeq : p.gy.toNat = max (p.a false).polys (p.a true).polys := by
  rw [gy,UInt32.toNat_ofNat',Nat.mod_eq_of_lt]
  have h := p.gyMax true
  have := p.gyMax false
  omega
theorem zeq : p.gz.toNat = 2*p.limbs := by
  rw [gz,UInt32.toNat_ofNat',Nat.mod_eq_of_lt]
  have := p.gzMax
  omega

theorem dim : Native.Shape p.gx p.gy p.gz 256 := by
  have d := p.hd
  have l := p.hl
  have dx := p.gxMax
  have dy := p.gyMax false
  have dy' := p.gyMax true
  have dz := p.gzMax
  have xpos : 0 < (p.a false).polys := Nat.mul_pos (p.rows false) (p.cols false)
  constructor <;> first | decide | (simp only [xeq,yeq,zeq];omega)

def side (z : ℕ) : Bool := decide (p.limbs ≤ z)
def limb (z : ℕ) := z % p.limbs
def entry (b : Bool) (i : ℕ) := (if b then p.limbs else 0) + i

theorem side_entry (b : Bool) {i : ℕ} (hi : i < p.limbs) :
    p.side (p.entry b i) = b := by cases b <;> simp [side,entry];omega

theorem limb_entry (b : Bool) {i : ℕ} (hi : i < p.limbs) :
    p.limb (p.entry b i) = i := by
  cases b <;> simp [limb, entry,Nat.add_mod_left,Nat.mod_eq_of_lt hi]

theorem entry_side {j : ℕ} (hj : j < p.gz.toNat) :
    p.entry (p.side j) (p.limb j) = j := by
  rw [zeq] at hj
  by_cases h : j < p.limbs
  · simp [entry,side,limb,Nat.mod_eq_of_lt h,Nat.not_le.mpr h]
  · obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_lt h)
    simp [entry,side,limb,Nat.add_mod_left,Nat.mod_eq_of_lt (show i < p.limbs by omega)]

end Param

abbrev Id (p : Param) := Threads (p.gx.toNat*p.gy.toNat*p.gz.toNat)

variable {p : Param} {b : Bool} {v : Cell}
def x (t : Id p) := t.1.val % p.gx.toNat
def y (t : Id p) := t.1.val / p.gx.toNat % p.gy.toNat
def z (t : Id p) := t.1.val / (p.gx.toNat*p.gy.toNat)
def k (t : Id p) := x t * 256 + t.2.val
def side (t : Id p) := p.side (z t)
def shape (t : Id p) := p.a (side t)
def cell (t : Id p) : Cell :=
  ⟨p.limb (z t),y t / (shape t).cols,y t % (shape t).cols,k t⟩

def Active (t : Id p) := k t < p.degree ∧ y t < (shape t).polys

theorem xlt (t : Id p) : x t < p.gx.toNat := Nat.mod_lt _ p.dim.gx
theorem ylt (t : Id p) : y t < p.gy.toNat := Nat.mod_lt _ p.dim.gy
theorem zlt (t : Id p) : z t < p.gz.toNat := Nat.div_lt_of_lt_mul t.1.isLt

theorem active_cell {t : Id p} (h : Active t) : p.inside (side t) (cell t) :=
  ⟨Nat.mod_lt _ p.hl,split_lt h.2,Nat.mod_lt _ (p.cols _),h.1⟩

theorem position (t : Id p) :
    (z t * p.gy.toNat + y t)*p.gx.toNat + x t = t.1.val := by
  unfold z y x
  rw [← Nat.div_div_eq_div_mul,pair_eq,pair_eq]

theorem index_eq {t u : Id p} (hs : side t = side u) (hv : cell t = cell u) : t = u := by
  have hz : z t = z u := by
    have e := congrArg₂ p.entry hs (congrArg Cell.limb hv)
    change p.entry (p.side (z t)) (p.limb (z t)) = p.entry (p.side (z u)) (p.limb (z u)) at e
    rwa [p.entry_side (zlt t),p.entry_side (zlt u)] at e
  have hy : y t = y u := by
    have e := congrArg (fun q => q.row*(shape t).cols+q.col) hv
    change y t/(shape t).cols*(shape t).cols+y t%(shape t).cols =
      y u/(shape u).cols*(shape t).cols+y u%(shape u).cols at e
    rwa [show shape t = shape u by rw [shape,shape,hs],pair_eq,pair_eq] at e
  have hk : x t*256+t.2.val = x u*256+u.2.val := congrArg Cell.coeff hv
  have hx : x t = x u := by omega
  refine Prod.ext (Fin.ext ?_) (Fin.ext (by omega))
  rw [← position t,← position u,hz,hy,hx]

theorem assigned (h : p.inside b v) :
    ∃ t : Id p, Active t ∧ side t = b ∧ cell t = v := by
  let i := p.entry b v.limb
  let j := v.row*(p.a b).cols + v.col
  have hi : i < p.gz.toNat := by
    rw [p.zeq];have := h.1
    unfold i Param.entry;split_ifs <;> omega
  have hj : j < (p.a b).polys := pair_lt h.2.1 h.2.2.1
  have hy : j < p.gy.toNat := by rw [p.yeq];cases b <;> omega
  have hx : v.coeff/256 < p.gx.toNat := by rw [p.xeq];have := h.2.2.2;omega
  have bound := pair_lt (pair_lt hi hy) hx
  rw [show p.gz.toNat*p.gy.toNat*p.gx.toNat = p.gx.toNat*p.gy.toNat*p.gz.toNat by ring] at bound
  let t : Id p := (⟨_,bound⟩,⟨v.coeff%256,by omega⟩)
  have ex : x t = v.coeff/256 := mod_pair _ hx
  have ey : y t = j := by dsimp only [y,t];rw [div_pair _ hx,mod_pair _ hy]
  have ez : z t = i := by
    dsimp only [z,t]
    rw [← Nat.div_div_eq_div_mul,div_pair _ hx,div_pair _ hy]
  have ek : k t = v.coeff := by rw [k,ex];exact pair_eq _ _
  have es : side t = b := by rw [side,ez,p.side_entry b h.1]
  refine ⟨t,⟨by rw [ek];exact h.2.2.2,by rw [shape,es,ey];exact hj⟩,es,?_⟩
  rw [cell,ez,ey,ek,shape,es,p.limb_entry b h.1,div_pair _ h.2.2.1,mod_pair _ h.2.2.1]

end SigabaNeo.Lattices.GPU.Concat

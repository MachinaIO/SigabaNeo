import SigabaNeoStd.Lattices.GPU.Run.Concat.Address

namespace SigabaNeo.Lattices.GPU.Concat
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxHeartbeats 1700000
set_option maxRecDepth 8192

open Raw

variable {p : Param} {P : Machine (Id p)} {t : Id p} {L : Layout}
  {f : Data} {s : Thread} {N : Mem} {j : ℕ}

/-! Both CUDA launch guards are required. The second one is taken by
surplus y-blocks of the smaller input, independently of tail lanes in x. -/

def bounds (t : Id p) : SymRegs :=
  [(17,if p.degree ≤ k t then 1 else 0),(13,u (k t)),(16,u (y t)),(4,u (z t)),(5,262144)]

def endPtr (t : Id p) := u 262144 + wide (u (z t)) 8 + u 1664

def windowRegs (t : Id p) : SymRegs :=
  [(24,if (shape t).polys ≤ y t then 1 else 0),(22,endPtr t),
   (19,u (z t)),(13,u (k t)),(16,u (y t)),(5,262144)]

def divideRegs (t : Id p) : SymRegs :=
  [(28,1),(25,u (shape t).cols),(16,u (y t)),(19,u (z t)),(13,u (k t)),(5,262144)]

theorem boot (D : Device p P L f) (t : Id p) :
    ∃ a, LaneOf P t f (P.env t).start a blank ∧ Abs a 13 (bounds t) := by
  have hx : x t < 2^32 := (xlt t).trans p.gx.toNat_lt
  have hy := (small t).2.1
  have hd : p.degree < 2^64 := by have := p.gxMax;omega
  have ek : wide (u (x t)) 256 + low32 (u t.2.val) = u (k t) := by
    rw [low32_ofNat (by omega),wide,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt hx,
      ← UInt64.ofNat_add]
    rfl
  have ey : low32 (u (y t)) + u 0 = u (y t) := by
    rw [low32_ofNat hy,show u 0 = 0 by rfl,UInt64.add_zero]
  have flag : (if (u p.degree).toNat ≤ (wide (u (x t)) 256 + low32 (u t.2.val)).toNat
      then (1 : UInt64) else 0) = (if p.degree ≤ k t then 1 else 0) := by
    rw [ek,toNat_ofNat_lt hd,toNat_ofNat_lt (small t).2.2.2]
  exact straight (D.start t) (D.codeEq t) (D.window t) 13 [u p.degree,u 0] (bounds t) rfl
    ⟨(D.degree t).scalar hd,(D.offset t).scalar (by decide),congrArg some flag,
     congrArg some ek,congrArg some ey,by live⟩

theorem end_val (t : Id p) : endPtr t = u (262144+8*(208+z t)) := by
  have hz := (small t).1
  rw [endPtr,wide,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega),
    ← UInt64.ofNat_add,← UInt64.ofNat_add]
  change u (262144+z t*8+1664) = _
  congr 1
  omega

theorem window (D : Device p P L f) (h : Abs s 13 (bounds t)) (hk : k t < p.degree) :
    ∃ a, LaneOf P t f s a blank ∧ Abs a 21 (windowRegs t) := by
  obtain ⟨hz,hy,_⟩ := small t
  have ok : (if p.degree ≤ k t then (1:UInt64) else 0) = 0 := ite_eq_right (by omega)
  have rd := (D.batch t).word (show 208+z t < 224 by omega)
  have addr : (endPtr t).toNat = 262144+8*(208+z t) := by
    rw [end_val,toNat_ofNat_lt (by omega)]
  rw [p.polys L (zlt t),← addr] at rd
  have test : (if (u (shape t).polys).toNat ≤ (u (y t)).toNat then (1:UInt64) else 0) =
      (if (shape t).polys ≤ y t then 1 else 0) := by
    have : (shape t).polys ≤ 65535 := p.gyMax _
    rw [toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega)]
  exact straight h (D.codeEq t) (D.window t) 8 [u (shape t).polys] (windowRegs t) rfl
    ⟨congrArg some ok,rd,congrArg some test,rfl,congrArg some (low32_ofNat (by omega)),by live⟩

theorem columns (D : Device p P L f) (h : Abs s 21 (windowRegs t))
    (hy : y t < (shape t).polys) :
    ∃ a, LaneOf P t f s a blank ∧ Abs a 26 (divideRegs t) := by
  obtain ⟨hz,iy,hc,_⟩ := small t
  have ok : (if (shape t).polys ≤ y t then (1:UInt64) else 0) = 0 := ite_eq_right (by omega)
  have rd := (D.batch t).word (show 192+z t < 224 by omega)
  have addr : (endPtr t - u 128).toNat = 262144+8*(192+z t) := by
    rw [end_val,← UInt64.ofNat_sub (by omega),toNat_ofNat_lt (by omega)]
    omega
  rw [p.columns L (zlt t),← addr] at rd
  have test : (if (u (y t) ||| u (shape t).cols) &&& 18446744069414584320 = 0
      then (1:UInt64) else 0) = 1 := ite_eq_left (Raw.high iy hc)
  exact straight h (D.codeEq t) (D.window t) 5 [u (shape t).cols] (divideRegs t) rfl
    ⟨congrArg some ok,rd,congrArg some test,by live⟩

end SigabaNeo.Lattices.GPU.Concat

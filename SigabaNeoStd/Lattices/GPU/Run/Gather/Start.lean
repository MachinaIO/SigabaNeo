import SigabaNeoStd.GPU.PTX.Block.Compare
import SigabaNeoStd.Lattices.GPU.Run.Gather.Device

namespace SigabaNeo.Lattices.GPU.Gather
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open Raw

variable {p : Param} {P : Machine (Id p)} {t : Id p} {L : Layout}
  {f : Data} {s : Thread} {N : Mem} {j : ℕ}

/-! These guards run before any coefficient address is formed. -/

def initialRegs (t : Id p) (f : Data) : SymRegs :=
  [(18,if p.count ≤ f.index.toNat then 1 else 0),(17,f.index),(15,u p.degree),
   (14,1),(13,1),(12,u p.count),(10,1),(9,0),(7,524288),(6,262144)] ++ entryRegs t

def bounds (t : Id p) (f : Data) : SymRegs :=
  (25,if p.degree ≤ k t then 1 else 0)::(24,u (k t))::initialRegs t f

def guards (t : Id p) (f : Data) : SymRegs :=
  (28,1)::(27,0)::bounds t f

theorem position (D : Device p P L f) (t : Id p) :
    Load (P.env t) (Block.ro 1) P.init (.sp .global) 8 (u (L.inAddrs 0)).toNat f.index.toNat := by
  have rd := (D.heap t).read 0 8 0 (.inr rfl) (by decide)
    (by change 8 ≤ (ofWords 1 (fun _ => f.index)).size;rw [ofWords_size])
    f.index.toNat f.index.toNat_lt
    (fun _ hj => ofWords_byte (fun _ => f.index) (i := 0) (by decide : 0 < 1) hj)
  rwa [addPtr,show u 0 = 0 by rfl,UInt64.add_zero] at rd

theorem boot (D : Device p P L f) (t : Id p) :
    ∃ a, LaneOf P t f (P.env t).start a blank ∧ Abs a 13 (initialRegs t f) := by
  obtain ⟨_,hi,_⟩ := (D.heap t).ok.in_bounds 0
  have hd : p.degree < 2^64 := by have := p.gxMax;omega
  have hn : p.count < 2^64 := by have := p.limit;omega
  have flag : (if (u p.count).toNat ≤ f.index.toNat then (1:UInt64) else 0) =
      (if p.count ≤ f.index.toNat then 1 else 0) := by rw [toNat_ofNat_lt hn]
  refine straight (D.start t) (D.codeEq t) (D.window t) 13
    [u (L.inAddrs 0),0,1,u p.count,u p.count,1,1,u p.degree,f.index] (initialRegs t f) rfl ?_
  exact ⟨(D.position t).scalar (by omega),(D.first t).scalar (by decide),
    (D.stride t).scalar (by decide),(D.count t).scalar hn,(D.cols t).scalar hn,
    (D.one t).scalar (by decide),(D.rows t).scalar (by decide),(D.degree t).scalar hd,
    position D t,congrArg some flag,by live⟩

theorem checkLane (D : Device p P L f) (h : Abs s 13 (initialRegs t f))
    (hi : f.index.toNat < p.count) :
    ∃ a, LaneOf P t f s a blank ∧ Abs a 21 (bounds t f) := by
  have hx : t.1.val < 2^32 := by
    have ht : t.1.val < p.gx.toNat := by simpa [Param.gx] using t.1.isLt
    exact ht.trans p.gx.toNat_lt
  have hd : p.degree < 2^64 := by have := p.gxMax;omega
  have hk : k t < 2^64 := (Pointwise.index_lt p.gxMax t).trans (by decide)
  have ek : wide (u t.1.val) 256 + low32 (u t.2.val) = u (k t) := by
    rw [low32_ofNat (by omega),wide,toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt hx,
      ← UInt64.ofNat_add]
    rfl
  have flag : (if (u p.degree).toNat ≤ (wide (u t.1.val) 256 + low32 (u t.2.val)).toNat
      then (1:UInt64) else 0) = (if p.degree ≤ k t then 1 else 0) := by
    rw [ek,toNat_ofNat_lt hd,toNat_ofNat_lt hk]
  have miss : look (initialRegs t f) 18 = some 0 := by
    change some (if p.count ≤ f.index.toNat then (1:UInt64) else 0) = some 0
    rw [ite_eq_right (Nat.not_le.mpr hi)]
  exact straight h (D.codeEq t) (D.window t) 8 [] (bounds t f) rfl
    ⟨miss,congrArg some flag,congrArg some ek,by live⟩

theorem active (D : Device p P L f) (h : Abs s 21 (bounds t f)) (hk : k t < p.degree) :
    ∃ a, LaneOf P t f s a blank ∧ Abs a 26 ((29,0)::guards t f) := by
  have skip : look (bounds t f) 25 = some 0 := by
    change some (if p.degree ≤ k t then (1:UInt64) else 0) = some 0
    rw [ite_eq_right (Nat.not_le.mpr hk)]
  obtain ⟨a,r,ha⟩ := straight (R := Block.ro 1) (M := P.init)
    (N := results P.init 0 (fun _ : Fin 1 => p.output f))
    h (D.codeEq t) (D.window t) 4 [] (guards t f) rfl ⟨skip,by live⟩
  obtain ⟨b,r',hb⟩ := unsignedLE (R := Block.ro 1) (M := P.init)
    (N := results P.init 0 (fun _ : Fin 1 => p.output f))
    ha (D.codeEq t) 64 29 28 27 1 0 rfl rfl rfl (by decide) (by decide)
  exact ⟨_,r.before r',hb⟩

end SigabaNeo.Lattices.GPU.Gather

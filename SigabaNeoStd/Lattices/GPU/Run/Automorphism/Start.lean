import SigabaNeoStd.Lattices.GPU.Run.Automorphism.Remainder

namespace SigabaNeo.Lattices.GPU.Automorphism
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

/-! Launch guard, scalar descriptor and first reduction. -/

open SigabaNeo.Lattices.GPU.Pointwise (index)
variable {p : Param} {P : Machine (GridId p)} {t : GridId p} {L : Layout}
    {k x : ByteArray} {s : Thread} {i j : ℕ} {M N : Mem}

def guardRegs (p : Param) (L : Layout) (i : ℕ) : SymRegs :=
  [(15,if p.count ≤ i then 1 else 0),(13,u i),(7,u p.degree),
   (4,u L.inViewsDescAddr),(5,u L.outViewsDescAddr)]

theorem laneIndex (t : GridId p) :
    wide (u t.1) 256 + low32 (u t.2) = u (index t) := by
  have hc : t.1.val < 2^32 := by
    have h := (Grid.blocksFor p.count).toNat_lt
    have h' := t.1.isLt
    omega
  rw [low32_ofNat (by omega),wide,toNat_ofNat_lt (by omega), Nat.mod_eq_of_lt hc,
    ← UInt64.ofNat_add]
  rfl

theorem boot (D : Device p P L k x) (t : GridId p) :
    ∃ z, Lane P t (ro 1) P.init N (P.env t).start z blank ∧ Abs z 13 (guardRegs p L (index t)) := by
  have eq := laneIndex t
  have testEq : (if (u p.count).toNat ≤ (wide (u t.1) 256 + low32 (u t.2)).toNat
      then (1 : UInt64) else 0) = (if p.count ≤ index t then 1 else 0) := by
    have h1 := p.small
    have h2 : index t < 2^60 := Pointwise.index_lt (n := p.count) p.limit t
    rw [eq,toNat_ofNat_lt (h1.trans (by decide : 2^60 < 2^64)),
      toNat_ofNat_lt (h2.trans (by decide : 2^60 < 2^64))]
  have v := D.view t
  exact straight (D.start t) (D.codeEq t) (D.window t) 13
    [u L.paramsAddr,u L.inViewsDescAddr,u L.outViewsDescAddr,u p.degree,u p.count]
    (guardRegs p L (index t)) rfl
    ⟨v.p0,v.p1,v.p2,v.scalar 1 (by simp [Param.params]),v.scalar 0 (by simp [Param.params]),
      congrArg some testEq,congrArg some eq,by live⟩

theorem load (D : Device p P L k x) (hk : k.size = 8) (hi : i < p.count)
    (h : Abs s 13 (guardRegs p L i)) :
    ∃ z, Lane P t (ro 1) P.init N s z blank ∧ Abs z 31 (first p L (wordAt k 0) i) := by
  have v := D.view t
  have scalar := read64 v (i := 0) 0 (by change 8*0+8 ≤ k.size;omega)
  rw [addPtr,Nat.mul_zero,show u 0 = 0 by rfl,UInt64.add_zero] at scalar
  have flag : (if p.count ≤ i then (1:UInt64) else 0) = 0 := ite_eq_right (by omega)
  obtain ⟨w,g,hw⟩ := straight (R := ro 1) (M := P.init) (N := N) h (D.codeEq t)
    (D.window t) 11 [u (L.inAddrs 0), wordAt k 0, u (L.outAddrs 0), u (L.inAddrs 1)]
    (beginRem false p L (wordAt k 0) i (u i) (u p.degree))
    rfl ⟨congrArg some flag,v.input 0,scalar,v.output 0,v.input 1,by live⟩
  have hdeg : p.degree < 2^64 := by have := p.degree_lt;omega
  obtain ⟨z,r,hz⟩ := remainder (t := t) (M := P.init) (N := N) D (b := false)
    (scalar := wordAt k 0) (i := i) (a := u i) (v := u p.degree) hw (fun _ => rfl)
    (fun _ => rfl) (by rw [toNat_ofNat_lt hdeg];exact p.degree_pos)
  rw [← UInt64.ofNat_mod (by have := p.small;omega) hdeg] at hz
  exact ⟨z,g.before r,hz⟩

end SigabaNeo.Lattices.GPU.Automorphism

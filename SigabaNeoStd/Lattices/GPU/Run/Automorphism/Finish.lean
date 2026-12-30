import SigabaNeoStd.Lattices.GPU.Run.Automorphism.Reverse
import SigabaNeoStd.Lattices.GPU.Run.Automorphism.Remainder

namespace SigabaNeo.Lattices.GPU.Automorphism
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 2200000

/-! Exponent multiplication, lookup and final store. -/

variable {p : Param} {P : Machine (GridId p)} {t : GridId p} {L : Layout}
    {k x : ByteArray} {s : Thread} {i j : ℕ} {M N : Mem}

theorem exponent (D : Device p P L k x) {scalar : UInt64}
    (h : Abs s 46 (mid p L scalar i)) :
    ∃ z, Lane P t (ro 1) M N s z blank ∧ Abs z 58 (second p L scalar i) := by
  have shift : shl64 (u p.degree) 1 = p.modulus := twice p.degree_lt
  have eq : test (p.odd i * scalar) (shl64 (u p.degree) 1) =
      test (p.odd i * scalar) p.modulus := by rw [shift]
  obtain ⟨w,f,hw⟩ := straight (R := ro 1) (M := M) (N := N) h (D.codeEq t)
    (D.window t) 5 [] (beginRem true p L scalar i (p.odd i*scalar) p.modulus)
    rfl ⟨congrArg some eq,rfl,congrArg some shift,by live⟩
  obtain ⟨z,g,hz⟩ := remainder (M := M) (N := N) (t := t) (b := true)
    (scalar := scalar) (i := i) (a := p.odd i*scalar) (v := p.modulus)
    D hw (by simp) (by simp) p.modulus_pos
  exact ⟨z,f.before g,hz⟩

abbrev compute (p : Param) (k x : ByteArray) := p.output (wordAt k) (wordAt x)

theorem store (D : Device p P L k x) (hx : x.size = 8*p.count) (hi : i < p.count)
    (h : Abs s 68 (outputRegs p L (wordAt k 0) i)) :
    ∃ z, Pointwise.Run P t (compute p k x) s z (Pointwise.write p.count i) ∧ Abs z 78 [] := by
  let scalar := wordAt k 0
  have hj := p.source_lt scalar hi
  have small := p.small
  have rd := read64 (D.view t) (i := p.source scalar i) 1
    (by change 8*p.source scalar i+8 ≤ x.size;omega)
  have ptr : shl64 (u i - u (p.slot i) + u (p.sourceSlot scalar i)) 3 =
      u (8*p.source scalar i) := by
    rw [← UInt64.ofNat_sub (p.slot_le i),← UInt64.ofNat_add]
    exact shl64_ofNat (show p.source scalar i < 2^60 by omega)
  unfold addPtr at rd
  rw [← ptr] at rd
  have wr := write64 (D.view t) (outs := Pointwise.result p.count (compute p k x))
    (status := 0) (base := P.init) (f := compute p k x) 0 rfl rfl hi
  unfold addPtr at wr
  have ptrOut : shl64 (u i) 3 = u (8*i) := shl64_ofNat (by omega : i < 2^60)
  rw [← ptrOut] at wr
  rw [← Pointwise.active hi]
  exact block h (D.codeEq t) (D.window t) 10 [compute p k x i] [bytes 6 (8*i) 8] []
    rfl (by rw [Pointwise.active hi];exact Pointwise.free p.count i) ⟨rd,wr,trivial⟩

end SigabaNeo.Lattices.GPU.Automorphism

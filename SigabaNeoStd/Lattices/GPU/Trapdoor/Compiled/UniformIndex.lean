import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformStart

/-!
# Index arithmetic and branch conditions of uniform_kernel
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

open KeyLayout
open Maximum SigabaNeo.Lattices.Trapdoor.MP12.Stream

variable {w : ℕ} {key coins : Buffer} {f : Tape} {heap : List Alloc} {i : ℕ} {T : Type}
  {P : Machine T} {t : T}

theorem mainAddr (hi : i < 139264) (k : ℕ) :
    (u k + wide (u i) (u 4)) + 65600 = addPtr k (4*(16400+i)) := by
  rw [stride (w := 4) (by omega) (by decide),UInt64.add_assoc]
  change u k + (u (4*i) + u 65600) = _
  rw [← UInt64.ofNat_add,show 4*i+65600 = 4*(16400+i) by omega]
  rfl

theorem mainTest (hi : i < 139264) :
    (if (u i).toNat % 2^32 < (139264 : UInt64).toNat % 2^32 then (1 : UInt64) else 0) = 1 := by
  rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  exact ite_eq_left hi

theorem nextIdx {m : ℕ} (hi : i < 8495104) (hm : m ≤ 4) :
    low32 (u i + u m) = u (i+m) := by
  rw [← UInt64.ofNat_add,low32_ofNat (by omega)]

theorem firstWindow (hi : i < 139264) (aligned : i%4 = 0) (a : ℕ) :
    u a + wide (low32 (u (i/4)*20)) 8 = addPtr a (8*(5*i)) := by
  change u a + wide (low32 (u (i/4)*u 20)) (u 8) = _
  rw [← UInt64.ofNat_mul,low32_ofNat (by omega),stride (by omega) (by decide),
    show i/4*20 = 5*i by omega]
  rfl

theorem nextWindow (hi : i < 139264) (a : ℕ) :
    u a + wide (low32 (u i*5)) 8 = addPtr a (8*(5*i)) := by
  change u a + wide (low32 (u i*u 5)) (u 8) = _
  rw [← UInt64.ofNat_mul,low32_ofNat (by omega),stride (by omega) (by decide),Nat.mul_comm i 5]
  rfl

theorem secretTestIdx (hi : i < 8355840) :
    (if (u (139264+i)).toNat % 2^32 < (139264 : UInt64).toNat % 2^32 then (1 : UInt64) else 0) = 0 := by
  rw [toNat_ofNat_lt (by omega),Nat.mod_eq_of_lt (by omega)]
  exact ite_eq_right (by change ¬139264+i < 139264; omega)

theorem more (hi : i < 8495104) :
    (if (low32 (u i + u 4)).toNat % 2^32 ≤ (low32 (u i + u 1)).toNat % 2^32
     then (1 : UInt64) else 0) = 0 := by
  rw [nextIdx (m := 4) hi (by decide),nextIdx (m := 1) hi (by decide),
    toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega)]
  exact ite_eq_right (by omega)

theorem shortIndex (hi : i < 8355840) :
    low32 (u (139264+i) + 4294828032) = u i := by
  apply UInt64.toNat_inj.mp
  rw [low32_toNat,UInt64.toNat_add,toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega)]
  change ((139264+i+4294828032)%2^64)%2^32 = i
  omega

theorem secretAddr (hi : i < 8355840) (a : ℕ) :
    u a + wide (low32 (u (139264+i) + 4294828032)) (u 4) + u (4*secretLo w) =
      addPtr a (4*(secretLo w+i)) := by
  rw [shortIndex hi,stride (w := 4) (by omega) (by decide),UInt64.add_assoc]
  rw [← UInt64.ofNat_add,show 4*i+4*secretLo w = 4*(secretLo w+i) by omega]
  rfl

theorem plusBlock (a i : ℕ) :
    addPtr a (8*(3*i)) + 5570560 = addPtr a (8*(696320+3*i)) := by
  change addPtr a (8*(3*i)) + u 5570560 = _
  rw [addPtr,UInt64.add_assoc,← UInt64.ofNat_add,
    show 8*(3*i)+5570560 = 8*(696320+3*i) by omega]
  rfl

theorem shortWindow (hi : i < 8355840) (a : ℕ) :
    u a + wide (low32 (low32 (u (139264+i)+4294828032)*3)) 8 + 5570560 =
      addPtr a (8*(696320+3*i)) := by
  rw [shortIndex hi]
  change u a + wide (low32 (u i*u 3)) (u 8) + 5570560 = _
  rw [← UInt64.ofNat_mul,low32_ofNat (by omega),stride (by omega) (by decide),Nat.mul_comm i 3]
  exact plusBlock a i

theorem shortOffset (hi : i < 8355840) (a m k : ℕ) (hm : m ≤ 3)
    (he : k = 4294549504 + 3*m) :
    u a + wide (low32 (u (139264+i)*u 3+u k)) (u 8) = addPtr a (8*(3*(i+m))) := by
  have hlow : low32 (u (139264+i)*u 3+u k) = u (3*(i+m)) := by
    rw [← UInt64.ofNat_mul,← UInt64.ofNat_add]
    apply UInt64.toNat_inj.mp
    rw [low32_toNat,toNat_ofNat_lt (by omega),toNat_ofNat_lt (by omega)]
    omega
  rw [hlow,stride (w := 8) (by omega) (by decide)]
  rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform

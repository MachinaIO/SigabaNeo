import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.UniformRegisters

/-!
# The first coefficient of a 64-thread block

The grid contains exactly 4,456,448 coefficients. The preamble's
wraparound exit cannot fire and all four coefficients have the same type.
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

def initialRegs (t : Id w) : SymRegs := [(0,64),(1,u t.1.val),(2,u t.2.val)]

def base (key coins : Buffer) (i : ℕ) : SymRegs :=
  [(10,u (i/4)),(11,u i),(5,u coins.addr),(6,u key.addr)]

theorem first_lt (t : Id w) : first t + 3 < (139264+shortCount w) := by
  have hb : t.1.val < uniformBlocks w := by simpa using t.1.isLt
  have := offsets w
  have hl : t.2.val < 64 := t.2.isLt
  unfold first
  omega

theorem uniformStart (hw : w ≤ 60) (key coins : Buffer) (heap : List Alloc) (t : Id w) :
    Abs (((machine w key coins heap).env t).start) 0 (initialRegs t) := by
  have hb : t.1.val < uniformBlocks w := by simpa using t.1.isLt
  have := offsets w
  have hl : t.2.val < 64 := t.2.isLt
  refine ⟨rfl,rfl,?_⟩
  intro r v h
  match r with
  | 0 =>
    have he : (64 : UInt64) = v := Option.some.inj h
    rw [← he]
    rfl
  | 1 =>
    have he : u t.1.val = v := Option.some.inj h
    rw [← he,toNat_ofNat_lt (by omega)]
    conv_rhs => rw [← Nat.mod_eq_of_lt hb]
    rfl
  | 2 =>
    have he : u t.2.val = v := Option.some.inj h
    rw [← he,toNat_ofNat_lt (by omega)]
    conv_rhs => rw [← Nat.mod_eq_of_lt hl]
    rfl
  | _+3 => cases h

theorem boot (h : Input w key coins heap f) (t : Id w) :
    Steps w (machine w key coins heap) t key f 0 (initialRegs t) 11 (base key coins (first t)) := by
  have hw := h.width
  let args := [key.addr,coins.addr]
  let P := machine w key coins heap
  have ro : ∀ n i, key.outside (.byte n none i) := fun _ _ _ e => by cases e
  have h₀ : NativeParam 64 (uniformBlocks w) 1 1 (kernel w) args heap t key.outside 262144 key.addr :=
    arg0 (a := key) (n₁ := "_ZN6sigaba4mp1214uniform_kernelEPNS0_3KeyEPKm_param_0")
      (rest := [param "_ZN6sigaba4mp1214uniform_kernelEPNS0_3KeyEPKm_param_1" 1]) t
      (h.target.ptr h.admit (by have := offsets w; omega)) ro rfl rfl
  have h₁ : NativeParam 64 (uniformBlocks w) 1 1 (kernel w) args heap t key.outside 524288 coins.addr :=
    arg1 (a := coins) (n₁ := "_ZN6sigaba4mp1214uniform_kernelEPNS0_3KeyEPKm_param_0")
      (n₂ := "_ZN6sigaba4mp1214uniform_kernelEPNS0_3KeyEPKm_param_1") (rest := []) t
      (h.source.ptr h.admit (by have := offsets w; omega)) ro rfl rfl
  have hlt := first_lt t
  have := offsets w
  have mad' : low32 (u t.1.val * 64 + u t.2.val) = u (first t/4) := by
    change low32 (u t.1.val * u 64 + u t.2.val) = _
    unfold first at *
    rw [← UInt64.ofNat_mul, ← UInt64.ofNat_add, low32_ofNat (by omega),Nat.mul_div_cancel _ (by decide)]
  have hsh : shl32 (low32 (u t.1.val * 64 + u t.2.val)) 2 = u (first t) := by
    rw [mad',shl32,toNat_ofNat_lt (by omega),Nat.shiftLeft_eq]
    change u (first t/4*4%2^32) = _
    unfold first at *
    congr 1
    omega
  have test :
      (if (shl32 (low32 (u t.1.val * 64 + u t.2.val)) 2).toNat % 2^32 =
        (4294967292 : UInt64).toNat % 2^32 then (1 : UInt64) else 0) = 0 := by
    rw [hsh,toNat_ofNat_lt (by omega)]
    change (if first t % 2^32 = 4294967292 then (1 : UInt64) else 0) = 0
    rw [ite_eq_right (by omega : ¬first t % 2^32 = 4294967292)]
  have ready := prepare h t
  intro s hs
  exact straight hs ready.code ready.win 11 [u key.addr,u coins.addr]
    (base key coins (first t)) rfl
    ⟨h₀,h₁,congrArg some test,congrArg some mad',congrArg some hsh,rfl,rfl,trivial⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Uniform

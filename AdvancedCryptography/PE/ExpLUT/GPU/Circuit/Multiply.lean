import PE.ExpLUT.GPU.Circuit.Digit
import SigabaNeoStd.GPU.Controller
import Mathlib.Data.Nat.ChineseRemainder

namespace AdvancedCryptography.ExpLUT.GPU
open SigabaNeo SigabaNeo.Lattices SigabaNeo.Lattices.GPU
open Fixed Hardware Cslib
open Fixed.Unsigned (Word Context Flag)

set_option maxHeartbeats 1400000
set_option maxRecDepth 16384

/-! Passing actual packed operands to a digit tile and reconstructing
the integer from both of its uint32_t output planes. -/

def arguments (x y : Plane) : Env ports :=
  .cons ⟨Unsigned.pack 256 (fun i => (x i).toBitVec)⟩
    (.cons ⟨Unsigned.pack 256 (fun i => (y i).toBitVec)⟩ .nil)

theorem first_arg (x y : Plane) (i : Fin 256) : a (arguments x y) i = x i := by
  apply UInt16.toNat_inj.mp
  change (Unsigned.blockAt 16 (Unsigned.pack 256 (fun j => (x j).toBitVec)) i).toNat = _
  rw [Unsigned.blockAt_pack _ _ i.isLt,UInt16.toNat_toBitVec]

theorem second_arg (x y : Plane) (i : Fin 256) : b (arguments x y) i = y i := by
  apply UInt16.toNat_inj.mp
  change (Unsigned.blockAt 16 (Unsigned.pack 256 (fun j => (y j).toBitVec)) i).toNat = _
  rw [Unsigned.blockAt_pack _ _ i.isLt,UInt16.toNat_toBitVec]

def reconstruct (a b : ℕ) : ℕ :=
  (Nat.chineseRemainder (by decide : Nat.Coprime 65537 786433) a b).val

theorem reconstruct_exact (v : ℕ) (hv : v < 2^32) :
    reconstruct (v%65537) (v%786433) = v := by
  have e₁ : v ≡ v % 65537 [MOD 65537] := by simp [Nat.ModEq]
  have e₂ : v ≡ v % 786433 [MOD 786433] := by simp [Nat.ModEq]
  have eq := Nat.chineseRemainder_modEq_unique (by decide : Nat.Coprime 65537 786433) e₁ e₂
  exact (eq.eq_of_lt_of_lt (by omega) (Nat.chineseRemainder_lt_mul _ _ _ (by decide)
    (by decide))).symm

def readResult (z : Env outPorts) (i : Fin 256) :=
  reconstruct (word32 (m := resultWidth.n) (z.get .here).data i).toNat
    (word32 (m := resultWidth.n) (z.get (.prev .here)).data i).toNat

def multiply (x y : Plane) : LaunchPlan (Fin 256 → ℕ) :=
  (LaunchPlan.invoke digitMulGPU .interleaved (arguments x y) ByteArray.empty rfl
    digitMul_correct.machine).map readResult

theorem multiply_exact (x y : Plane) (i : Fin 256) :
    (multiply x y).eval i = (x i).toNat * (y i).toNat := by
  let v := arguments x y
  change reconstruct (word32 (packed32 256 (plane (a v) (b v) 65537)) i).toNat
    (word32 (packed32 256 (plane (a v) (b v) 786433)) i).toNat = _
  rw [word32_packed _ _ i.isLt,word32_packed _ _ i.isLt]
  simp only [plane,v,first_arg,second_arg,PtxSym.low32_toNat,
    PtxSym.Block.u,UInt64.toNat_ofNat']
  have hz := bound (x i) (y i)
  have small (q : ℕ) : (product (x i) (y i) % q) % 2^64 % 2^32 = product (x i) (y i) % q := by
    have := Nat.mod_le (product (x i) (y i)) q
    rw [Nat.mod_eq_of_lt (show product (x i) (y i) % q < 2^64 by omega),Nat.mod_eq_of_lt (by omega)]
  rw [small,small]
  exact reconstruct_exact _ hz

theorem multiply_count (x y : Plane) (w : Artifact → ℕ) :
    (multiply x y).count w = w explutDigitArt := by
  rfl

end AdvancedCryptography.ExpLUT.GPU

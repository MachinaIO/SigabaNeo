import PE.ExpLUT.NandCosts.Formula
import PE.ExpLUT.Spec
import SigabaNeoStd.Circuit.Direct.Work.Compiler

/-! Expose the actual blocks selected by the library at each Component call. -/

namespace AdvancedCryptography.ExpLUT.Arch.NAND
open SigabaNeo SigabaNeo.Circuit SigabaNeo.Circuit.Direct
open Direct.Compiler

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1000000
open SigabaNeo.Lattices

theorem work_SampleU (m n k : ℕ) :
    callWork library SampleU.name [m, n, k] =
      (Block.sampleU (m*n) k).work := rfl

theorem work_SampleBit (m n k : ℕ) :
    callWork library SampleBit.name [m, n, k] = 0 := rfl

theorem work_SampleCBD (m n k e : ℕ) :
    callWork library SampleCBD.name [m, n, k, e] =
      (Block.sampleCBD (m*n) k e).work := rfl

theorem work_SampleFlood (m n k b : ℕ) :
    callWork library SampleFlood.name [m, n, k, b] =
      (Block.sampleWide (m*n) k b false).work := rfl

theorem work_SampleBox (m n k b : ℕ) :
    callWork library SampleBox.name [m, n, k, b] =
      (Block.sampleWide (m*n) k b true).work := rfl

theorem work_MonoMul (n k e m : ℕ) :
    callWork library MonoMul.name [n, k, e, m] =
      (Block.monomial n k m e).work := rfl

theorem work_ScaleG (m n k : ℕ) :
    callWork library ScaleG.name [m, n, k] =
      (Block.scaleG m n k).work := rfl

theorem work_VecMat (m d n k : ℕ) :
    callWork library VecMat.name [m, d, n, k] =
      (Block.vecMat m d n k).work := rfl

theorem work_MatMulT (m d p n k : ℕ) :
    callWork library MatMulT.name [m, d, p, n, k] =
      (Block.matMulT m d p n k).work := rfl

theorem work_RSub (m n k : ℕ) :
    callWork library RSub.name [m, n, k] =
      (Block.ringAdd (m*n) k true).work := rfl

theorem work_RAdd (m n k : ℕ) :
    callWork library RAdd.name [m, n, k] =
      (Block.ringAdd (m*n) k false).work := rfl

theorem work_Aut (m n k w j neg : ℕ) :
    callWork library Aut.name [m, n, k, w, j, neg] =
      (Block.automorphism m n k w j neg).work := rfl

theorem work_GInvT (m n k : ℕ) :
    callWork library GInvT.name [m, n, k] =
      (Block.digits m n k true).work := rfl

theorem work_GDec (m n k : ℕ) :
    callWork library GDec.name [m, n, k] =
      (Block.digits m n k false).work := rfl

theorem work_InBox (m n k b c : ℕ) :
    callWork library InBox.name [m, n, k, b, c] =
      (Block.inBox (m*n) k b c).work := rfl

theorem work_LutCoefs (n k b e : ℕ) :
    callWork library LutCoefs.name [n, k, b, e] =
      (Block.lutCoefs n k b e).work := rfl

theorem work_Decode (n k : ℕ) :
    callWork library Decode.name [n, k] =
      (Block.decode k).work := rfl

theorem work_Field (n v d j m x : ℕ) :
    callWork library Field.name [n, v, d, j, m, x] =
      (Block.field n v d j m x).work := rfl

theorem work_TableParse (s b t n v : ℕ) :
    callWork library TableParse.name [s, b, t, n, v] =
      (Block.table s b t n v).work := rfl

theorem work_Mask (n w : ℕ) :
    callWork library Mask.name [n, w] =
      (Block.mask (n*w)).work := rfl

theorem work_Pack (n w : ℕ) :
    callWork library Pack.name [n, w] = 0 := rfl

theorem work_Unpack (n w : ℕ) :
    callWork library Unpack.name [n, w] = 0 := rfl

theorem work_Frame (n : ℕ) :
    callWork library Frame.name [n] = 0 := rfl

theorem work_Const (w x : ℕ) :
    callWork library Const.name [w, x] = 0 := rfl

theorem work_RotBlocks (w n k s neg : ℕ) :
    callWork library RotBlocks.name [w, n, k, s, neg] = 0 := rfl

theorem work_EncBit (n k : ℕ) :
    callWork library EncBit.name [n, k] = 0 := rfl

theorem positive_k (s k : ℕ) : 0 < envG s k "K" := by
  rw [env_K, env_u]
  positivity

theorem box_le_k (s k : ℕ) : envG s k "bxB" ≤ envG s k "K" := by
  rw [env_bxB, env_K]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_right _ (by decide))

end AdvancedCryptography.ExpLUT.Arch.NAND

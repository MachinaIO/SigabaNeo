import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Signatures
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeNttForward
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeNttInverse
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeTransform
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeRawMatrixMul
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeRoots
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeUniform
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeSubtract
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeIdentity
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeNorm
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeWhite
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodePublicLift
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeLift
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeNormV
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionFirst
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeInitDigits
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeAdvance
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDot
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeDecisionRefill
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeGadget
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeFinish

/-! # Entrypoints of the runtime controllers

These definitions are shared by the host dispatch and the execution proofs.
Both controllers name the same four transform and product images. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis.Front

set_option maxRecDepth 32768

namespace Shared

def artifact : Shared → Artifact
  | .forward => ntt_forwardArt
  | .inverse => ntt_inverseArt
  | .transform => transformArt
  | .product => raw_matrix_mulArt

def decoded : Shared → KDecoded
  | .forward => ntt_forward_kernel
  | .inverse => ntt_inverse_kernel
  | .transform => transform_kernel
  | .product => raw_matrix_mul_kernel

theorem decode (op : Shared) : decodeEntry op.artifact = some op.decoded := by
  cases op with
  | forward => exact ntt_forward_ptx_decoded
  | inverse => exact ntt_inverse_ptx_decoded
  | transform => exact transform_ptx_decoded
  | product => exact raw_matrix_mul_ptx_decoded

theorem abi (op : Shared) : op.decoded.params.map (·.size) = op.sizes := by
  cases op <;> rfl

end Shared

namespace KeyOp

def artifact : KeyOp → Artifact
  | .common e => e.artifact
  | .roots => rootsArt
  | .uniform => uniformArt
  | .subtract => subtractArt
  | .identity => identityArt
  | .norm => normArt

def decoded : KeyOp → KDecoded
  | .common e => e.decoded
  | .roots => roots_kernel
  | .uniform => uniform_kernel
  | .subtract => subtract_kernel
  | .identity => identity_kernel
  | .norm => norm_kernel

theorem decode (op : KeyOp) : decodeEntry op.artifact = some op.decoded := by
  cases op with
  | common e => exact e.decode
  | roots => exact roots_ptx_decoded
  | uniform => exact uniform_ptx_decoded
  | subtract => exact subtract_ptx_decoded
  | identity => exact identity_ptx_decoded
  | norm => exact norm_ptx_decoded

theorem abi (op : KeyOp) : op.decoded.params.map (·.size) = op.sizes := by
  cases op with
  | common e => exact e.abi
  | _ => rfl

end KeyOp

namespace SampleOp

def artifact : SampleOp → Artifact
  | .common e => e.artifact
  | .white => whiteArt
  | .publicLift => public_liftArt
  | .lift => liftArt
  | .normV => norm_vArt
  | .first => decision_firstArt
  | .init => init_digitsArt
  | .advance => advanceArt
  | .dot => dotArt
  | .refill => decision_refillArt
  | .gadget => gadgetArt
  | .finish => finishArt

def decoded : SampleOp → KDecoded
  | .common e => e.decoded
  | .white => white_kernel
  | .publicLift => public_lift_kernel
  | .lift => lift_kernel
  | .normV => norm_v_kernel
  | .first => decision_first_kernel
  | .init => init_digits_kernel
  | .advance => advance_kernel
  | .dot => dot_kernel
  | .refill => decision_refill_kernel
  | .gadget => gadget_kernel
  | .finish => finish_kernel

theorem decode (op : SampleOp) : decodeEntry op.artifact = some op.decoded := by
  cases op with
  | common e => exact e.decode
  | white => exact white_ptx_decoded
  | publicLift => exact public_lift_ptx_decoded
  | lift => exact lift_ptx_decoded
  | normV => exact norm_v_ptx_decoded
  | first => exact decision_first_ptx_decoded
  | init => exact init_digits_ptx_decoded
  | advance => exact advance_ptx_decoded
  | dot => exact dot_ptx_decoded
  | refill => exact decision_refill_ptx_decoded
  | gadget => exact gadget_ptx_decoded
  | finish => exact finish_ptx_decoded

theorem abi (op : SampleOp) : op.decoded.params.map (·.size) = op.sizes := by
  cases op with
  | common e => exact e.abi
  | _ => rfl

end SampleOp

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled

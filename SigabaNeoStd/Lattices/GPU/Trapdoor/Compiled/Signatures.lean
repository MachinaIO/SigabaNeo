import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Launch

/-! Parameter widths in bytes. Descriptors are single by-value parameters.
The decoder checks these lists against each entry in `Images`. -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled

def Shared.sizes : Shared → List ℕ
  | .forward => [2048,8,4,4,8,8]
  | .inverse => [2048,8,4,4,8,8]
  | .transform => [2048,4,8,1]
  | .product => [768,768,768,768,8,8,8,8,8,8,1,1,256]

def KeyOp.sizes : KeyOp → List ℕ
  | .common e => e.sizes
  | .roots => [160,8,40,4]
  | .uniform => [160,80,8,8,8]
  | .subtract => [160,80,8]
  | .identity => [160,8]
  | .norm => [160,8]

def SampleOp.sizes : SampleOp → List ℕ
  | .common e => e.sizes
  | .white => [160,8,8]
  | .publicLift => [160,8,8,8]
  | .lift => [160,8,8]
  | .normV => [160,8,8]
  | .first => [160,8,8,8,8,4]
  | .init => [160,8,8]
  | .advance => [160,8]
  | .dot => [160,8,8]
  | .refill => [160,8,8,8,8,4]
  | .gadget => [160,80,8,8,8,8,8]
  | .finish => [160,8,8,8]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled

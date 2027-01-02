import SigabaNeo.Trusted.Circuit.Component

/-! # Big-endian words shared by circuit programs and tape machines -/

namespace SigabaNeo.Circuit.Component

@[simp] theorem length_bitsBE (w x : ℕ) : (bitsBE w x).length = w := by simp [bitsBE]

theorem bitsBE_succ (w x : ℕ) : bitsBE (w + 1) x = x.testBit w :: bitsBE w x := by
  simp [bitsBE, List.range_succ]

end SigabaNeo.Circuit.Component

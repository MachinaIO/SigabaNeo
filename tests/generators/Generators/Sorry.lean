import Generators.TwoLevels

/-! Negative fixture: the certificate is `sorry`. -/

namespace Generators.Sorry

open SigabaNeo.Benchmark BenchFamilies

theorem certified : Certified avoidAttackFamily 2 8 8 Generators.TwoLevels.generate := by
  sorry

end Generators.Sorry

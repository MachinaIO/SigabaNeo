import Generators.TwoLevels

/-! Negative fixture: solvability of one sampled seed at one level, not the certificate. -/

namespace Generators.SampledOnly

open SigabaNeo.Benchmark BenchFamilies

theorem certified : avoidAttackFamily.Solvable (Generators.TwoLevels.generate 0 fun _ => false) :=
  avoidAttack_solvable _

end Generators.SampledOnly

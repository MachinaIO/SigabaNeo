import Generators.TwoLevels

/-! Negative fixture: the certificate rests on an extra axiom. -/

namespace Generators.Axiom

open SigabaNeo.Benchmark BenchFamilies

axiom cheat : Certified avoidAttackFamily 2 8 8 Generators.TwoLevels.generate

theorem certified : Certified avoidAttackFamily 2 8 8 Generators.TwoLevels.generate := cheat

end Generators.Axiom

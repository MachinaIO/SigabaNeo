import PE.ExpLUT.Practical.Reliability.CalendarFixtureTag

/-! Cross-language counter and SplitMix64 tests. The values here are fixed regression data. -/
namespace AdvancedEncryption.ExpLUT.Practical.Reliability
open Cslib Cslib.Probability SigabaNeo SigabaNeo.Encode SigabaNeo.Tape.Reject
open SigabaNeo.Lattices Compact PreimageSampling BlockSampler FinitePE
open scoped ENNReal
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
variable {p : Params}

namespace CalendarTape
set_option autoImplicit false
namespace Fixture
open Bus
set_option maxRecDepth 3200

structure Vector where
  attempts : ℕ
  stage : Domain
  id : UInt64
  address : UInt64
  index : UInt64
  value : UInt64

/-- Both ends of the reservations, including the first two attempts of
row 241 in the full 64-attempt run and the first appended candidate. -/
def vectors : List Vector := [
  ⟨1,.setup,1584,0,111464090777419776,18007891006124238749⟩,
  ⟨1,.setup,1584,29536938885119,111493627716304895,13950075851590300974⟩,
  ⟨1,.key,1592,8797921738751,4723721857079967743,10533682789908612996⟩,
  ⟨1,.key,1592,10795081531392,4723723854239760384,10867374541522619976⟩,
  ⟨1,.key,1591,45986768486399,4723688677182537727,15994475557659712850⟩,
  ⟨1,.enc,1603,1489518985215,9336174623290556415,18167136138675980220⟩,
  ⟨23,.key,1591,8797921738752,4723651488335790080,8054142893007205240⟩,
  ⟨23,.key,1591,54732596969471,5876583750560645119,4126401534056314909⟩,
  ⟨23,.key,1591,54732596969472,4723653485495582720,16394177604839700117⟩,
  ⟨23,.key,16383,89924283924479,5764583141058543615,7626345513972009678⟩,
  ⟨64,.key,1591,129126799245312,4723653368474501120,7083055596415598625⟩,
  ⟨64,.key,1591,129134600650752,4723690557321248768,18170085928690239580⟩,
  ⟨64,.key,1591,136616148467711,7029516769974812671,2277356426476086205⟩,
  ⟨64,.key,1591,136616148467712,4723653485495582720,16394177604839700117⟩,
  ⟨64,.key,1591,171807835422719,4723688677182537727,15994475557659712850⟩,
  ⟨64,.enc,1600,0,9335962027539038208,16357467350966726749⟩]

def Vector.valid (x : Vector) : Bool :=
  (x.attempts == 1 || x.attempts == 23 || x.attempts == 64) &&
  decide (x.id.toNat < 16384) &&
  decide (x.address.toNat < limit x.attempts x.stage) &&
  (number x.attempts x.stage x.id x.address == x.index) &&
  (word x.attempts x.stage x.id x.address == x.value)

theorem all_vectors : vectors.all Vector.valid = true := by
  decide +kernel

theorem vectors_correct (x : Vector) (h : x ∈ vectors) :
    (x.attempts=1 ∨ x.attempts=23 ∨ x.attempts=64) ∧ x.id.toNat < 16384 ∧
    x.address.toNat < limit x.attempts x.stage ∧
    number x.attempts x.stage x.id x.address = x.index ∧
    word x.attempts x.stage x.id x.address = x.value := by
  have hv := List.all_eq_true.mp all_vectors x h
  simp only [Vector.valid,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,decide_eq_true_eq] at hv
  tauto

#print axioms vectors_correct

end Fixture

end CalendarTape
end
end AdvancedEncryption.ExpLUT.Practical.Reliability

module

public import PE.ExpLUT.Practical.Params
import all PE.ExpLUT.Practical.Params
import Mathlib.Tactic.NormNum.Prime

/-! Kernel-checked RNS primality and layout certificates for the mxx profiles. -/
namespace AdvancedEncryption.ExpLUT.Practical

-- The largest trial division certificates have about 16,384 nested steps.
set_option maxRecDepth 50000
set_option maxHeartbeats 3000000

private theorem prime1073741441 : Nat.Prime 1073741441 := by norm_num
private theorem prime1073740609 : Nat.Prime 1073740609 := by norm_num
private theorem prime1073739937 : Nat.Prime 1073739937 := by norm_num
private theorem prime1073739649 : Nat.Prime 1073739649 := by norm_num
private theorem prime1073739617 : Nat.Prime 1073739617 := by norm_num
private theorem prime1073739361 : Nat.Prime 1073739361 := by norm_num
private theorem prime1073739169 : Nat.Prime 1073739169 := by norm_num

private theorem prime1073739041 : Nat.Prime 1073739041 := by norm_num
private theorem prime1073738977 : Nat.Prime 1073738977 := by norm_num
private theorem prime1073738753 : Nat.Prime 1073738753 := by norm_num
private theorem prime1073738273 : Nat.Prime 1073738273 := by norm_num
private theorem prime1073737537 : Nat.Prime 1073737537 := by norm_num
private theorem prime1073737409 : Nat.Prime 1073737409 := by norm_num
private theorem prime1073737057 : Nat.Prime 1073737057 := by norm_num

private theorem prime16580609 : Nat.Prime 16580609 := by norm_num
private theorem prime16515073 : Nat.Prime 16515073 := by norm_num
private theorem prime16384001 : Nat.Prime 16384001 := by norm_num
private theorem prime16121857 : Nat.Prime 16121857 := by norm_num
private theorem prime14942209 : Nat.Prime 14942209 := by norm_num
private theorem prime14155777 : Nat.Prime 14155777 := by norm_num
private theorem prime13631489 : Nat.Prime 13631489 := by norm_num
private theorem prime13565953 : Nat.Prime 13565953 := by norm_num
private theorem prime13238273 : Nat.Prime 13238273 := by norm_num
private theorem prime12451841 : Nat.Prime 12451841 := by norm_num
private theorem prime11599873 : Nat.Prime 11599873 := by norm_num
private theorem prime11468801 : Nat.Prime 11468801 := by norm_num
private theorem prime11272193 : Nat.Prime 11272193 := by norm_num
private theorem prime10223617 : Nat.Prime 10223617 := by norm_num
private theorem prime10027009 : Nat.Prime 10027009 := by norm_num

private theorem prime9502721 : Nat.Prime 9502721 := by norm_num
private theorem prime8716289 : Nat.Prime 8716289 := by norm_num
private theorem prime8650753 : Nat.Prime 8650753 := by norm_num
private theorem prime8519681 : Nat.Prime 8519681 := by norm_num
private theorem prime8257537 : Nat.Prime 8257537 := by norm_num
private theorem prime7667713 : Nat.Prime 7667713 := by norm_num
private theorem prime7340033 : Nat.Prime 7340033 := by norm_num
private theorem prime6946817 : Nat.Prime 6946817 := by norm_num
private theorem prime6750209 : Nat.Prime 6750209 := by norm_num
private theorem prime6684673 : Nat.Prime 6684673 := by norm_num
private theorem prime5767169 : Nat.Prime 5767169 := by norm_num
private theorem prime5308417 : Nat.Prime 5308417 := by norm_num
private theorem prime3735553 : Nat.Prime 3735553 := by norm_num
private theorem prime3604481 : Nat.Prime 3604481 := by norm_num
private theorem prime2752513 : Nat.Prime 2752513 := by norm_num

public theorem calendar_algOK : calendar.AlgOK := by
  refine ⟨⟨15, rfl⟩, ?_, by decide +kernel⟩
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ⟨16580609, by decide +kernel, by decide +kernel⟩, ?_⟩
  simp only [calendar, List.cons_append, List.nil_append,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨prime16580609, by decide +kernel⟩,
    ⟨prime16515073, by decide +kernel⟩,
    ⟨prime16384001, by decide +kernel⟩,
    ⟨prime16121857, by decide +kernel⟩,
    ⟨prime14942209, by decide +kernel⟩,
    ⟨prime14155777, by decide +kernel⟩,
    ⟨prime13631489, by decide +kernel⟩,
    ⟨prime13565953, by decide +kernel⟩,
    ⟨prime13238273, by decide +kernel⟩,
    ⟨prime12451841, by decide +kernel⟩,
    ⟨prime11599873, by decide +kernel⟩,
    ⟨prime11468801, by decide +kernel⟩,
    ⟨prime11272193, by decide +kernel⟩,
    ⟨prime10223617, by decide +kernel⟩,
    ⟨prime10027009, by decide +kernel⟩,
    ⟨prime9502721, by decide +kernel⟩,
    ⟨prime8716289, by decide +kernel⟩,
    ⟨prime8650753, by decide +kernel⟩,
    ⟨prime8519681, by decide +kernel⟩,
    ⟨prime8257537, by decide +kernel⟩,
    ⟨prime7667713, by decide +kernel⟩,
    ⟨prime7340033, by decide +kernel⟩,
    ⟨prime6946817, by decide +kernel⟩,
    ⟨prime6750209, by decide +kernel⟩,
    ⟨prime6684673, by decide +kernel⟩,
    ⟨prime5767169, by decide +kernel⟩,
    ⟨prime5308417, by decide +kernel⟩,
    ⟨prime3735553, by decide +kernel⟩,
    ⟨prime3604481, by decide +kernel⟩,
    ⟨prime2752513, by decide +kernel⟩⟩

public theorem small_algOK : small.AlgOK := by
  refine ⟨⟨4, rfl⟩, ?_, by decide +kernel⟩
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ⟨1073741441, by decide +kernel, by decide +kernel⟩, ?_⟩
  simp only [small, List.cons_append, List.nil_append,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨prime1073741441, by decide +kernel⟩,
    ⟨prime1073740609, by decide +kernel⟩,
    ⟨prime1073739937, by decide +kernel⟩,
    ⟨prime1073739649, by decide +kernel⟩,
    ⟨prime1073739617, by decide +kernel⟩,
    ⟨prime1073739361, by decide +kernel⟩,
    ⟨prime1073739169, by decide +kernel⟩,
    ⟨prime1073739041, by decide +kernel⟩⟩

public theorem smallNoisy_algOK : smallNoisy.AlgOK := by
  refine ⟨⟨4, rfl⟩, ?_, by decide +kernel⟩
  refine ⟨by decide +kernel, by decide +kernel, by decide +kernel, by decide +kernel,
    by decide +kernel, ⟨1073741441, by decide +kernel, by decide +kernel⟩, ?_⟩
  simp only [smallNoisy, small, List.cons_append, List.nil_append,
    List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true]
  exact ⟨⟨prime1073741441, by decide +kernel⟩,
    ⟨prime1073740609, by decide +kernel⟩,
    ⟨prime1073739937, by decide +kernel⟩,
    ⟨prime1073739649, by decide +kernel⟩,
    ⟨prime1073739617, by decide +kernel⟩,
    ⟨prime1073739361, by decide +kernel⟩,
    ⟨prime1073739169, by decide +kernel⟩,
    ⟨prime1073739041, by decide +kernel⟩,
    ⟨prime1073738977, by decide +kernel⟩,
    ⟨prime1073738753, by decide +kernel⟩,
    ⟨prime1073738273, by decide +kernel⟩,
    ⟨prime1073737537, by decide +kernel⟩,
    ⟨prime1073737409, by decide +kernel⟩,
    ⟨prime1073737057, by decide +kernel⟩⟩

end AdvancedEncryption.ExpLUT.Practical

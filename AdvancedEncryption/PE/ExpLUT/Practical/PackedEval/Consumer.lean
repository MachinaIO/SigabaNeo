import PE.ExpLUT.Practical.PackedEval.Output

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}

/-- The last 60 positions of the key are the output contribution. -/
abbrev startOutput := 256*295 + 256*45*60 + 256*1*30 + 256

theorem output_length : calendar.keyLength = startOutput+60 := by
  rw [Params.keyLength,sorted_indices,List.length_map,helper_len];rfl

def tailIndex (j : Fin 60) : Fin calendar.keyLength :=
  ⟨startOutput+j.val, by rw [output_length];omega⟩

local instance : NeZero calendar.W := ⟨by decide⟩

theorem matrix_tail (K : Pub) (j : Fin 60) :
    (matrix K date).matrix 0 (tailIndex j) = (evaluate K 0 date).1 0 j := by
  have h : calendar.keyLength - FinitePE.m calendar = startOutput := by
    rw [output_length];rfl
  simp only [matrix,h,tailIndex,Nat.not_lt.mpr (Nat.le_add_right startOutput j.val),
    ite_false,Fin.val_zero,ite_true,Nat.add_sub_cancel_left]

theorem extended_tail (K : Pub) (C : Cipher) (j : Fin 60) :
    extended K date C (tailIndex j) =
      (evaluate K C date).2 j - (evaluate K 0 date).1 1 j := by
  have hl : calendar.helperIndices.length=45 := by rw [sorted_indices,List.length_map,helper_len]
  simp only [extended,tailIndex,hl,show calendar.W=256 by rfl,show calendar.mB=295 by rfl,
    show FinitePE.m calendar=60 by rfl,show calendar.mc=1 by rfl,show calendar.tau=30 by rfl]
  unfold startOutput
  split_ifs <;> try omega
  rw [show 256*295+256*45*60+256*1*30+256+↑j-256*295-256*45*60-256*1*30-256=j.val by omega]

theorem key_output (K : Pub) (qs : Queries) (j : Fin 60) :
    Spectrum false (read false (output K qs) j.val) ((matrix K date).matrix 0 (tailIndex j)) := by
  rw [matrix_tail]
  simpa only [Nat.zero_mul,Nat.zero_add] using result (offline K qs (r := 0) (by decide) j.isLt) j.isLt

theorem ct_output (K : Pub) (qs : Queries) (i : ℕ) (j : Fin 60) :
    Spectrum false (sub (read false (output K qs) ((2+i)*60+j.val))
      (read false (output K qs) (1*60+j.val)))
      (extended K date (ciphertext K (qs i)) (tailIndex j)) := by
  rw [extended_tail]
  exact (result (online K qs i j.isLt) j.isLt).sub
    (result (offline K qs (r := 1) (by decide) j.isLt) j.isLt)

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval

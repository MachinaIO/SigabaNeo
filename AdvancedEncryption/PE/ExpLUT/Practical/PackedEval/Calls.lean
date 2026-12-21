import PE.ExpLUT.Practical.PackedEval.Schedule

namespace AdvancedEncryption.ExpLUT.Practical.PackedEval
open SigabaNeo.Lattices Cslib PackedRing FinitePE
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 6000
variable {a b c d e i j k l m n p r t u w : ℕ}

variable {big : Bool}
theorem reset_add {x : Buffer} {A : Model big} (hx : Spectrum big x A) (v : Buffer)
    (hm : m ∈ towers big) (hi : i<N) :
    update true false v x m i = x m i := by
  have h := (hx _ hm ⟨i,hi⟩).fit
  change cut m (0+x m i) = x m i
  rw [Nat.zero_add,cut,ite_eq_right (not_le.mpr h)]

theorem op_call (x old : ℕ → Buffer) (p e : ℕ) (reset neg : Bool)
    (hm : m ∈ towers big) (hi : i<N) :
    read big (unaryWord big reset neg e (store big old) (store big x)) p m i =
      update reset neg (old p) (autoLeft e (x p)) m i := by
  rw [← unary_eq,opSlots,read_store _ _ hm hi,update_at,update_at,read_store _ _ hm hi]
  by_cases h : e=0
  · simp only [autoLeft,ite_eq_left h,read_store _ _ hm hi]
  · simp only [autoLeft,ite_eq_right h,permute,slotAut]
    rw [read_store _ _ hm (source_bound hi (auto_index e).2.2).1]

theorem encrypt_call (s : Buffer) (x old : ℕ → Buffer) (p : ℕ) (neg : Bool)
    (hm : m ∈ towers big) (hi : i<N) :
    read big (kernelWord big false neg 0 1 0 1 (store big old) (store big fun _ => s)
        (store big x)) p m i =
      update false neg (old p) (times s (x p)) m i := by
  rw [← kernel_eq,mulSlots,read_store _ _ hm hi,update_at,update_at,read_store _ _ hm hi]
  simp only [autoLeft,ite_true,operand,mul_zero,mul_one,Fin.val_eq_zero,add_zero,times,dot,
    read_store _ _ hm hi]

theorem dot_call (x y : ℕ → Buffer) (v : Buffer) (k : ℕ) (reset : Bool)
    (hm : m ∈ towers false) (hi : i<N) :
    read false (kernelWord false reset false 0 k 0 0 (store false fun _ => v)
        (store false x) (store false y)) 0 m i =
      update reset false v (dot (fun d : Fin k => x d) (fun d => y d)) m i := by
  rw [← kernel_eq,mulSlots,read_store _ _ hm hi,update_at,update_at,read_store _ _ hm hi]
  simp only [autoLeft,ite_true,operand,mul_zero,zero_add,dot,read_store _ _ hm hi]

end
end AdvancedEncryption.ExpLUT.Practical.PackedEval

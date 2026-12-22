import ExpLUT.FlowFactorWindows

/-! Both unrolled division loops terminate within 9,120 real instructions apiece with valid access windows. -/

namespace ExpLUT.Flow
open Lachesis Lachesis.Front Replay

set_option maxHeartbeats 1200000

set_option maxHeartbeats 5500000
set_option maxRecDepth 4096

/-- A quartet of quotient bits at a time, with possible loads from
    either limb. All other incoming control registers below 746 survive. -/
theorem factor_real (f : Factor) (x : File) (w a k b fuel : Nat)
    (span : Span f a 48 true) (ptr : x 739 = a+17)
    (bound : k < 48) (start : x 746 = 4*k+3)
    (budget : k*190+190+b ≤ fuel)
    (tail : ∀ y : File, (∀ i : Nat, i < 746 → y i = x i) → f.cost 1165 y w b) :
    f.cost 982 x w fuel := by
  induction k generalizing x fuel with
  | zero =>
    refine factor_window0 (b:=154+b) span ptr (by omega) ?_
    refine factor_window1 (b:=114+b) span ptr (by omega) ?_
    refine factor_window2 (b:=78+b) span ptr (by omega) ?_
    unfold Factor.cost
    fcput 0
    · simp [value,AluOp.apply,start]
    refine factor_window3 (b:=11+b) span (by simp [put,ptr]) (by fcbudget) ?_
    unfold Factor.cost
    fcput 4294967295
    · simp [value,AluOp.apply,put,start]
    fcput 0
    · finfer
    fcno
    refine Safe.more (b:=b) ?_ (by fcbudget)
    apply tail
    intro i hi
    simp [put,hi.ne,(Nat.lt_of_lt_of_le hi (by decide : (746 : Nat) ≤ 818)).ne,
      (Nat.lt_of_lt_of_le hi (by decide : (746 : Nat) ≤ 865)).ne]
  | succ k ih =>
    rw [Nat.add_mul,one_mul] at budget
    refine factor_window0 (b:=k*190+344+b) span ptr (by omega) ?_
    refine factor_window1 (b:=k*190+304+b) span ptr (by omega) ?_
    refine factor_window2 (b:=k*190+268+b) span ptr (by omega) ?_
    unfold Factor.cost
    fcput (4*(k+1))
    · simp [value,AluOp.apply,start]
      omega
    refine factor_window3 (b:=k*190+201+b) span (by simp [put,ptr]) (by fcbudget) ?_
    unfold Factor.cost
    fcput (4*k+3)
    · simp [value,AluOp.apply,put,start]
      omega
    fcput 1
    · finfer
    fcyes
    refine ih _ _ (by simp [put,ptr]) (by omega) (by simp [put]) (by fcbudget) ?_
    intro y hy
    apply tail
    intro i hi
    rw [hy i hi]
    simp [put,hi.ne,(Nat.lt_of_lt_of_le hi (by decide : (746 : Nat) ≤ 818)).ne,
      (Nat.lt_of_lt_of_le hi (by decide : (746 : Nat) ≤ 865)).ne]

/-- A quartet of quotient bits at a time, with possible loads from
    either limb. All other incoming control registers below 878 survive. -/
theorem factor_imaginary (f : Factor) (x : File) (w a k b fuel : Nat)
    (span : Span f a 48 true) (ptr : x 739 = a+17)
    (bound : k < 48) (start : x 878 = 4*k+3)
    (budget : k*190+190+b ≤ fuel)
    (tail : ∀ y : File, (∀ i : Nat, i < 878 → y i = x i) → f.cost 1363 y w b) :
    f.cost 1180 x w fuel := by
  induction k generalizing x fuel with
  | zero =>
    refine factor_window4 (b:=154+b) span ptr (by omega) ?_
    refine factor_window5 (b:=114+b) span ptr (by omega) ?_
    refine factor_window6 (b:=78+b) span ptr (by omega) ?_
    unfold Factor.cost
    fcput 0
    · simp [value,AluOp.apply,start]
    refine factor_window7 (b:=11+b) span (by simp [put,ptr]) (by fcbudget) ?_
    unfold Factor.cost
    fcput 4294967295
    · simp [value,AluOp.apply,put,start]
    fcput 0
    · finfer
    fcno
    refine Safe.more (b:=b) ?_ (by fcbudget)
    apply tail
    intro i hi
    simp [put,hi.ne,(Nat.lt_of_lt_of_le hi (by decide : (878 : Nat) ≤ 950)).ne,
      (Nat.lt_of_lt_of_le hi (by decide : (878 : Nat) ≤ 997)).ne]
  | succ k ih =>
    rw [Nat.add_mul,one_mul] at budget
    refine factor_window4 (b:=k*190+344+b) span ptr (by omega) ?_
    refine factor_window5 (b:=k*190+304+b) span ptr (by omega) ?_
    refine factor_window6 (b:=k*190+268+b) span ptr (by omega) ?_
    unfold Factor.cost
    fcput (4*(k+1))
    · simp [value,AluOp.apply,start]
      omega
    refine factor_window7 (b:=k*190+201+b) span (by simp [put,ptr]) (by fcbudget) ?_
    unfold Factor.cost
    fcput (4*k+3)
    · simp [value,AluOp.apply,put,start]
      omega
    fcput 1
    · finfer
    fcyes
    refine ih _ _ (by simp [put,ptr]) (by omega) (by simp [put]) (by fcbudget) ?_
    intro y hy
    apply tail
    intro i hi
    rw [hy i hi]
    simp [put,hi.ne,(Nat.lt_of_lt_of_le hi (by decide : (878 : Nat) ≤ 950)).ne,
      (Nat.lt_of_lt_of_le hi (by decide : (878 : Nat) ≤ 997)).ne]

end ExpLUT.Flow

namespace ExpLUT
#print axioms Flow.factor_real
#print axioms Flow.factor_imaginary
end ExpLUT

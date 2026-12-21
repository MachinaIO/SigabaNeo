import ExpLUT.MulWork

/-! All three private array copies. The load stream can reserve the second register for a following loop counter. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace MulStage
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)

private theorem peek {s : S} {d x y : Nat} (ne : y ≠ d) :
    (s.set d x).regs y = s.regs y := by simp [TState.set,ne]
private theorem nextReg (s : S) (d : Nat) : s.adv.regs d = s.regs d := rfl
private theorem atReg (s : S) (d x : Nat) : (s.set d x).regs d = some x := by simp [TState.set]


variable {s : S} {e : E} {tr cut tail} {m : Move} {x : Nat → Nat} {i n N a : Nat}

private theorem applyLoads (less : 113 < m.start) (pos : 0 < i) (len : i+n = N) (size : N ≤ 224)
    (base : s.regs 10 = some depot)
    (cont : ∀ t : S, (∀ z : Nat, z < m.reg i → t.regs z = s.regs z) →
      (∀ z, i ≤ z → z < N → t.regs (m.reg z) = some (x z)) → Cert e cut t tail tr) :
    Cert e cut s (unroll m.get i n ++ tail) (unroll (gather x) i n ++ tr) := by
  induction n generalizing i s with
  | zero => exact cont _ (fun _ _ => rfl) (by intro z lo hi; omega)
  | succ n ih =>
    have sz : m.start < m.reg i ∧ m.reg i < m.reg (i+1) := by
      by_cases h : m.reset <;> simp [Move.reg,h,Nat.ne_of_gt pos]; omega
    rw [unroll,unroll]
    simp only [Move.get,gather,List.cons_append,List.nil_append]
    apply Cert.load
    · simp [TState.val,base,depot,ofInt]; omega
    refine ih (i := i+1) (by omega) (by omega) ?_ ?_
    · simp (disch := omega) only [nextReg,peek,base]
    intro t keep all
    apply cont
    · intro z hz; rw [keep _ (by omega)]; simp (disch := omega) only [nextReg,peek]
    · intro z hz hz'
      by_cases same : z=i
      · subst z; rw [keep _ (by omega)]; simp only [nextReg,atReg]
      exact all z (by omega) hz'

private theorem loadAll (less : 113 < m.start) (pos : 0 < N) (size : N ≤ 224)
    (base : s.regs 10 = some depot)
    (cont : ∀ t : S, (∀ z : Nat, z < m.start → t.regs z = s.regs z) →
      (m.reset → t.regs (m.start+1) = some 0) →
      (∀ z < N, t.regs (m.reg z) = some (x z)) → Cert e cut t tail tr) :
    Cert e cut s (m.get 0 ++ ((if m.reset then [(none,Instr.alu .mov (m.start+1) [.imm 0])] else []) ++
      (unroll m.get 1 (N-1) ++ tail))) (unroll (gather x) 0 N ++ tr) := by
  rw [show unroll (gather x) 0 N = gather x 0 ++ unroll (gather x) 1 (N-1) by
    conv => lhs; rw [← Nat.sub_add_cancel pos,unroll]]
  simp only [Move.get,gather,List.cons_append,List.nil_append]
  apply Cert.load
  · simp [TState.val,base,depot,ofInt]
  have eq : m.reg 0 = m.start := by simp [Move.reg]
  rw [eq]
  have big : m.start < m.reg 1 := by unfold Move.reg; split <;> omega
  by_cases reset : m.reset
  · simp only [ite_eq_left reset,List.cons_append,List.nil_append]
    lowerALU
    refine applyLoads less (by decide) (by omega) size ?_ ?_
    · simp (disch := omega) only [nextReg,peek,base]
    intro t keep all
    refine cont _ ?_ ?_ ?_
    · intro z hz; rw [keep _ (by omega)]; simp (disch := omega) only [nextReg,peek]
    · intro _
      rw [keep _ (by simp [Move.reg,reset])]
      simp only [nextReg,atReg]; rfl
    · intro z hz
      cases z with
      | zero => rw [eq,keep _ big]; simp (disch := omega) only [nextReg,peek,atReg]
      | succ z => exact all _ (by omega) hz
  · simp only [ite_eq_right reset,List.nil_append]
    refine applyLoads less (by decide) (by omega) size ?_ ?_
    · simp (disch := omega) only [nextReg,peek,base]
    intro t keep all
    refine cont _ ?_ (fun h => (reset h).elim) ?_
    · intro z hz; rw [keep _ (by omega)]; simp (disch := omega) only [nextReg,peek]
    · intro z hz
      cases z with
      | zero => rw [eq,keep _ big]; simp only [nextReg,atReg]
      | succ z => exact all _ (by omega) hz

private theorem storeAll (bound : ∀ i, x i < B) (len : i+n = N) (size : N ≤ 224) (small : a ≤ 5488)
    (base : s.regs m.dest = some (depot+a)) (data : ∀ z < N, s.regs (m.reg z) = some (x z))
    (cont : ∀ t : S, t.regs = s.regs → Cert e cut t tail tr) :
    Cert e cut s (unroll m.put i n ++ tail) (unroll (stash x a) i n ++ tr) := by
  induction n generalizing s i with
  | zero => exact cont _ rfl
  | succ n ih =>
    rw [unroll,unroll]
    simp only [Move.put,stash,List.cons_append,List.nil_append]
    rw [← Nat.mod_eq_of_lt (bound i)]
    apply Cert.localWord (x i)
    · simp [TState.val,base,depot,ofInt]; omega
    · exact data _ (by omega)
    · exact ih (s := s.adv) (by omega) base data (fun t eq => cont t eq)

end MulStage
open MulStage
open Switch (depot)

theorem stage_copy {s : S} {e : E} {tr cut tail} {m : Move} {x : Nat → Nat} {N a : Nat}
    (less : 113 < m.start) (dest : m.dest < 113) (pos : 0 < N) (size : N ≤ 224) (small : a ≤ 5488)
    (bound : ∀ i, x i < B) (base : s.regs 10 = some depot)
    (ptr : s.regs m.dest = some (depot+a))
    (cont : ∀ t : S, (∀ z : Nat, z < m.start → t.regs z = s.regs z) →
      (m.reset → t.regs (m.start+1) = some 0) → Cert e cut t tail tr) :
    Cert e cut s (m.code N ++ tail) (MulStage.copy x a N ++ tr) := by
  simp only [Move.code,MulStage.copy,List.append_assoc]
  apply MulStage.loadAll less pos size base
  intro t keep zero data
  refine MulStage.storeAll bound (by omega) size small ((keep _ (by omega)).trans ptr) data ?_
  intro u eq
  apply cont
  · rw [eq]; exact keep
  · rw [eq]; exact zero

#print axioms stage_copy
end ExpLUT

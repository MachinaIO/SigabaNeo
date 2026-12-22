import ExpLUT.InitReplay

/-! Exact unsigned add-and-normalize idiom. The modulus need not be prime. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

def reduce (d sum q : Nat) : Code := [
  (none,.alu (.setp .lt 64 false) d [.reg sum,.reg q]),
  (none,.alu .selp (d+1) [.imm 0,.reg q,.reg d]),
  (none,.alu (.sub 64) (d+2) [.reg sum,.reg (d+1)])]

def Below (r s : RF) (d : Nat) := ∀ t < d, s t = r t

theorem put_same (r : RF) (d v : Nat) : put r d v d = some v := by simp [put]
theorem put_lt {t d : Nat} (r : RF) (v : Nat) (h : t < d) : put r d v t = r t := by
  simp [put,Nat.ne_of_lt h]

theorem normalize {w : World} {r : RF} {a b d x q : Nat}
    (ha : r a = some x) (hb : r b = some q)
    (lo : a < d) (lo' : b < d) (hq : q < B) (fit : x < B) (bound : x < 2*q) :
    ∃ s, Block w r (reduce d a b) s ∧ Below r s d ∧ s (d+2) = some (x%q) := by
  let c := if x < q then 1 else 0
  let y := if x < q then 0 else q
  have cmp : AluOp.apply (.setp .lt 64 false) [x,q] = c := by
    unfold B at fit hq
    simp [AluOp.apply,Cmp.on,Cmp.test,c]
    split_ifs <;> omega
  have sel : AluOp.apply .selp [0,q,c] = y := by
    unfold c y
    split <;> rfl
  have minus : AluOp.apply (.sub 64) [x,y] = x%q := by
    unfold B at fit
    simp only [AluOp.apply,ofInt,y]
    split
    next lt => rw [Nat.mod_eq_of_lt lt]; omega
    next ge =>
      rw [Nat.mod_eq_sub_mod (by omega : q ≤ x),Nat.mod_eq_of_lt (by omega : x-q < q)]
      omega
  refine ⟨put (put (put r d c) (d+1) y) (d+2) (x%q),?_,?_,put_same ..⟩
  · unfold reduce
    refine Block.cons (alu [x,q] c ?_ rfl rfl cmp) ?_
    · simp [arg,ha,hb]
    refine Block.cons (alu [0,q,c] y ?_ rfl rfl sel) ?_
    · simp [arg,put_same,put_lt _ _ lo',hb]
    refine Block.cons (alu [x,y] (x%q) ?_ rfl rfl minus) Block.nil
    simp [arg,put_same,put_lt _ _ lo,put_lt _ _ (by omega : a < d+1),ha]
  · intro t ht
    rw [put_lt _ _ (by omega : t < d+2),put_lt _ _ (by omega : t < d+1),put_lt _ _ ht]

theorem add64 {w : World} {r : RF} {d a b x y : Nat}
    (ha : r a = some x) (hb : r b = some y) (fit : x+y < B) :
    Cycle w r (none,.alu (.add 64) d [.reg a,.reg b]) (put r d (x+y)) :=
  alu [x,y] (x+y) (by simp [arg,ha,hb]) rfl rfl (Nat.mod_eq_of_lt fit)

end ExpLUT.InitPTX

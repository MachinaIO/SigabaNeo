import ExpLUT.HelperBase

/-! All towers of one helper product in the original register schedule. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Helper
open Switch (Tower unroll Gives)

private theorem peek {s : S} {d x y : Nat} (ne : y ≠ d) :
    (s.set d x).regs y = s.regs y := by simp [TState.set,ne]
private theorem nextReg (s : S) (d : Nat) : s.adv.regs d = s.regs d := rfl
private theorem atReg (s : S) (d x : Nat) : (s.set d x).regs d = some x := by simp [TState.set]


def counter (L : Nat) := Mac.Base.limb.reg L
def flagReg (L : Nat) := if L = 4 then 3576 else 3670

private theorem sizes {L} (shape : L = 4 ∨ L = 7) :
    40 < counter L ∧ 1082 < counter L ∧ counter L < temp L ∧ laneReg L < temp L ∧
    laneReg L ≠ counter L ∧ temp L < Mac.first L ∧ Mac.first L < flagReg L := by
  rcases shape with rfl|rfl <;> decide

private theorem increment {s : S} {e : E} {cut tr} {p : Lane} {k j : Nat}
    (ok : p.Ready) (hj : j < p.L) (tgt : Targets p.L e.code) (st : p.AtTower k j s)
    (again : ∀ t, j+1 < p.L → p.AtTower k (j+1) t → Cert e cut t (towerTail p.L) tr)
    (done : ∀ t, j+1 = p.L → p.Indexed k t → Cert e cut t (endLoop p.L) tr) :
    Cert e cut s (advance p.L ++ endLoop p.L) tr := by
  have h := sizes ok.shape
  have code : advance p.L =
      [(none,.alu (.add 32) (counter p.L) [.reg (counter p.L),.imm 1]),
       (none,.alu (.setp .lt 32 false) (flagReg p.L) [.reg (counter p.L),.imm p.L]),
       (some (flagReg p.L,true),.bra (towerPC p.L))] := by
    rcases ok.shape with h|h <;> rw [h] <;> rfl
  have value : s.regs (counter p.L) = some j := st.2.2.1
  simp only [code,List.cons_append,List.nil_append]
  clear code
  lowerALU
  rw [show AluOp.apply (.add 32) [j,1] = j+1 by change (j+1)%2^32 = _; rcases ok.shape with a|a <;> omega]
  lowerALU
  by_cases next : j+1 < p.L
  · apply Cert.take
    · simp only [nextReg,atReg]
      simp [AluOp.apply,Cmp.on,Cmp.test]; rcases ok.shape with a|a <;> omega
    rw [tgt.tower]
    apply again _ next
    refine ⟨helper_frame st.1 ?_,?_,?_,?_⟩
    · intro i hi; simp (disch := omega) only [nextReg,peek]
    · simp (disch := omega) only [nextReg,peek]; exact st.2.1
    · simp (disch := omega) only [show Mac.Base.limb.reg p.L = counter p.L by rfl,nextReg,peek,atReg]
    · intro a; simp (disch := omega) only [nextReg,peek]; exact st.2.2.2 a
  · apply Cert.skip
    · simp only [nextReg,atReg]
      simp [AluOp.apply,Cmp.on,Cmp.test]; rcases ok.shape with a|a <;> omega
    apply done _ (by omega)
    apply helper_frame st.1
    intro i hi; simp (disch := omega) only [nextReg,peek]

private theorem one {p : Lane} {s : S} {e : E} {cut tr} {k j : Nat}
    (ok : p.Ready) (hk : k < 6*p.L) (hj : j < p.L) (tgt : Targets p.L e.code)
    (st : p.AtTower k j s)
    (again : ∀ t, j+1 < p.L → p.AtTower k (j+1) t → Cert e cut t (towerTail p.L) tr)
    (done : ∀ t, j+1 = p.L → p.Indexed k t → Cert e cut t (endLoop p.L) tr) :
    Cert e cut s (towerTail p.L) (p.round k j ++ tr) := by
  simp only [towerTail,tower,List.append_assoc]
  refine helper_base ok hk hj st ?_
  intro u low known
  apply mac_tower ok.shape (helper_good ok hk hj) known
  intro v _ same _
  have h := sizes ok.shape
  have keep (i : Nat) (hi : i < temp p.L) := (same i (by omega)).trans (low i hi)
  refine increment ok hj tgt ?_ again done
  refine ⟨helper_frame st.1 ?_,?_,?_,?_⟩
  · exact fun i hi => keep i (by omega)
  · exact (keep _ (by omega)).trans st.2.1
  · exact (keep (counter p.L) (by omega)).trans st.2.2.1
  · exact fun a => (keep _ (by omega)).trans (st.2.2.2 a)

end Helper
open Helper
open Switch (unroll)

theorem helper_towers {p : Lane} {s : S} {e : E} {cut tr} {k j n : Nat}
    (ok : p.Ready) (hk : k < 6*p.L) (tgt : Targets p.L e.code) (len : j+n+1 = p.L)
    (st : p.AtTower k j s)
    (cont : ∀ t, p.Indexed k t → Cert e cut t (endLoop p.L) tr) :
    Cert e cut s (towerTail p.L) (unroll (p.round k) j (n+1) ++ tr) := by
  induction n generalizing j s with
  | zero =>
    rw [unroll,unroll,List.append_nil]
    exact Helper.one ok hk (by omega) tgt st (fun _ a => by omega) (fun t _ h => cont t h)
  | succ n ih =>
    rw [unroll,List.append_assoc]
    exact Helper.one ok hk (by omega) tgt st (fun _ _ h => ih (by omega) h) (fun _ a => by omega)

#print axioms helper_towers
end ExpLUT

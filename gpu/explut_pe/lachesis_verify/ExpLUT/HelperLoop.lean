import ExpLUT.HelperIndex
import ExpLUT.HelperSave
import ExpLUT.HelperWipe
import ExpLUT.HelperTower
import ExpLUT.HelperCopy

/-! The complete outer helper recurrence, with both register widths and the backward edge. -/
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


private def mark (L : Nat) := loadReg L + words L

private theorem indexed {p : Lane} {s t : S} (st : p.Frame s)
    (same : ∀ i < kReg p.L, t.regs i = s.regs i) : p.Frame t := by
  unfold Lane.Frame
  have h : ringReg p.L < kReg p.L := by unfold ringReg kReg; split <;> decide
  simp (disch := unfold kReg at *; split_ifs at * <;> omega) only [same]
  exact st

private theorem stepK {s : S} {e : E} {cut tr} {p : Lane} {k : Nat}
    (ok : p.Ready) (hk : k < 6*p.L) (tgt : Targets p.L e.code) (st : p.Indexed k s)
    (data : p.Loaded (k+1) s)
    (again : ∀ t, k+1 < 6*p.L → p.Indexed (k+1) t → Cert e cut t (outer p.L) tr)
    (done : ∀ t, k+1 = 6*p.L → p.Frame t → p.Loaded (k+1) t → Cert e cut t (finish p.L) tr) :
    Cert e cut s (repeatK p.L ++ finish p.L) tr := by
  have size : kReg p.L+1 < loadReg p.L ∧ loadReg p.L < mark p.L ∧ p.L ≤ 7 := by
    rcases ok.shape with h|h <;> rw [h] <;> decide
  have code : repeatK p.L =
      [(none,.alu (.add 32) (kReg p.L) [.reg (kReg p.L),.imm 1]),
       (none,.alu (.setp .lt 32 false) (mark p.L) [.reg (kReg p.L),.imm (6*p.L)]),
       (none,.alu (.add 16) (kReg p.L+1) [.reg (kReg p.L+1),.imm 1]),
       (some (mark p.L,true),.bra (restart p.L))] := by
    rcases ok.shape with h|h <;> rw [h] <;> rfl
  have a := st.2.1
  have b := st.2.2
  simp only [code,List.cons_append,List.nil_append]
  clear code
  lowerALU
  rw [show AluOp.apply (.add 32) [k,1] = k+1 by change (k+1)%2^32 = _; omega]
  lowerALU
  lowerALU
  rw [show AluOp.apply (.add 16) [k,1] = k+1 by change (k+1)%2^16 = _; omega]
  by_cases next : k+1 < 6*p.L
  · apply Cert.take
    · simp (disch := omega) only [nextReg,peek,atReg]
      simp [AluOp.apply,Cmp.on,Cmp.test]; omega
    rw [tgt.loop]
    apply again _ next
    refine ⟨indexed st.1 ?_,?_,?_⟩
    · intro i hi; simp (disch := omega) only [nextReg,peek]
    · simp (disch := omega) only [nextReg,peek,atReg]
    · simp only [nextReg,atReg]
  · apply Cert.skip
    · simp (disch := omega) only [nextReg,peek,atReg]
      simp [AluOp.apply,Cmp.on,Cmp.test]; omega
    apply done _ (by omega)
    · apply indexed st.1
      intro i hi; simp (disch := omega) only [nextReg,peek]
    · intro i hi
      have lt : loadReg p.L + perm p.L i < mark p.L := Nat.add_lt_add_left (helper_perm hi).1 _
      simp (disch := omega) only [nextReg,peek]; exact data i hi

private theorem one {s : S} {e : E} {cut tr} {p : Lane} {k : Nat}
    (ok : p.Ready) (hk : k < 6*p.L) (tgt : Targets p.L e.code) (st : p.Indexed k s)
    (again : ∀ t, k+1 < 6*p.L → p.Indexed (k+1) t → Cert e cut t (outer p.L) tr)
    (done : ∀ t, k+1 = 6*p.L → p.Frame t → p.Loaded (k+1) t → Cert e cut t (finish p.L) tr) :
    Cert e cut s (outer p.L) (p.iter k ++ tr) := by
  simp only [outer,Lane.iter,List.append_assoc,List.cons_append,List.nil_append]
  refine helper_index ok hk st ?_
  intro a ix setup
  refine helper_columns ok hk tgt setup ?_
  intro b ab filled
  have idx := helper_frame ix ab
  obtain ⟨_,_,_,dep,_,_,_,_,_,_,_,large⟩ := idx.1
  refine helper_save ok hk filled dep (fun h => (large h).2.2) ?_
  intro c bc zero
  refine helper_wipe ok hk tgt (helper_frame idx bc) zero ?_
  intro d tower
  have len : p.L - 1 + 1 = p.L := by rcases ok.shape with h|h <;> omega
  rw [show unroll (p.round k) 0 p.L = unroll (p.round k) 0 (p.L-1+1) by rw [len]]
  refine helper_towers ok hk tgt (by omega) tower ?_
  intro f fixed
  exact helper_copy ok fixed (fun _ a b => stepK ok hk tgt a b again done)

end Helper
open Helper
open Switch (unroll)

theorem helper_loop {p : Lane} {s : S} {e : E} {cut tr} {k n : Nat}
    (ok : p.Ready) (tgt : Targets p.L e.code) (len : k+n+1 = 6*p.L)
    (st : p.Indexed k s)
    (cont : ∀ t, p.Frame t → p.Loaded (6*p.L) t → Cert e cut t (finish p.L) tr) :
    Cert e cut s (outer p.L) (unroll p.iter k (n+1) ++ tr) := by
  induction n generalizing k s with
  | zero =>
    rw [unroll,unroll,List.append_nil]
    exact Helper.one ok (by omega) tgt st (fun _ a => by omega)
      (fun t eq h v => cont t h (eq ▸ v))
  | succ n ih =>
    rw [unroll,List.append_assoc]
    exact Helper.one ok (by omega) tgt st (fun _ _ h => ih (by omega) h) (fun _ a => by omega)

#print axioms helper_loop
end ExpLUT

import ExpLUT.HelperBase

/-! The local result array is reset before every reduction index. The
last clear also initializes the tower counter and the row pointer. -/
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


def preReg (L : Nat) := if L = 4 then 1081 else 1185
def Lane.Wiping (p : Lane) (k i : Nat) (s : S) :=
  p.Indexed k s ∧ s.regs (preReg p.L) = some (p.off+k) ∧ s.regs (zeroReg p.L) = some i

private theorem cvt {x : Nat} (h : x < 126) : AluOp.apply (.cvt 64 32 true) [x] = x := by
  simp [AluOp.apply,toInt,ofInt]; split_ifs <;> omega

private theorem one {p : Lane} {s : S} {e : E} {cut tr} {k i : Nat}
    (ok : p.Ready) (hk : k < 6*p.L) (tgt : Targets p.L e.code) (hi : i < words p.L)
    (st : p.Wiping k i s)
    (again : ∀ t, i+1 < words p.L → p.Wiping k (i+1) t → Cert e cut t (wipeTail p.L) tr)
    (done : ∀ t, i+1 = words p.L → p.AtTower k 0 t → Cert e cut t (towerTail p.L) tr) :
    Cert e cut s (wipeTail p.L) (Switch.clearAt i ++ tr) := by
  obtain ⟨fixed,a,c⟩ := st
  obtain ⟨lt,_,_,_,lt'⟩ := helper_sizes ok hk
  have bound : p.off+k < 126 := by unfold Lane.off; omega
  have dep := fixed.1.2.2.2.1
  obtain ⟨_,_,_,_,_,_,_,_,_,_,small,large⟩ := fixed.1
  simp only [wipeTail,Switch.clearAt,List.cons_append,List.nil_append]
  rcases ok.shape with h|h
  · have r := small h
    rw [h] at hi a c
    change i < 128 at hi
    change s.regs 1081 = _ at a
    change s.regs 1076 = _ at c
    have block : wipe p.L = wipe4 := by rw [h]; rfl
    simp only [block,wipe4,List.cons_append,List.nil_append]
    iterate 5 lowerALU
    apply Cert.localPair 0 0
    · simp (disch := omega) only [TState.val,nextReg,peek,atReg]
      simp [AluOp.apply,Nat.shiftLeft_eq,depot,Switch.depot,ofInt]; omega
    · simp only [TState.val,nextReg,atReg]; rfl
    · simp only [TState.val,nextReg,atReg]; rfl
    lowerALU
    rw [show AluOp.apply (.add 64) [i,1] = i+1 by change (i+1)%2^64 = _; omega]
    lowerALU
    by_cases more : i+1 < 128
    · apply Cert.take
      · simp only [nextReg,atReg]; simp [AluOp.apply,Cmp.on,Cmp.test]; omega
      have jump := tgt.wipe
      have jumpAux : e.code.drop 1449 = wipeTail p.L := by rw [← jump]; congr 1; rw [h]; rfl
      rw [jumpAux]
      apply again _ (by rw [h]; exact more)
      refine ⟨helper_frame fixed ?_,?_,?_⟩
      · intro z hz; simp (disch := omega) only [nextReg,peek]
      · rw [h]
        simp (disch := omega) only [preReg,ite_true,nextReg,peek]
        exact a
      · rw [h]; simp (disch := omega) only [zeroReg,ite_true,nextReg,peek,atReg]
    · apply Cert.skip
      · simp only [nextReg,atReg]; simp [AluOp.apply,Cmp.on,Cmp.test]; omega
      lowerALU
      rw [cvt bound]
      apply done _ (by rw [h]; change i+1 = 128; omega)
      refine ⟨helper_frame fixed ?_,?_,?_,?_⟩
      · intro z hz; simp (disch := omega) only [nextReg,peek]
      · rw [h]; simp (disch := omega) only [laneReg,ite_true,nextReg,atReg]
      · rw [h]; simp (disch := omega) only [Mac.Base.reg,ite_true,nextReg,peek,atReg]; rfl
      · intro _; simp (disch := omega) only [nextReg,peek,atReg]; rfl
  · have r := (large h).1
    rw [h] at hi a c
    change i < 224 at hi
    change s.regs 1185 = _ at a
    change s.regs 1175 = _ at c
    have block : wipe p.L = wipe7 := by rw [h]; rfl
    simp only [block,wipe7,List.cons_append,List.nil_append]
    iterate 3 lowerALU
    apply Cert.localPair 0 0
    · simp (disch := omega) only [TState.val,nextReg,peek,atReg]
      simp [AluOp.apply,Nat.shiftLeft_eq,depot,Switch.depot,ofInt]; omega
    · simp only [TState.val,nextReg,atReg]; rfl
    · simp only [TState.val,nextReg,atReg]; rfl
    lowerALU
    rw [show AluOp.apply (.add 64) [i,1] = i+1 by change (i+1)%2^64 = _; omega]
    lowerALU
    by_cases more : i+1 < 224
    · apply Cert.take
      · simp only [nextReg,atReg]; simp [AluOp.apply,Cmp.on,Cmp.test]; omega
      have jump := tgt.wipe
      have jumpAux : e.code.drop 1745 = wipeTail p.L := by rw [← jump]; congr 1; rw [h]; rfl
      rw [jumpAux]
      apply again _ (by rw [h]; exact more)
      refine ⟨helper_frame fixed ?_,?_,?_⟩
      · intro z hz; simp (disch := omega) only [nextReg,peek]
      · rw [h]
        simp (disch := omega) only [preReg,ite_false,show ¬(7:Nat) = 4 by decide,nextReg,peek]
        exact a
      · rw [h]; simp (disch := omega) only [zeroReg,ite_false,show ¬(7:Nat) = 4 by decide,nextReg,peek,atReg]
    · apply Cert.skip
      · simp only [nextReg,atReg]; simp [AluOp.apply,Cmp.on,Cmp.test]; omega
      apply done _ (by rw [h]; change i+1 = 224; omega)
      refine ⟨helper_frame fixed ?_,?_,?_,?_⟩
      · intro z hz; simp (disch := omega) only [nextReg,peek]
      · rw [h]; simp (disch := omega) only [laneReg,ite_false,show ¬(7:Nat) = 4 by decide,nextReg,peek]; exact a
      · rw [h]; simp (disch := omega) only [Mac.Base.reg,ite_false,show ¬(7:Nat) = 4 by decide,nextReg,peek,atReg]; rfl
      · intro eq; omega

private theorem all {p : Lane} {s : S} {e : E} {cut tr} {k i n : Nat}
    (ok : p.Ready) (hk : k < 6*p.L) (tgt : Targets p.L e.code) (len : i+n+1 = words p.L)
    (st : p.Wiping k i s)
    (cont : ∀ t, p.AtTower k 0 t → Cert e cut t (towerTail p.L) tr) :
    Cert e cut s (wipeTail p.L) (unroll Switch.clearAt i (n+1) ++ tr) := by
  induction n generalizing i s with
  | zero =>
    rw [unroll,unroll,List.append_nil]
    exact one ok hk tgt (by omega) st (fun _ a => by omega) (fun t _ h => cont t h)
  | succ n ih =>
    rw [unroll,List.append_assoc]
    exact one ok hk tgt (by omega) st (fun _ _ h => ih (by omega) h) (fun _ a => by omega)

end Helper
open Helper
open Switch (unroll)

theorem helper_wipe {p : Lane} {s : S} {e : E} {cut tr} {k : Nat}
    (ok : p.Ready) (hk : k < 6*p.L) (tgt : Targets p.L e.code) (fixed : p.Indexed k s)
    (zero : s.regs (zeroReg p.L) = some 0)
    (cont : ∀ t, p.AtTower k 0 t → Cert e cut t (towerTail p.L) tr) :
    Cert e cut s (afterSave p.L) (unroll Switch.clearAt 0 (Helper.words p.L) ++ tr) := by
  obtain ⟨lt,_,_,_,lt'⟩ := helper_sizes ok hk
  have bound : p.off+k < 126 := by unfold Lane.off; omega
  obtain ⟨_,_,_,_,_,_,_,_,x,_,_,_⟩ := fixed.1
  have y := fixed.2.1
  have add : AluOp.apply (.add 32) [p.off,k] = p.off+k := by change (p.off+k)%2^32 = _; omega
  have next {u} (st : p.Wiping k 0 u) :
      Cert e cut u (wipeTail p.L) (unroll Switch.clearAt 0 (Helper.words p.L) ++ tr) := by
    have pos : 0 < Helper.words p.L := by unfold Helper.words Switch.words; rcases ok.shape with a|a <;> omega
    rw [show Helper.words p.L = (Helper.words p.L - 1)+1 by omega]
    exact Helper.all ok hk tgt (by omega) st cont
  rw [afterSave]
  rcases ok.shape with h|h
  · rw [h] at x y zero
    simp [kReg,zeroReg] at x y zero
    rw [show Helper.before p.L = before4 by rw [h]; rfl]
    simp only [before4,List.cons_append,List.nil_append]
    lowerALU
    rw [add]
    apply next
    refine ⟨helper_frame fixed ?_,?_,?_⟩
    · intro i hi; simp (disch := omega) only [nextReg,peek]
    · rw [h]; rfl
    · rw [h]; simp [TState.adv,TState.set,zeroReg,zero]
  · rw [h] at x y zero
    simp [kReg,zeroReg] at x y zero
    rw [show Helper.before p.L = before7 by rw [h]; rfl]
    simp only [before7,List.cons_append,List.nil_append]
    lowerALU
    rw [add]
    lowerALU
    rw [Helper.cvt bound]
    apply next
    refine ⟨helper_frame fixed ?_,?_,?_⟩
    · intro i hi; simp (disch := omega) only [nextReg,peek]
    · rw [h]; rfl
    · rw [h]; simp [TState.adv,TState.set,zeroReg,zero]

#print axioms helper_wipe
end ExpLUT

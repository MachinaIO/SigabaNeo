import ExpLUT.ProjectCode

/-! The first and remaining weighted compact loads in one coefficient column. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Projection
open MulStage (MulUpdate)
open Mac (Row)
open Switch (Tower unroll Gives words bytes depot)

private theorem peek {s : S} {d x y : Nat} (ne : y ≠ d) :
    (s.set d x).regs y = s.regs y := by simp [TState.set,ne]
private theorem nextReg (s : S) (d : Nat) : s.adv.regs d = s.regs d := rfl
private theorem atReg (s : S) (d x : Nat) : (s.set d x).regs d = some x := by simp [TState.set]


end Projection
open Projection

theorem projection_frame {p : Column} {s t : S} (st : p.Fixed s)
    (low : ∀ i : Nat, i < 142 → i ≠ 135 → t.regs i = s.regs i) : p.Fixed t := by
  obtain ⟨work,q,x,w,a,b⟩ := st
  refine ⟨stage_frame work (fun z hz => low z (by omega) (by omega)),?_,?_,?_,?_,?_⟩
  all_goals rw [low _ (by decide) (by decide)]; assumption

theorem projection_low {p : Column} {s t : S} {i : Nat} (st : p.Low s i)
    (low : ∀ z : Nat, z < 144 → t.regs z = s.regs z) : p.Low t i :=
  ⟨⟨projection_frame st.1.1 (fun z hz _ => low z (by omega)),
    (low _ (by decide)).trans st.1.2⟩,(low _ (by decide)).trans st.2.1,
    (low _ (by decide)).trans st.2.2⟩

namespace Projection
variable {p : Column} {s : S} {e : E} {cut tail tr} {i j n : Nat}

def Partial (p : Column) (s : S) (i j : Nat) := p.Low s i ∧
  (∀ z < j, s.regs (qreg z) = some (p.modulus z)) ∧
  ∀ z < j, s.regs (vr 0 z) = some (p.value i 0 z)

private theorem initial (ok : p.Good) (hi : i<16) (st : p.At s i)
    (cont : ∀ t, Partial p t i 1 → Cert e cut t tail tr) :
    Cert e cut s (first ++ tail) ([p.scalar i 0] ++ tr) := by
  have index := st.2
  obtain ⟨_,q,ptr,_,w,pre⟩ := st.1
  have room := ok.src
  unfold B at room
  simp only [first,lead,read,Column.scalar,load,List.cons_append,List.nil_append]
  lowerALU
  rw [show AluOp.apply (.mulWide 32 true) [i,8] = 8*i by
    change ofInt 64 (toInt 32 i*8) = _; unfold ofInt toInt; split <;> omega]
  lowerALU
  rw [show AluOp.apply (.add 64) [p.poly,8*i] = p.poly+8*i by change (p.poly+8*i)%2^64 = _; omega]
  apply Cert.load
  · simp [TState.val,nextReg,atReg,ofInt]; omega
  refine Switch.mulBlock (X := p.raw 0 i) (W := p.scaleBy 0) (U := p.weightPre 0) (Q := p.modulus 0)
    (by decide) (by decide) (by decide) (by decide) ?_ ?_ ?_ ?_ (rest := tr) ?_
  · simp only [nextReg,atReg]
  · simp (disch := omega) only [nextReg,peek,w]
  · simp (disch := omega) only [nextReg,peek,pre]
  · simp (disch := omega) only [nextReg,peek,q]
  intro t _ keep value
  have low (z : Nat) (hz : z<142) : t.regs z = s.regs z := by
    rw [keep _ (by omega)]; simp (disch := omega) only [nextReg,peek]
  refine cont _ ⟨⟨⟨projection_frame st.1 (fun z hz _ => low z hz),
    (low _ (by decide)).trans index⟩,?_,?_⟩,?_,?_⟩
  · rw [keep _ (by decide)]; simp (disch := omega) only [nextReg,peek,atReg]
  · rw [keep _ (by decide)]; simp (disch := omega) only [nextReg,peek,atReg]
  · intro z hz; rw [show z=0 by omega]; exact (low 111 (by decide)).trans q
  · intro z hz
    have sm := (ok.q 0 (by decide)).2
    rw [Column.weightPre,shoup_eq (ok.x _ (by decide) i hi) (ok.wt _ (by decide)) (by unfold B; omega)] at value
    rw [show z=0 by omega]; exact value

private theorem next (ok : p.Good) (hi : i<16) (hj : 0<j) (lt : j<8) (st : Partial p s i j)
    (cont : ∀ t, Partial p t i (j+1) → Cert e cut t tail tr) :
    Cert e cut s (scale j ++ tail) (p.readAt i j ++ tr) := by
  have ptr := st.1.2.2
  have factors := st.1.1.1.2.2.2.1
  have ring := st.1.1.1.1.1.1.2.1
  have shape := ok.shape
  change s.regs (MulTail.root p.L) = some p.ring at ring
  rw [shape] at ring
  change s.regs 19 = _ at ring
  have room := ok.src
  have table := ok.ready.table
  have factorSize : p.factors+128 ≤ B := by unfold Column.factors; omega
  unfold B at room table factorSize
  simp only [scale,read,Column.readAt,Column.scalar,load,List.cons_append,List.nil_append]
  apply Cert.load
  · simp [TState.val,factors,ofInt]; omega
  apply Cert.load
  · simp (disch := omega) only [TState.val,nextReg,peek,ring]; simp [ofInt]; omega
  apply Cert.load
  · simp (disch := omega) only [TState.val,nextReg,peek,factors]; simp [ofInt]; omega
  apply Cert.load
  · simp (disch := omega) only [TState.val,nextReg,peek,ptr]; simp [ofInt]; omega
  refine Switch.mulBlock (X := p.raw j i) (W := p.scaleBy j) (U := p.weightPre j) (Q := p.modulus j)
    (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ (rest := tr) ?_
  · simp only [nextReg,atReg]
  all_goals try simp (disch := omega) only [nextReg,peek,atReg]
  intro t _ keep value
  have low (z : Nat) (hz : z < 141+11*j) : t.regs z = s.regs z := by
    rw [keep _ (by omega)]; simp (disch := omega) only [nextReg,peek]
  refine cont _ ⟨projection_low st.1 (fun z hz => low z (by omega)),?_,?_⟩
  · intro z hz
    by_cases eq : z=j
    · subst z
      rw [show qreg j = 141+11*j+1 by unfold qreg; split <;> omega,keep _ (by omega)]
      simp (disch := omega) only [nextReg,peek,atReg]
    · exact (low _ (by unfold qreg; split <;> omega)).trans (st.2.1 z (by omega))
  · intro z hz
    by_cases eq : z=j
    · subst z
      have sm := (ok.q j lt).2
      rw [Column.weightPre,shoup_eq (ok.x j lt i hi) (ok.wt j lt) (by unfold B; omega)] at value
      rw [show vr 0 j = 141+11*j+4+6 by simp [vr]; omega]
      exact value
    · exact (low _ (by simp [vr]; omega)).trans (st.2.2 z (by omega))

open Switch (unroll)
private theorem many (ok : p.Good) (hi : i<16) (hj : 0<j) (len : j+n=8) (st : Partial p s i j)
    (cont : ∀ t, p.State t i 0 → Cert e cut t tail tr) :
    Cert e cut s (unroll scale j n ++ tail) (unroll (p.readAt i) j n ++ tr) := by
  induction n generalizing s j with
  | zero => rw [Nat.add_zero] at len; subst j; exact cont _ st
  | succ n ih =>
    rw [unroll,unroll,List.append_assoc,List.append_assoc]
    exact next ok hi hj (by omega) st (fun _ h => ih (by omega) (by omega) h)

end Projection

theorem projection_weigh {p : Column} {s : S} {e : E} {cut tail tr} {i : Nat}
    (ok : p.Good) (hi : i<16) (st : p.At s i)
    (cont : ∀ t, p.State t i 0 → Cert e cut t tail tr) :
    Cert e cut s (weigh ++ tail) (p.scales i ++ tr) := by
  rw [weigh,Column.scales,List.append_assoc,List.append_assoc]
  exact Projection.initial ok hi st (fun _ h => Projection.many (n := 7) ok hi (by decide) rfl h cont)

#print axioms projection_frame
#print axioms projection_low
#print axioms projection_weigh
end ExpLUT

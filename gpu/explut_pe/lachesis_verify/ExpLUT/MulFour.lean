import ExpLUT.MulWork

/-! The four-limb unrolled pointwise body reads its left operand in reverse order and updates all 64 accumulator registers in place. -/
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


variable {s : S} {p : MulUpdate} {e : E} {cut tail tr} {i n j : Nat}

private theorem loads (len : i+n=64) (base : s.regs 10 = some depot)
    (cont : ∀ t : S, (∀ z : Nat, z < 1515+i → t.regs z = s.regs z) →
      (∀ z, i ≤ z → z < 64 → t.regs (1515+z) = some (p.spectrum (63-z))) → Cert e cut t tail tr) :
    Cert e cut s (unroll grab i n ++ tail) (unroll p.grab i n ++ tr) := by
  induction n generalizing s i with
  | zero => exact cont _ (fun _ _ => rfl) (by intro z lo hi; omega)
  | succ n ih =>
    rw [unroll,unroll]
    simp only [grab,MulUpdate.grab,gather,List.cons_append,List.nil_append]
    apply Cert.load
    · simp [TState.val,base,depot,ofInt]; omega
    refine ih (i := i+1) (by omega) ?_ ?_
    · simp (disch := omega) only [nextReg,peek,base]
    intro t keep all
    apply cont
    · intro z hz; rw [keep _ (by omega)]; simp (disch := omega) only [nextReg,peek]
    · intro z hz hz'
      by_cases same : z=i
      · subst z; rw [keep _ (by omega)]; simp only [nextReg,atReg]
      exact all z (by omega) hz'

def State4 (p : MulUpdate) (s : S) (j : Nat) :=
  p.Fixed s ∧ (0 < j → s.regs 111 = some (p.q 0)) ∧ s.regs 1582 = some p.digits ∧
  (∀ i : Nat, i < 64 → s.regs (1578-i) = some (p.spectrum i)) ∧
  ∀ i : Nat, i < 64 → s.regs (42+i) = some (if i < 16*j then p.next.input i else p.input i)

private theorem address4 (ok : p.Good) (h4 : p.L=4) (start : p.Start s)
    (loaded : ∀ z : Nat, z < 64 → s.regs (1515+z) = some (p.spectrum (63-z)))
    (cont : ∀ t, State4 p t 0 → Cert e cut t tail tr) :
    Cert e cut s (row4 ++ tail) tr := by
  have digit := start.1.1.1.digit
  have scratch := start.1.1.1.work
  have k := start.1.2.2.2.2.1
  rw [h4] at digit scratch k
  change s.regs 110 = _ at digit
  change s.regs 13 = _ at scratch
  change s.regs 112 = _ at k
  have less := ok.k
  have room := stage_digits ok
  rw [h4] at less room
  have shift : AluOp.apply (.mulWide 32 true) [p.k,1024] = p.k*1024 := by
    change ofInt 64 (toInt 32 p.k * 1024) = _; unfold ofInt toInt; split <;> omega
  have eq : add (add p.scratch (lo p.digit 24576)) (p.k*1024) = p.digits := by
    unfold MulUpdate.digits at room ⊢
    rw [h4] at room ⊢
    change ( (p.scratch + p.digit*24576%B)%B+p.k*1024)%B = p.scratch+(p.digit*24+p.k)*1024
    simp only [Nat.add_mod_mod,Nat.mod_add_mod]
    unfold bytes at room
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  simp only [row4,List.cons_append,List.nil_append]
  iterate 3 lowerALU
  rw [shift]
  lowerALU
  refine cont _ ⟨stage_fixed start.1 ?_,fun a => by omega,?_,?_,?_⟩
  · intro z hz _ _; simp (disch := omega) only [nextReg,peek]
  · simp only [nextReg,atReg]; exact congrArg some eq
  · intro z hz
    simp (disch := omega) only [nextReg,peek]
    have a := loaded (63-z) (by omega)
    rw [show 1515+(63-z) = 1578-z by omega,show 63-(63-z) = z by omega] at a
    exact a
  · intro z hz
    simp (disch := omega) only [nextReg,peek,ite_eq_right (by omega : ¬z<16*0)]
    exact start.2 h4 z hz

private theorem one (ok : p.Good) (h4 : p.L=4) (hj : j < 4) (st : State4 p s j)
    (cont : ∀ t : S, State4 p t (j+1) → Cert e cut t tail tr) :
    Cert e cut s (Point.tower4 j ++ tail) (p.point4 j ++ tr) := by
  have live : Point.Live s p.data4 (p.line j) j 0 := by
    have ring := st.1.1.2.1
    rw [h4] at ring
    refine ⟨⟨ring,st.2.2.1⟩,?_,?_⟩
    · intro a ha
      have x := st.2.2.2.1 (16*j+a) (by omega)
      rw [MulUpdate.spectrum,ite_eq_left (by omega),show (16*j+a)/16=j by omega,
        show (16*j+a)%16=a by omega] at x
      exact x
    · intro a ha
      have x := st.2.2.2.2 (16*j+a) (by omega)
      rw [ite_eq_right (by omega),MulTail.Lane.input,ite_eq_left (by omega),
        show (16*j+a)/16=j by omega,show (16*j+a)%16=a by omega,← Nat.add_assoc] at x
      rw [ite_eq_right (by omega)]
      exact x
  apply point_four hj (stage_line ok (by omega)) live
  intro t keep next table
  have q : (Point.layout4 j).q = 111 ∨ 1583 < (Point.layout4 j).q := by
    interval_cases j <;> simp [Point.layout4]
  refine cont _ ⟨stage_fixed st.1 ?_,?_,?_,?_,?_⟩
  · intro z hz valid ne; exact keep z (by omega) (by omega) (by omega)
  · intro _
    by_cases zero : j=0
    · subst j; exact table.2.2
    have ne : 111 ≠ (Point.layout4 j).q := by interval_cases j <;> first | omega | decide
    exact (keep 111 (by decide) ne (by omega)).trans (st.2.1 (by omega))
  · exact (keep _ (by decide) (by omega) (by omega)).trans st.2.2.1
  · intro z hz; exact (keep _ (by omega) (by omega) (by omega)).trans (st.2.2.2.1 z hz)
  · intro z hz
    by_cases inside : 16*j ≤ z ∧ z < 16*(j+1)
    · have w := next.2.2 (z-16*j) (by omega)
      rw [Point.acc,show 42+16*j+(z-16*j) = 42+z by omega,ite_eq_left (by omega)] at w
      rw [ite_eq_left inside.2,MulTail.Lane.input,ite_eq_left (by change z<16*p.L; omega),
        show z/16 = j by omega,show z%16 = z-16*j by omega]
      exact w
    rw [keep _ (by omega) (by omega) (by omega),st.2.2.2.2 z hz]
    split_ifs <;> first | omega | rfl

private theorem many (ok : p.Good) (h4 : p.L=4) (len : j+n = 4) (st : State4 p s j)
    (cont : ∀ t : S, State4 p t 4 → Cert e cut t tail tr) :
    Cert e cut s (unroll Point.tower4 j n ++ tail) (unroll p.point4 j n ++ tr) := by
  induction n generalizing s j with
  | zero => rw [Nat.add_zero] at len; subst j; exact cont _ st
  | succ n ih =>
    rw [unroll,unroll,List.append_assoc,List.append_assoc]
    exact one ok h4 (by omega) st (fun _ h => ih (by omega) h)

end MulStage
open MulStage

theorem stage_four {s : S} {p : MulUpdate} {e : E} {cut tail tr}
    (ok : p.Good) (h4 : p.L=4) (start : p.Start s)
    (cont : ∀ t, p.End t → Cert e cut t tail tr) :
    Cert e cut s (MulStage.small ++ tail) (p.small ++ tr) := by
  simp only [MulStage.small,MulUpdate.small,List.append_assoc]
  apply MulStage.loads rfl start.1.2.1
  intro t keep loaded
  apply MulStage.address4 ok h4 (stage_frame start (fun i hi => keep i (by omega)))
    (fun z hz => loaded _ (by omega) hz)
  refine fun _ st => MulStage.many ok h4 rfl st ?_
  intro u result
  refine cont _ ⟨result.1,fun _ => result.2.1 (by decide),?_⟩
  intro _ i hi
  rw [result.2.2.2.2 i hi,ite_eq_left (by omega)]

#print axioms stage_four
end ExpLUT

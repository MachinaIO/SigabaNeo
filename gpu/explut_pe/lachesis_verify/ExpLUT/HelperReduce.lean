import ExpLUT.HelperPending

/-! Modulo reduction of the online sums and high-half zeroing in reverse register order. -/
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


def Lane.Written (p : Lane) (i : Nat) (s : S) :=
  s.regs (destReg p.L) = some (p.dst+p.offset) ∧
  ∀ a < i, s.regs (loadReg p.L+perm p.L a) = some (p.output a)

def Lane.Reduce (p : Lane) (n : Nat) (s : S) :=
  s.regs (destReg p.L) = some (p.dst+p.offset) ∧
  (∀ a < 16*p.L, p.Pending (a/16) (a%16) s) ∧
  ∀ a < 16*p.L, n ≤ a → s.regs (loadReg p.L+a) = some (p.output a)

private theorem reduced {p : Lane} {a : Nat}
    (ok : p.Ready) (onl : p.online) (ha : a < 16*p.L) :
    AluOp.apply (.sub 64) [p.sum (a/16) (a%16),p.adjust (a/16) (a%16)] = p.output a := by
  have hj : a/16 < p.L := by omega
  have q := ok.modulus _ hj
  have old := ok.old onl _ hj (a%16) (by omega)
  have tot := helper_total ok (6*p.L) hj (a%16)
  rw [Lane.output,ite_eq_left ⟨ha,onl⟩]
  change _ = p.sum (a/16) (a%16) % p.q (a/16)
  have small : p.sum (a/16) (a%16) < 2*p.q (a/16) := by unfold Lane.sum; omega
  unfold Lane.adjust
  split
  next h => rw [Nat.mod_eq_of_lt h]; simp [AluOp.apply,ofInt]; omega
  next h =>
    rw [Nat.mod_eq_sub_mod (by omega : p.q (a/16) ≤ p.sum (a/16) (a%16)),
      Nat.mod_eq_of_lt (by omega : p.sum (a/16) (a%16)-p.q (a/16) < p.q (a/16))]
    simp [AluOp.apply,ofInt]; omega

private theorem reverseLow {p : Lane} {s : S} {e : E} {tail cut tr} {i n}
    (ok : p.Ready) (onl : p.online) (len : i+n = 16*p.L) (st : p.Reduce n s)
    (cont : ∀ t, p.Written (16*p.L) t → Cert e cut t tail tr) :
    Cert e cut s (unroll (reduceSum p.L) i n ++ tail) tr := by
  have size : loadReg p.L+words p.L ≤ destReg p.L ∧ words p.L = 32*p.L := by
    rcases ok.shape with h|h <;> rw [h] <;> decide
  induction n generalizing i s with
  | zero =>
    apply cont
    refine ⟨st.1,?_⟩
    intro a ha
    rw [perm,ite_eq_left ha]
    exact st.2.2 a ha (by omega)
  | succ n ih =>
    have ha : n < 16*p.L := by omega
    have plus := (st.2.1 _ ha).1
    have sub := (st.2.1 _ ha).2
    unfold subtract at sub
    rw [unroll]
    simp only [reduceSum,show 16*p.L-1-i=n by omega,List.cons_append,List.nil_append]
    lowerALU
    rw [reduced ok onl ha]
    refine ih (by omega) ⟨?_,?_,?_⟩
    · simp (disch := omega) only [nextReg,peek]; exact st.1
    · intro a h
      have gt : destReg p.L < plusReg p.L (a/16) (a%16) := by unfold plusReg; omega
      have gt' : destReg p.L < subtract p.L (a/16) (a%16) := by unfold subtract; omega
      unfold Lane.Pending
      simp (disch := omega) only [nextReg,peek]
      exact st.2.1 a h
    · intro a h le
      by_cases eq : a = n
      · subst a; simp only [nextReg,atReg]
      · simp (disch := omega) only [nextReg,peek]; exact st.2.2 a h (by omega)

private theorem highZero {p : Lane} {s : S} {e : E} {tail cut tr} {i n}
    (ok : p.Ready) (len : i+n = 16*p.L) (st : p.Written (16*p.L+i) s)
    (cont : ∀ t, p.Written (words p.L) t → Cert e cut t tail tr) :
    Cert e cut s (unroll (wipeSum p.L) i n ++ tail) tr := by
  have size : loadReg p.L+words p.L ≤ destReg p.L ∧ words p.L = 32*p.L := by
    rcases ok.shape with h|h <;> rw [h] <;> decide
  have zero (a) (ha : 16*p.L ≤ a) : p.output a = 0 := by
    simp [Lane.output,Lane.word,Nat.not_lt.mpr ha]
  induction n generalizing i s with
  | zero =>
    apply cont
    rw [show words p.L = 16*p.L+i by omega]
    exact st
  | succ n ih =>
    have addr (b) (h : 16*p.L ≤ b) : perm p.L b = words p.L-1-(b-16*p.L) := by
      rw [perm,ite_eq_right (by omega)]
    rw [unroll]
    simp only [wipeSum,List.cons_append,List.nil_append]
    apply Cert.alu [0]
    · split
      · rfl
      next h =>
        have prev := st.2 (16*p.L) (by omega)
        rw [zero _ (by omega),addr _ (by omega),show loadReg p.L+(words p.L-1-(16*p.L-16*p.L)) =
          loadReg p.L+words p.L-1 by omega] at prev
        simp [TState.val,prev]
    · rfl
    · rfl
    refine ih (by omega) ⟨?_,?_⟩
    · simp (disch := omega) only [nextReg,peek]; exact st.1
    · intro a h
      by_cases old : a < 16*p.L+i
      · have ne : loadReg p.L+perm p.L a ≠ loadReg p.L+words p.L-1-i := by
          unfold perm; split <;> omega
        simp only [nextReg,peek ne]; exact st.2 a old
      · rw [zero _ (by omega),addr _ (by omega),
          show loadReg p.L+(words p.L-1-(a-16*p.L)) = loadReg p.L+words p.L-1-i by omega]
        rw [nextReg,atReg]; rfl

end Helper
open Helper

theorem helper_online {p : Lane} {s : S} {e : E} {tail cut tr}
    (ok : p.Ready) (onl : p.online) (st : p.EndRegs s)
    (cont : ∀ t, p.Written (Helper.words p.L) t → Cert e cut t tail tr) :
    Cert e cut s (online p.L ++ tail) (p.extra ++ tr) := by
  simp only [online,List.append_assoc]
  refine helper_tests ok onl st ?_
  intro t tested
  refine Helper.reverseLow ok onl (by omega) ⟨tested.1.1,?_,fun _ h l => by omega⟩ ?_
  · intro a ha; apply tested.2.2 <;> omega
  · intro u low
    exact Helper.highZero ok (by omega) low cont

#print axioms helper_online
end ExpLUT

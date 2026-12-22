import ExpLUT.HelperEmit
import ExpLUT.HelperLane

/-! Coalesced residue additions for each regular column, and the last
two interleaved columns of the production schedule. -/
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


def Lane.Setup (p : Lane) (k : Nat) (s : S) :=
  let c := countReg p.L
  s.regs (ringReg p.L) = some p.ring ∧
  s.regs (c-4) = some (p.fromMatrix k) ∧ s.regs (c-3) = some (p.q (p.limb k)) ∧
  s.regs (c-2) = some (AluOp.apply (.shr 64 false) [p.q (p.limb k),1]) ∧
  s.regs c = some (p.n k + 1) ∧ s.regs (c+1) = some 0

def Lane.Parts (p : Lane) (k i d : Nat) (last : Bool) (s : S) :=
  s.regs (d+13) = some (ofInt 64 (p.bal k i)) ∧
  (∀ j < p.L, s.regs (d+modReg last j) = some (if p.bal k i < 0 then p.q j else 0))

private theorem centerEq {x q : Nat} (hx : x < q) (hq : q < 2^31) :
    AluOp.apply (.sub 64) [x,AluOp.apply .selp [q,0,
      AluOp.apply (.setp .gt 64 true) [x,AluOp.apply (.shr 64 false) [q,1]]]] =
      ofInt 64 (centered x q) := by
  simp [AluOp.apply,Nat.shiftRight_eq_div_pow,Cmp.on,Cmp.test,toInt,ofInt,centered]
  split_ifs <;> omega


end Helper
open Helper

theorem helper_word {p : Lane} {k i j : Nat} (ok : p.Ready) (hk : k < 6*p.L)
    (hi : i < 16) (hj : j < p.L) :
    AluOp.apply (.add 64) [if p.bal k i < 0 then p.q j else 0,ofInt 64 (p.bal k i)] = p.digit k j i := by
  have range : -512 ≤ p.bal k i ∧ p.bal k i ≤ 512 :=
    digit_pick_bound (helper_small ok hk hi) (p.n k)
  have modulus := ok.modulus j hj
  unfold Lane.digit
  by_cases neg : p.bal k i < 0
  · rw [← Int.add_emod_right,Int.emod_eq_of_lt (by omega) (by omega),ite_eq_left neg]
    simp only [AluOp.apply,ofInt]
    omega
  · rw [Int.emod_eq_of_lt (by omega) (by omega),ite_eq_right neg]
    simp only [AluOp.apply,ofInt]
    omega

theorem helper_center {s : S} {e : E} {tail tr cut} {p : Lane} {k r i : Nat}
    (ok : p.Ready) (hk : k < 6*p.L) (hi : i < 16) (big : countReg p.L < r)
    (st : p.Setup k s)
    (cont : ∀ t : S, (∀ x < r, t.regs x = s.regs x) →
      t.regs (r+3) = some (ofInt 64 (p.input k i)) → Cert e cut t tail tr) :
    Cert e cut s (Helper.center p.L r i ++ tail) (p.sourceAt k i :: tr) := by
  obtain ⟨_,src,q,half,_,_⟩ := st
  have room := ok.mat _ hk
  unfold B at room
  simp only [Helper.center,Lane.sourceAt,List.cons_append,List.nil_append]
  apply Cert.load
  · simp [TState.val,src,ofInt]
    omega
  iterate 3 lowerALU
  refine cont _ ?_ ?_
  · intro x hx; simp (disch := omega) only [nextReg,peek]
  · simp only [nextReg,atReg]
    exact congrArg some (Helper.centerEq (ok.canonical k hk i hi)
      (ok.modulus _ (helper_sizes ok hk).2.2.1).2)

theorem helper_adds {s : S} {e : E} {tail tr cut} {p : Lane} {k i d : Nat}
    (ok : p.Ready) (hk : k < 6*p.L) (hi : i < 16) (parts : p.Parts k i d false s)
    (cont : ∀ t : S, (∀ x < d, t.regs x = s.regs x) →
      (∀ j < p.L, t.regs (result p.L d j false) = some (p.digit k j i)) → Cert e cut t tail tr) :
    Cert e cut s (adds p.L d ++ tail) tr := by
  obtain ⟨word,moduli⟩ := parts
  have val (j : Nat) := helper_word (j := j) ok hk hi
  rcases ok.shape with h|h
  · rw [h] at val moduli cont ⊢
    have m0 := moduli 0 (by decide)
    have m1 := moduli 1 (by decide)
    have m2 := moduli 2 (by decide)
    have m3 := moduli 3 (by decide)
    clear moduli
    simp [modReg] at m0 m1 m2 m3
    simp [Helper.adds,Helper.order,Helper.plus,result,position,modReg]
    iterate 4 lowerALU
    refine cont _ ?_ ?_
    · intro x hx; simp (disch := omega) only [nextReg,peek]
    intro j hj
    have js : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 := by omega
    rcases js with rfl|rfl|rfl|rfl
    all_goals (simp [result,position]; simp (disch := omega) only [nextReg,peek,atReg])
    · exact congrArg some (val 0 (by decide))
    · exact congrArg some (val 1 (by decide))
    · exact congrArg some (val 2 (by decide))
    · exact congrArg some (val 3 (by decide))
  · rw [h] at val moduli cont ⊢
    have m0 := moduli 0 (by decide)
    have m1 := moduli 1 (by decide)
    have m2 := moduli 2 (by decide)
    have m3 := moduli 3 (by decide)
    have m4 := moduli 4 (by decide)
    have m5 := moduli 5 (by decide)
    have m6 := moduli 6 (by decide)
    clear moduli
    simp [modReg] at m0 m1 m2 m3 m4 m5 m6
    simp [Helper.adds,Helper.order,Helper.plus,result,position,modReg]
    iterate 7 lowerALU
    refine cont _ ?_ ?_
    · intro x hx; simp (disch := omega) only [nextReg,peek]
    intro j hj
    have js : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by omega
    rcases js with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    all_goals (simp [result,position]; simp (disch := omega) only [nextReg,peek,atReg])
    · exact congrArg some (val 0 (by decide))
    · exact congrArg some (val 1 (by decide))
    · exact congrArg some (val 2 (by decide))
    · exact congrArg some (val 3 (by decide))
    · exact congrArg some (val 4 (by decide))
    · exact congrArg some (val 5 (by decide))
    · exact congrArg some (val 6 (by decide))

#print axioms helper_word
#print axioms helper_center
#print axioms helper_adds
end ExpLUT

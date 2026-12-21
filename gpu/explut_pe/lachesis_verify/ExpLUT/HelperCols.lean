import ExpLUT.HelperTargets
import ExpLUT.HelperDelayed

/-! Column induction and register frame for the 16 digit coefficients. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Helper
open Switch (Tower unroll Gives)


def Lane.Cols (p : Lane) (k n : Nat) (s : S) :=
  ∀ i < n, ∀ j < p.L, s.regs (slot p.L j i) = some (p.digit k j i)

def Lane.Filled (p : Lane) (k : Nat) (s : S) :=
  p.Cols k 15 s ∧ p.Parts k 15 (lastReg p.L) true s ∧ (p.L = 7 → s.regs 1175 = some 0)

private theorem smallSlot {L j i : Nat} (shape : L = 4 ∨ L = 7) (hj : j < L) (hi : i < 15) :
    slot L j i < lastReg L ∧ (i < 14 → slot L j i < roundReg L (i+1)-4) := by
  unfold slot result roundReg lastReg
  have h : position L j < L := by unfold position; split_ifs <;> omega
  rcases shape with rfl|rfl <;> by_cases eq : i = 14 <;> simp [eq] <;> (try split_ifs) <;> omega

private theorem setupLow {p : Lane} {s t : S} {k b : Nat}
    (st : p.Setup k s) (lo : countReg p.L+1 < b) (eq : ∀ r < b, t.regs r = s.regs r) :
    p.Setup k t := by
  have ring : ringReg p.L ≤ countReg p.L := by unfold countReg ringReg; split <;> omega
  simp (disch := omega) only [Lane.Setup,eq]
  exact st

private theorem lastTwo {p : Lane} {s : S} {e : E} {k tr cut}
    (ok : p.Ready) (hk : k < 6*p.L) (tgt : Targets p.L e.code) (st : p.Setup k s) (past : p.Cols k 14 s)
    (cont : ∀ t : S, (∀ r : Nat, r < 40 → t.regs r = s.regs r) → p.Filled k t → Cert e cut t (afterCols p.L) tr) :
    Cert e cut s (after13 p.L) (unroll (p.coeffAt k) 14 2 ++ tr) := by
  have big : countReg p.L+1 < roundReg p.L 14-4 ∧ roundReg p.L 14 < lastReg p.L ∧
      lastX p.L < lastReg p.L ∧ 40 < countReg p.L := by
    rcases ok.shape with h|h <;> rw [h] <;> decide
  simp only [after13,unroll,List.append_assoc,List.nil_append]
  refine helper_start ok hk (by decide) st tgt.col14 ?_
  intro u low parts
  have st' := setupLow st big.1 low
  rw [after14,Lane.coeffAt,List.cons_append]
  refine helper_delayed ok hk st' parts ?_
  intro v keep col14 x
  have st'' := setupLow (b := roundReg p.L 14) st' (by omega) keep
  simp only [finalCol,List.cons_append,List.nil_append]
  apply Cert.skip
  · exact st''.2.2.2.2.2
  refine helper_extract (s := v.adv) ok hk (by decide) (by omega) big.2.2.1 st'' x tgt.last ?_
  intro t save val zero
  refine cont t ?_ ⟨?_,val,?_⟩
  · intro r hr
    exact (save r (by omega)).trans ((keep r (by omega)).trans (low r (by omega)))
  · intro i hi j hj
    have size := smallSlot ok.shape hj hi
    rw [save _ size.1]
    by_cases h : i = 14
    · subst i; exact col14 j hj
    have b : slot p.L j i < roundReg p.L 14-4 := by
      have := size.2 (by omega)
      unfold roundReg at *
      split_ifs at * <;> omega
    exact (keep _ (by omega)).trans ((low _ b).trans (past i (by omega) j hj))
  · intro h
    have eq : lastReg p.L+57 = 1175 := by rw [h]; rfl
    rw [← eq]; exact zero h rfl

private theorem collect {p : Lane} {s : S} {e : E} {k i n tr cut}
    (ok : p.Ready) (hk : k < 6*p.L) (tgt : Targets p.L e.code) (len : i+n = 14)
    (st : p.Setup k s) (past : p.Cols k i s)
    (cont : ∀ t : S, (∀ r : Nat, r < 40 → t.regs r = s.regs r) → p.Filled k t → Cert e cut t (afterCols p.L) tr) :
    Cert e cut s (many p.L i n) (unroll (p.coeffAt k) i (n+2) ++ tr) := by
  induction n generalizing i s with
  | zero =>
    have : i = 14 := by omega
    subst i
    exact lastTwo ok hk tgt st past cont
  | succ n ih =>
    have big : countReg p.L+1 < roundReg p.L i-4 ∧ 40 < countReg p.L := by
      unfold countReg roundReg; split <;> omega
    rw [many,unroll,col,List.append_assoc,List.append_assoc,
      show n+1+2 = (n+2)+1 by omega,unroll,List.append_assoc]
    refine helper_start ok hk (by omega) st (tgt.cols i n (by omega)) ?_
    intro t low parts
    refine helper_adds ok hk (by omega) parts ?_
    intro v same added
    have keep (r) (hr : r < roundReg p.L i-4) := (same r (by omega)).trans (low r hr)
    refine ih (i := i+1) (by omega) (setupLow st big.1 keep) ?_ ?_
    · intro a ha j hj
      by_cases h : a = i
      · subst a
        have ne : i ≠ 14 := by omega
        simp only [slot,ne,decide_false]
        exact added j hj
      have size := (smallSlot ok.shape hj (by omega : a < 15)).2 (by omega)
      have b : slot p.L j a < roundReg p.L i-4 := by
        unfold roundReg at size ⊢
        split_ifs at * <;> omega
      exact (keep _ b).trans (past _ (by omega) j hj)
    · exact fun u eq ready => cont u (fun r hr => (eq r hr).trans (keep r (by omega))) ready

end Helper
open Helper

theorem helper_columns {p : Lane} {s : S} {e : E} {k tr cut}
    (ok : p.Ready) (hk : k < 6*p.L) (tgt : Targets p.L e.code) (st : p.Setup k s)
    (cont : ∀ t : S, (∀ r : Nat, r < 40 → t.regs r = s.regs r) → p.Filled k t → Cert e cut t (afterCols p.L) tr) :
    Cert e cut s (Helper.many p.L 0 14) (Switch.unroll (p.coeffAt k) 0 16 ++ tr) :=
  Helper.collect ok hk tgt rfl st (by intro i hi; omega) cont

#print axioms helper_columns
end ExpLUT

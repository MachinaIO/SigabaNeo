import ExpLUT.HelperCols

/-! Scatter the extracted digit into the local tower array. The last
coefficient is added immediately before its store in each tower. -/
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


def limit (L : Nat) := if L = 4 then 1077 else 1177
def Lane.StoreReady (p : Lane) (k : Nat) (s : S) :=
  p.Filled k s ∧ s.regs (digitBase p.L) = some (depot+2*bytes p.L) ∧
    s.regs (zeroReg p.L) = some 0

variable {p : Lane} {s : S} {e : E} {tail : Code} {tr : List Access} {cut : S → Prop}
  {k i j n : Nat}

private theorem storeOnce {a r : Nat} (ok : p.Ready) (hk : k < 6*p.L)
    (base : s.regs (digitBase p.L) = some (depot+2*bytes p.L))
    (ha : a < words p.L) (val : s.regs r = some (p.reduced k a))
    (cont : Cert e cut s.adv tail tr) :
    Cert e cut s (write p.L a r ++ tail) (p.storeDigit k a ++ tr) := by
  have small : p.reduced k a < B := by
    unfold Lane.reduced
    split
    next =>
      have good := helper_good ok hk (by omega : a/16 < p.L)
      exact (good.right (a%16) (by omega)).trans (by have := good.left.2.1; omega)
    next => decide
  simp only [write,Lane.storeDigit,List.cons_append,List.nil_append]
  rw [← Nat.mod_eq_of_lt small]
  refine Cert.localWord _ ?_ val cont
  unfold words Switch.words at ha
  simp [TState.val,base,depot,Switch.depot,bytes,Switch.bytes,ofInt]
  rcases ok.shape with h|h <;> omega

private theorem first15 (ok : p.Ready) (hk : k < 6*p.L) (hj : j < p.L)
    (len : i+n = 15) (st : p.StoreReady k s)
    (cont : ∀ t : S, t.regs = s.regs → Cert e cut t tail tr) :
    Cert e cut s (unroll (fun x => write p.L (16*j+x) (slot p.L j x)) i n ++ tail)
      (unroll (p.storeDigit k) (16*j+i) n ++ tr) := by
  induction n generalizing s i with
  | zero => exact cont _ rfl
  | succ n ih =>
    rw [unroll,unroll,List.append_assoc,List.append_assoc]
    apply storeOnce ok hk st.2.1
    · unfold words Switch.words; omega
    · rw [Lane.reduced,ite_eq_left (by omega),show (16*j+i)/16 = j by omega,
        show (16*j+i)%16 = i by omega]
      exact st.1.1 i (by omega) j hj
    · exact ih (i := i+1) (s := s.adv) (by omega) st (fun t eq => cont t eq)

private theorem slotBound {L : Nat} (shape : L = 4 ∨ L = 7) (hj : j < L) (hi : i < 15) :
    slot L j i < (if L = 4 then 1075 else 1177) := by
  have h : position L j < L := by unfold position; split_ifs <;> omega
  unfold slot result roundReg
  rcases shape with rfl|rfl <;> split_ifs <;> omega

private theorem preserve {t : S} (ok : p.Ready) (past : p.Filled k s)
    (keep : ∀ r : Nat, r < (if p.L = 4 then 1075 else 1177) → t.regs r = s.regs r) :
    p.Filled k t := by
  refine ⟨fun i hi j hj => (keep _ (slotBound ok.shape hj hi)).trans (past.1 i hi j hj),
    ⟨(keep _ ?_).trans past.2.1.1,?_⟩,?_⟩
  · rcases ok.shape with h|h <;> rw [h] <;> decide
  · intro j hj
    refine (keep _ ?_).trans (past.2.1.2 j hj)
    have js : j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 := by
      rcases ok.shape with h|h <;> omega
    rcases js with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> simp [lastReg,modReg] <;> split_ifs <;> omega
  · intro h; exact (keep _ (by rw [h]; decide)).trans (past.2.2 h)

private theorem row (ok : p.Ready) (hk : k < 6*p.L) (hj : j < p.L) (st : p.StoreReady k s)
    (cont : ∀ t : S, (∀ r : Nat, r < 40 → t.regs r = s.regs r) →
      p.StoreReady k t → Cert e cut t tail tr) :
    Cert e cut s (saveRow p.L j ++ tail) (unroll (p.storeDigit k) (16*j) 16 ++ tr) := by
  have split : ∀ a n, unroll (p.storeDigit k) a (n+1) =
      unroll (p.storeDigit k) a n ++ p.storeDigit k (a+n) := by
    intro a n
    induction n generalizing a with
    | zero => simp [unroll]
    | succ n ih => rw [unroll,ih,unroll,List.append_assoc,show a+1+n=a+(n+1) by omega]
  rw [split _ 15,List.append_assoc,saveRow,List.append_assoc,List.append_assoc]
  refine first15 (i := 0) (n := 15) ok hk hj rfl st ?_
  intro t same
  have word : t.regs (lastReg p.L+13) = some (ofInt 64 (p.bal k 15)) := by rw [same]; exact st.1.2.1.1
  have read : t.regs (lastReg p.L+modReg true j) = some (if p.bal k 15 < 0 then p.q j else 0) :=
    by rw [same]; exact st.1.2.1.2 _ hj
  have keep : t.regs = s.regs ∧ True := ⟨same,trivial⟩
  clear same
  simp only [List.cons_append,List.nil_append]
  lowerALU
  have same := keep.1
  rw [helper_word ok hk (by decide : 15 < 16) hj]
  have bounds : 40 ≤ limit p.L ∧ digitBase p.L < limit p.L ∧ zeroReg p.L < limit p.L ∧
      (if p.L = 4 then 1075 else 1177) ≤ limit p.L := by
    rcases ok.shape with h|h <;> rw [h] <;> decide
  unfold limit at *
  apply storeOnce ok hk
  · simp (disch := omega) only [nextReg,peek,same]; exact st.2.1
  · unfold words Switch.words; omega
  · simp only [nextReg,atReg,Lane.reduced,ite_eq_left (show 16*j+15 < 16*p.L by omega),
      show (16*j+15)/16 = j by omega,show (16*j+15)%16 = 15 by omega]
  apply cont
  · intro r hr; simp (disch := omega) only [nextReg,peek,same]
  · refine ⟨preserve ok st.1 ?_,?_,?_⟩
    · intro r hr; simp (disch := omega) only [nextReg,peek,same]
    · simp (disch := omega) only [nextReg,peek,same]; exact st.2.1
    · simp (disch := omega) only [nextReg,peek,same]; exact st.2.2

private theorem splitBlock {α : Type} (f : Nat → List α) (a n m : Nat) :
    unroll f a (n+m) = unroll f a n ++ unroll f (a+n) m := by
  induction n generalizing a with
  | zero => simp [unroll]
  | succ n ih =>
    rw [Nat.succ_add,unroll,ih,unroll,List.append_assoc,show a+1+n = a+(n+1) by omega]

private theorem rows (ok : p.Ready) (hk : k < 6*p.L) (st : p.StoreReady k s)
    (len : j+n = p.L)
    (cont : ∀ t : S, (∀ r : Nat, r < 40 → t.regs r = s.regs r) →
      p.StoreReady k t → Cert e cut t tail tr) :
    Cert e cut s (unroll (saveRow p.L) j n ++ tail)
      (unroll (p.storeDigit k) (16*j) (16*n) ++ tr) := by
  induction n generalizing s j with
  | zero => exact cont s (fun _ _ => rfl) st
  | succ n ih =>
    rw [unroll,List.append_assoc,Nat.mul_succ,Nat.add_comm (16*n),splitBlock,List.append_assoc]
    refine row ok hk (by omega) st ?_
    intro u low next
    exact ih (j := j+1) next (by omega) (fun v same => cont v
      (fun r hr => (same r hr).trans (low r hr)))

private theorem zeros (ok : p.Ready) (hk : k < 6*p.L) (st : p.StoreReady k s)
    (start : 16*p.L ≤ i) (len : i+n = words p.L)
    (cont : ∀ t : S, t.regs = s.regs → Cert e cut t tail tr) :
    Cert e cut s (unroll (fun i => write p.L i (zeroReg p.L)) i n ++ tail)
      (unroll (p.storeDigit k) i n ++ tr) := by
  induction n generalizing i s with
  | zero => exact cont _ rfl
  | succ n ih =>
    rw [unroll,unroll,List.append_assoc,List.append_assoc]
    apply storeOnce ok hk st.2.1 (by omega)
    · rw [Lane.reduced,ite_eq_right (by omega)]
      exact st.2.2
    exact ih (s := s.adv) st (by omega) (by omega) (fun t eq => cont t eq)

private theorem initStore (ok : p.Ready) (filled : p.Filled k s)
    (base : s.regs 3 = some depot) (second : p.L = 7 → s.regs 14 = some (depot+2*bytes p.L))
    (cont : ∀ t : S, (∀ r : Nat, r < 40 → t.regs r = s.regs r) →
      p.StoreReady k t → Cert e cut t
        (unroll (saveRow p.L) 0 p.L ++ (unroll (fun i => write p.L i (zeroReg p.L)) (16*p.L) (16*p.L) ++ tail)) tr) :
    Cert e cut s (storeDigits p.L ++ tail) tr := by
  rw [storeDigits,List.append_assoc,List.append_assoc]
  rcases ok.shape with h|h
  · rw [ite_eq_left h]
    simp only [List.cons_append,List.nil_append]
    iterate 2 lowerALU
    apply cont
    · intro i hi; simp (disch := omega) only [nextReg,peek]
    refine ⟨preserve ok filled ?_,?_,?_⟩
    · intro i hi; rw [ite_eq_left h] at hi; simp (disch := omega) only [nextReg,peek]
    · rw [h]; rfl
    · rw [h]; rfl
  · rw [ite_eq_right (by omega),List.nil_append]
    apply cont s (fun _ _ => rfl)
    refine ⟨filled,?_,?_⟩
    · have := second h
      rw [h] at this ⊢; exact this
    · rw [h]; exact filled.2.2 h

end Helper
open Helper
open Switch (unroll)

theorem helper_save {p : Lane} {s : S} {e : E} {k tr cut}
    (ok : p.Ready) (hk : k < 6*p.L) (filled : p.Filled k s)
    (base : s.regs 3 = some depot) (second : p.L = 7 → s.regs 14 = some (depot+2*bytes p.L))
    (cont : ∀ t : S, (∀ r : Nat, r < 40 → t.regs r = s.regs r) →
      t.regs (zeroReg p.L) = some 0 → Cert e cut t (afterSave p.L) tr) :
    Cert e cut s (afterCols p.L) (unroll (p.storeDigit k) 0 (Helper.words p.L) ++ tr) := by
  rw [afterCols,show Helper.words p.L = 16*p.L+16*p.L by unfold Helper.words Switch.words; omega,
    splitBlock,List.append_assoc,Nat.zero_add]
  refine initStore ok filled base second ?_
  intro t low st
  refine rows (j := 0) (n := p.L) ok hk st (by omega) ?_
  intro u keep next
  refine zeros (i := 16*p.L) (n := 16*p.L) ok hk next (by omega) (by unfold Helper.words Switch.words; omega) ?_
  intro v same
  exact cont _ (fun r hr => by rw [same,keep r hr,low r hr]) (by rw [same]; exact next.2.2)

#print axioms helper_save
end ExpLUT

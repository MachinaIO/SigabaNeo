import ExpLUT.HelperBase

/-! The physical reload order reverses the zero upper half. The copy and
the subsequent global output undo this permutation. -/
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


def Lane.Loaded (p : Lane) (k : Nat) (s : S) :=
  ∀ i < words p.L, s.regs (loadReg p.L+perm p.L i) = some (p.word k i)

end Helper
open Helper
open Switch (unroll)

theorem helper_perm {L i : Nat} (hi : i < Helper.words L) :
    perm L i < Helper.words L ∧ perm L (perm L i) = i := by
  unfold perm
  unfold Helper.words Switch.words at *
  split_ifs <;> omega

theorem helper_bound {p : Lane} (ok : p.Ready) (k i : Nat) : p.word k i < B := by
  unfold Lane.word
  split
  next =>
    have a := helper_total ok k (by omega : i/16 < p.L) (i%16)
    have b := ok.modulus (i/16) (by omega)
    unfold B; omega
  next => decide

#print axioms helper_perm
#print axioms helper_bound

namespace Helper

variable {p : Lane} {s : S} {e : E} {tail : Code} {tr : List Access} {cut : S → Prop}
  {k i n : Nat}

private theorem loads (ok : p.Ready) (len : i+n = words p.L) (k : Nat)
    (base : s.regs (fromReg p.L) = some depot)
    (cont : ∀ t : S, (∀ r : Nat, r < loadReg p.L+i → t.regs r = s.regs r) →
      (∀ z, i ≤ z → z < words p.L → t.regs (loadReg p.L+z) = some (p.word (k+1) (perm p.L z))) →
        Cert e cut t tail tr) :
    Cert e cut s (unroll (loadSum p.L) i n ++ tail) (unroll (p.reloadAt k) i n ++ tr) := by
  induction n generalizing s i with
  | zero => exact cont s (fun _ _ => rfl) (by intro z lo hi; omega)
  | succ n ih =>
    have less : fromReg p.L < loadReg p.L := by unfold fromReg loadReg; split <;> decide
    rw [unroll,unroll]
    simp only [loadSum,Lane.reloadAt,List.cons_append,List.nil_append]
    apply Cert.load
    · have small := (helper_perm (L := p.L) (i := i) (by omega)).1
      unfold words Switch.words at small
      simp [TState.val,base,ofInt,depot,Switch.depot]
      rcases ok.shape with h|h <;> omega
    refine ih (i := i+1) (by omega) ?_ ?_
    · simp (disch := omega) only [nextReg,peek,base]
    intro t keep all
    apply cont
    · intro r hr
      rw [keep r (by omega)]
      simp (disch := omega) only [nextReg,peek]
    · intro z hz hz'
      by_cases eq : z = i
      · subst z
        rw [keep _ (by omega)]
        simp only [nextReg,atReg]
      exact all z (by omega) hz'

private theorem copies (ok : p.Ready) (len : i+n = words p.L)
    (base : s.regs (toReg p.L) = some (depot+bytes p.L)) (loaded : p.Loaded (k+1) s)
    (cont : ∀ t : S, t.regs = s.regs → Cert e cut t tail tr) :
    Cert e cut s (unroll (writeSum p.L) i n ++ tail) (unroll (p.copyAt k) i n ++ tr) := by
  induction n generalizing i s with
  | zero => exact cont _ rfl
  | succ n ih =>
    rw [unroll,unroll]
    simp only [writeSum,Lane.copyAt,List.cons_append,List.nil_append]
    rw [← Nat.mod_eq_of_lt (helper_bound ok (k+1) i)]
    apply Cert.localWord (p.word (k+1) i)
    · unfold words Switch.words at len
      simp [TState.val,base,ofInt,depot,Switch.depot,bytes,Switch.bytes]
      rcases ok.shape with h|h <;> omega
    · exact loaded _ (by omega)
    · exact ih (i := i+1) (s := s.adv) (by omega) base loaded (fun t eq => cont t eq)

private theorem setup (ok : p.Ready) (st : p.Indexed k s)
    (cont : ∀ t : S, p.Indexed k t → t.regs (fromReg p.L) = some depot →
      t.regs (toReg p.L) = some (depot+bytes p.L) → Cert e cut t tail tr) :
    Cert e cut s (copyStart p.L ++ tail) tr := by
  have dep := st.1.2.2.2.1
  rcases ok.shape with h|h
  · rw [copyStart,ite_eq_left h]
    simp only [List.cons_append,List.nil_append]
    iterate 2 lowerALU
    apply cont
    · apply helper_frame st
      intro i hi; simp (disch := omega) only [nextReg,peek]
    · rw [h]; rfl
    · rw [h]; rfl
  · obtain ⟨_,_,_,_,_,_,_,_,_,_,_,large⟩ := st.1
    rw [show copyStart p.L = [] by rw [h]; rfl]
    exact cont s st (by rw [fromReg,ite_eq_right (by omega)]; exact (large h).1)
      (by rw [toReg,ite_eq_right (by omega)]; exact (large h).2.1)

end Helper

theorem helper_copy {p : Lane} {k : Nat} {s : S} {e : E} {tail tr cut}
    (ok : p.Ready) (st : p.Indexed k s)
    (cont : ∀ t : S, p.Indexed k t → p.Loaded (k+1) t → Cert e cut t tail tr) :
    Cert e cut s (Helper.copy p.L ++ tail)
      (unroll (p.reloadAt k) 0 (Helper.words p.L) ++ (unroll (p.copyAt k) 0 (Helper.words p.L) ++ tr)) := by
  simp only [Helper.copy,List.append_assoc]
  refine Helper.setup ok st ?_
  intro t fixed a b
  refine Helper.loads ok (by omega) k a ?_
  intro u keep all
  have loaded : p.Loaded (k+1) u := by
    intro i hi
    obtain ⟨less,eq⟩ := helper_perm hi
    rw [all _ (by omega) less,eq]
  have small : 40 < loadReg p.L ∧ toReg p.L < loadReg p.L := by
    unfold loadReg toReg; split <;> decide
  refine Helper.copies ok (by omega) ((keep _ (by omega)).trans b) loaded ?_
  intro v same
  refine cont _ (helper_frame fixed ?_) ?_
  · intro i hi; rw [same,keep i (by omega)]
  · unfold Lane.Loaded; rw [same]; exact loaded

#print axioms helper_copy
end ExpLUT

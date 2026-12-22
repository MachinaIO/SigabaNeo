import ExpLUT.HelperTest

/-! The complete online pass. Each pending sum and its conditional subtrahend survive to the reverse sweep. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Helper
open Switch (Tower unroll Gives)


private theorem testOne {p : Lane} {s : S} {e : E} {tail cut tr} {j z}
    (ok : p.Ready) (onl : p.online) (hj : j < p.L) (hz : z < 16) (st : p.Tested j z s)
    (cont : ∀ t, p.Tested j (z+1) t → Cert e cut t tail tr) :
    Cert e cut s (testSum p.L j z ++ tail) (p.update j z ++ tr) := by
  refine helper_test ok onl hj hz st ?_
  intro t keep q current
  apply cont
  have sizes : loadReg p.L + words p.L ≤ destReg p.L ∧ ringReg p.L < destReg p.L := by
    rcases ok.shape with h|h <;> rw [h] <;> decide
  have lt : destReg p.L < front p.L j z := by unfold front; omega
  refine ⟨⟨(keep _ lt).trans st.1.1,(keep _ (by omega)).trans st.1.2.1,?_⟩,fun _ => q,?_⟩
  · intro i hi
    have := (helper_perm hi).1
    exact (keep _ (by omega)).trans (st.1.2.2 i hi)
  · intro a b hb hab
    by_cases old : 16*a+b < 16*j+z
    · have prev := st.2.2 a b hb old
      have small : subtract p.L a b < front p.L j z := by unfold subtract front; split <;> omega
      have less : plusReg p.L a b < subtract p.L a b := by unfold plusReg subtract; split <;> omega
      exact ⟨(keep _ (by omega)).trans prev.1,(keep _ small).trans prev.2⟩
    · have ha : a = j := by omega
      have he : b = z := by omega
      rw [ha,he]; exact current

private theorem testRow {p : Lane} {s : S} {e : E} {tail cut tr} {j z n}
    (ok : p.Ready) (onl : p.online) (hj : j < p.L) (len : z+n = 16) (st : p.Tested j z s)
    (cont : ∀ t, p.Tested (j+1) 0 t → Cert e cut t tail tr) :
    Cert e cut s (unroll (testSum p.L j) z n ++ tail) (unroll (p.update j) z n ++ tr) := by
  induction n generalizing z s with
  | zero =>
    apply cont
    exact ⟨st.1,fun h => by contradiction,fun a b h h' => st.2.2 a b h (by omega)⟩
  | succ n ih =>
    rw [unroll,unroll,List.append_assoc,List.append_assoc]
    exact testOne ok onl hj (by omega) st (fun _ st => ih (by omega) st)

private theorem testRows {p : Lane} {s : S} {e : E} {tail cut tr} {j n}
    (ok : p.Ready) (onl : p.online) (len : j+n = p.L) (st : p.Tested j 0 s)
    (cont : ∀ t, p.Tested p.L 0 t → Cert e cut t tail tr) :
    Cert e cut s (unroll (fun a => unroll (testSum p.L a) 0 16) j n ++ tail)
      (unroll (fun a => unroll (p.update a) 0 16) j n ++ tr) := by
  induction n generalizing j s with
  | zero =>
    apply cont
    rw [← len,Nat.add_zero]
    exact st
  | succ n ih =>
    rw [unroll,show unroll (fun a => unroll (p.update a) 0 16) j (n+1) =
      unroll (p.update j) 0 16 ++ unroll (fun a => unroll (p.update a) 0 16) (j+1) n from rfl,
      List.append_assoc,List.append_assoc]
    exact testRow (n := 16) ok onl (by omega) rfl st (fun _ st => ih (by omega) st)

end Helper
open Helper
open Switch (unroll)
theorem helper_tests {p : Lane} {s : S} {e : E} {tail cut tr}
    (ok : p.Ready) (onl : p.online) (st : p.EndRegs s)
    (cont : ∀ t, p.Tested p.L 0 t → Cert e cut t tail tr) :
    Cert e cut s (unroll (fun a => unroll (testSum p.L a) 0 16) 0 p.L ++ tail)
      (p.extra ++ tr) := by
  rw [Lane.extra,ite_eq_left onl]
  exact Helper.testRows ok onl (by omega) ⟨st,fun h => by contradiction,fun _ _ _ h => by omega⟩ cont

#print axioms helper_tests
end ExpLUT

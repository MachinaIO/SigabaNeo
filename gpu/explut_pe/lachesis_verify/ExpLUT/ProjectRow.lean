import ExpLUT.ProjectDrop

/-! All four centered division rounds for a weighted coefficient. -/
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


variable {p : Column} {s : S} {e : E} {cut tail tr} {i n j k : Nat}

private theorem more (ok : p.Good) (hn : n<4) (len : j+k=7-n)
    (st : Input p s i n j)
    (cont : ∀ t, p.State t i (n+1) → Cert e cut t tail tr) :
    Cert e cut s (unroll (step n) j k ++ tail) (unroll (p.inverses n) j k ++ tr) := by
  induction k generalizing s j with
  | zero =>
    exact cont _ ⟨st.1.1,st.1.2.1,fun z hz => st.2.2.2 z (by omega)⟩
  | succ k ih =>
    rw [unroll,unroll,List.append_assoc,List.append_assoc]
    exact projection_drop ok hn (by omega) st (fun _ h => ih (by omega) h)

private theorem one (ok : p.Good) (hn : n<4) (st : p.State s i n)
    (cont : ∀ t, p.State t i (n+1) → Cert e cut t tail tr) :
    Cert e cut s (row n ++ tail) (p.pass n ++ tr) := by
  have size : 228 < start n ∧ (∀ z < 8, qreg z < start n) ∧
      (∀ z < 8-n, vr n z < start n) := by
    interval_cases n <;> simp [qreg,vr,start] <;> constructor <;> intro z hz <;> (try split_ifs) <;> omega
  have hq := st.2.1 (7-n) (by omega)
  simp only [row,Column.pass,List.append_assoc,List.cons_append,List.nil_append]
  lowerALU
  refine projection_drop (i := i) (j := 0) ok hn (by omega) ?_
    (fun _ h => more (k := 6-n) ok hn (by omega) h cont)
  refine ⟨⟨projection_low st.1 ?_,?_,?_⟩,?_,fun h => by omega,fun z hz => by omega⟩
  · intro z hz
    have := size.1
    simp (disch := omega) only [nextReg,peek]
  · intro z hz
    rw [nextReg,peek (by have := size.2.1 z hz; omega)]
    exact st.2.1 z hz
  · intro z hz
    rw [nextReg,peek (by have := size.2.2 z hz; omega)]
    exact st.2.2 z hz
  · intro _
    rw [nextReg,atReg]; rfl

private theorem rounds (ok : p.Good) (len : n+k=4) (st : p.State s i n)
    (cont : ∀ t, p.State t i 4 → Cert e cut t tail tr) :
    Cert e cut s (unroll row n k ++ tail) (unroll p.pass n k ++ tr) := by
  induction k generalizing s n with
  | zero => rw [Nat.add_zero] at len; subst n; exact cont _ st
  | succ k ih =>
    rw [unroll,unroll,List.append_assoc,List.append_assoc]
    exact one ok (by omega) st (fun _ h => ih (by omega) h)

end Projection
open Projection

theorem projection_row {p : Column} {s : S} {e : E} {cut tail tr} {i : Nat}
    (ok : p.Good) (hi : i<16) (st : p.At s i)
    (cont : ∀ t, p.State t i 4 → Cert e cut t tail tr) :
    Cert e cut s (weigh ++ (Switch.unroll row 0 4 ++ tail))
        (p.scales i ++ (Switch.unroll p.pass 0 4 ++ tr)) :=
  projection_weigh ok hi st (fun _ h => Projection.rounds ok rfl h cont)

#print axioms projection_row
end ExpLUT

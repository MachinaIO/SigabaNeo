import ExpLUT.PointALU

/-! Head and remaining coefficients of each production pointwise tower. Account for the extra table loads interleaved with the first reduction. -/
namespace ExpLUT
open Lachesis Lachesis.Front
set_option maxRecDepth 25000
set_option maxHeartbeats 3500000
namespace Point
open Mac (Row)
open Switch (Tower unroll Gives)

private theorem peek {s : S} {d x y : Nat} (ne : y ≠ d) :
    (s.set d x).regs y = s.regs y := by simp [TState.set,ne]
private theorem nextReg (s : S) (d : Nat) : s.adv.regs d = s.regs d := rfl
private theorem atReg (s : S) (d x : Nat) : (s.set d x).regs d = some x := by simp [TState.set]


end Point
open Point
open Mac (Row)

theorem point_first {s : S} {e : E} {cut tail rest} {l : Layout} {p : Point.Data} {r : Row}
    (ok : l.Valid) (inp : Point.Inputs s l p)
    (cont : ∀ t : S, (∀ z : Nat, z < l.first → z ≠ l.q → t.regs z = s.regs z) →
      Table t l r → t.regs l.first = some (r.y 0) →
      t.regs (l.frac+4) = some (pre r 0) → Cert e cut t tail rest) :
    Cert e cut s (firstCode l ++ tail) (firstAccess l p r ++ rest) := by
  unfold Layout.Valid at ok
  obtain ⟨ring,digits⟩ := inp
  simp only [firstCode,load,firstAccess,Point.read,List.cons_append,List.nil_append]
  apply Cert.load
  · simp [TState.val,digits,address]
  apply Cert.load
  · simp (disch := omega) only [TState.val,nextReg,peek,ring]; rfl
  lowerALU
  apply Cert.load
  · simp (disch := omega) only [TState.val,nextReg,peek,ring]; rfl
  iterate 3 lowerALU
  apply Cert.load
  · simp (disch := omega) only [TState.val,nextReg,peek,ring]; rfl
  iterate 5 lowerALU
  refine cont _ ?_ ⟨?_,?_,?_⟩ ?_ ?_
  · intro i hi ne; simp (disch := omega) only [nextReg,peek]
  all_goals simp (disch := omega) only [nextReg,peek,atReg]
  rfl

theorem point_follow {s : S} {e : E} {cut tail rest} {l : Layout} {p : Point.Data} {r : Row}
    {i d : Nat} (ok : l.Valid) (inp : Point.Inputs s l p) (tab : Table s l r) (hd : l.frac+4 < d)
    (cont : ∀ t : S, (∀ z : Nat, z < d → t.regs z = s.regs z) →
      t.regs d = some (r.y i) → t.regs (d+9) = some (pre r i) → Cert e cut t tail rest) :
    Cert e cut s (follow l i d ++ tail) (followAccess l p r i ++ rest) := by
  unfold Layout.Valid at ok
  obtain ⟨_,digits⟩ := inp
  obtain ⟨residue,recip,q⟩ := tab
  simp only [follow,load,followAccess,Point.read,List.cons_append,List.nil_append]
  apply Cert.load
  · simp [TState.val,digits,address]
  lowerALU
  refine Mac.factorBlock (d := d+2) (t := d+1) (v := l.first+3) (y := d) (q := l.q)
    (R := r.residue) (V := r.recip) (Y := r.y i) (Q := r.a.q)
    (by omega) (by omega) (by omega) (by omega) ?_ ?_ ?_ ?_ (rest := rest) ?_
  · simp only [nextReg,atReg]; rfl
  · simp (disch := omega) only [nextReg,peek,recip]
  · simp (disch := omega) only [nextReg,peek,atReg]
  · simp (disch := omega) only [nextReg,peek,q]
  intro u _ keep value
  refine cont _ ?_ ?_ value
  · intro z hz
    rw [keep _ (by omega)]
    simp (disch := omega) only [nextReg,peek]
  · rw [keep _ (by omega)]
    simp (disch := omega) only [nextReg,peek,atReg]

#print axioms point_first
#print axioms point_follow
end ExpLUT

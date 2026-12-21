import ExpLUT.PE

namespace ExpLUT
open Lachesis Lachesis.Front

def factorBody : Code := kernel% "../ptx/pe.ptx" "pe_factor"

def factor (w q v r : Nat) : Nat :=
  let x := lo r w
  let h := hi x v
  add (add h (lo v w))
    (sel 1 0 (AluOp.apply (.setp .ge 64 false) [sub x (lo h q),q]))

theorem pe_factor_trace (p w q v r : Nat) : Refines factorBody
    (params [p,w,q,v,r] ++ [output p (factor w q v r)]) := by
  replay

/-- The high product undershoots the quotient by at most one. -/
private theorem estimate {x q v r : Nat} (hq : 0 < q) (hx : x < B)
    (hr : r < q) (hB : v*q + r = B) :
    let h := x*v/B
    h*q ≤ x ∧ x < h*q + 2*q := by
  let h := x*v/B
  have hh : h*B ≤ x*v := Nat.div_mul_le_self _ _
  have hh' : x*v < (h+1)*B := (Nat.div_lt_iff_lt_mul (by decide : 0 < B)).mp
    (Nat.lt_succ_self h)
  have hv : v*q ≤ B := by omega
  have hv' : B < (v+1)*q := by rw [Nat.add_mul, one_mul]; omega
  change h*q ≤ x ∧ x < h*q + 2*q
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (by decide : 0 < B)
    nlinarith only [Nat.mul_le_mul_left x hv, Nat.mul_le_mul_right q hh]
  · apply Nat.lt_of_mul_lt_mul_right (a := B)
    nlinarith only [Nat.mul_le_mul_left x hv'.le, Nat.mul_le_mul_right q hh'.le,
      Nat.mul_lt_mul_of_pos_right hx hq]

private theorem correction {x q h : Nat} (hx : x < B) (hq : q < B)
    (hl : h*q ≤ x) (hu : x < h*q + 2*q) :
    h + sel 1 0 (AluOp.apply (.setp .ge 64 false) [sub x (lo h q),q]) = x/q := by
  have hs : sub x (lo h q) = x - h*q := by
    rw [minus]
    change (x%B + B - h*q%B%B)%B = _
    unfold B at *
    omega
  rw [hs]
  have he : sel 1 0 (AluOp.apply (.setp .ge 64 false) [x-h*q,q]) =
      if q ≤ x-h*q then 1 else 0 := by
    simp only [sel, AluOp.apply, Cmp.on, Cmp.test, Bool.false_eq_true, ite_false,
      Nat.mod_eq_of_lt (show x-h*q < B by omega), Nat.mod_eq_of_lt hq]
    split_ifs <;> simp_all <;> omega
  rw [he]
  have hp : 0 < q := by omega
  split <;> symm <;> apply Nat.div_eq_of_lt_le <;> simp only [Nat.add_mul, one_mul,
    zero_mul] <;> omega

theorem factor_eq {w q v r : Nat} (hw : w < q) (hq : q < 2^31)
    (hv : v < B) (hr : r < q) (hB : v*q + r = B) :
    factor w q v r = w*B/q := by
  let x := r*w
  let h := x*v/B
  have hx : x < B := by
    have h' := Nat.mul_lt_mul_of_lt_of_lt (hr.trans hq) (hw.trans hq)
    unfold x B
    omega
  have hp : 0 < q := by omega
  have hq' : q < B := by unfold B; omega
  have hl : lo r w = x := Nat.mod_eq_of_lt hx
  obtain ⟨h1,h2⟩ := estimate hp hx hr hB
  have hc := correction hx hq' h1 h2
  have hwB : w*B/q < B := (Nat.div_lt_iff_lt_mul hp).mpr (by
    rw [Nat.mul_comm B]; exact Nat.mul_lt_mul_of_pos_right hw (by decide))
  have hd : w*B/q = x/q + v*w := by
    have eq : w*B = x + q*(v*w) := by
      rw [← hB]; unfold x; ring
    rw [eq, Nat.add_mul_div_left _ _ hp]
  unfold factor
  simp only [hl, high hx hv]
  change ((h + v*w%B)%B +
    sel 1 0 (AluOp.apply (.setp .ge 64 false) [sub x (lo h q),q]))%B = _
  change h + _ = x/q at hc
  rw [Nat.add_mod_mod, Nat.mod_add_mod, Nat.add_right_comm, hc, ← hd, Nat.mod_eq_of_lt hwB]

theorem pe_factor (p w q v r : Nat) (hw : w < q) (hq : q < 2^31)
    (hv : v < B) (hr : r < q) (hB : v*q + r = B) :
    Refines factorBody (params [p,w,q,v,r] ++ [output p (w*B/q)]) := by
  rw [← factor_eq hw hq hv hr hB]
  exact pe_factor_trace p w q v r

#print axioms pe_factor_trace
#print axioms factor_eq
#print axioms pe_factor
end ExpLUT

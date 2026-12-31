import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordLoop

/-!
# Branch and register results of the most-significant-word scan
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lex
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 2250000

variable {T : Type} {P : Machine T} {t : T} {R : Loc → Prop} {M N : Mem}
  {s : Thread} {c : Site} {C : List PInstr} {x y l r i : ℕ}


/-- An unequal pair gives both strict orderings of the full, untruncated values. -/
inductive Comparison (c : Site) (z : Thread) (x y : ℕ) : Prop
  | same (eq : x = y) (pc : z.pc = c.equal)
      (cleared : c.clear = true → z.regs (c.base+3) = some 0)
  | diff {a b : ℕ} (pc : z.pc = c.stop+9) (ha : a < 2^32) (hb : b < 2^32)
      (hl : z.regs (c.temp+4) = some a) (hr : z.regs (c.temp+3) = some b)
      (ne : x ≠ y) (lt : a < b ↔ x < y)

private theorem compareOf {m n : Bool}
    (hu : m = true ↔ y ≤ x) (hv : n = true ↔ x ≤ y) (h : Result c s m n) :
    Comparison c s x y := by
  cases h with
  | same pc clear => exact .same (Nat.le_antisymm (hv.mp rfl) (hu.mp rfl)) pc clear
  | diff pc ha hb hl hr ne =>
    simp only [decide_eq_true_eq] at hu hv
    exact .diff pc ha hb hl hr (by omega) (by omega)

theorem compareWords (u : x < 2^(32*c.size)) (v : y < 2^(32*c.size))
    (h : Result c s (Fixed.Wide.ge c.size x y) (Fixed.Wide.ge c.size y x)) :
    Comparison c s x y :=
  compareOf (by rw [Fixed.Wide.ge_iff,Nat.mod_eq_of_lt u,Nat.mod_eq_of_lt v])
    (by rw [Fixed.Wide.ge_iff,Nat.mod_eq_of_lt u,Nat.mod_eq_of_lt v]) h

theorem lt32 {a b : ℕ} (ha : a < 2^32) (hb : b < 2^32) (lt : a < b ↔ x < y) :
    (AluOp.setp .lt 32 false).apply [a,b] = if x < y then 1 else 0 := by
  change (if Cmp.lt.on 32 false a b then 1 else 0) = _
  simp only [Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt ha,
    Nat.mod_eq_of_lt hb,decide_eq_true_eq,Int.ofNat_lt,lt]

structure Gate (c : Site) (C : List PInstr) : Prop extends Code c C where
  ge : C[c.stop+9]? = some (none,.alu (.setp .ge 32 false) (c.temp+6)
    [.reg (c.temp+4),.reg (c.temp+3)])
  branch : C[c.stop+10]? = some (some (c.temp+6,true),.bra c.equal)

theorem Gate.finish (g : Gate c C) (hc : (P.env t).code = C)
    (safe : s.fault = false) (h : Comparison c s x y) :
    ∃ z, Prefix P t R M N C s (if x < y then c.stop+11 else c.equal) z ∧ Frame c s z := by
  cases h with
  | same eq pc _ =>
    rw [eq,ite_eq_right (lt_irrefl _)]
    exact ⟨s,Prefix.start hc safe pc,fun _ _ => rfl⟩
  | @diff a b pc ha hb hl hr _ lt =>
    have h₀ := Prefix.start (R := R) (M := M) (N := N) hc safe pc
    have h₁ := h₀.alu g.ge [a,b] (if x < y then 0 else 1) rfl
      (by simp [TState.val,hl,hr]) rfl (by
        change (if Cmp.ge.on 32 false a b then 1 else 0) = _
        simp only [Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,Nat.mod_eq_of_lt ha,
          Nat.mod_eq_of_lt hb,decide_eq_true_eq,Int.ofNat_le]
        split_ifs <;> omega)
    have keep : Frame c s (s.set (c.temp+6) (if x < y then 0 else 1)).adv := by
      intro d hd
      simp [TState.adv,TState.set,show d ≠ c.temp+6 by unfold Site.temp;omega]
    split
    · rename_i e
      exact ⟨_,h₁.skip g.branch (by simp [Guard.eval,TState.val,TState.set,TState.adv,e]),keep⟩
    · rename_i e
      exact ⟨_,h₁.jump g.branch (by simp [Guard.eval,TState.val,TState.set,TState.adv,e]),keep⟩

theorem Gate.loop (g : Gate c C) (hc : (P.env t).code = C)
    (arrays : Arrays c (P.env t) R M x y l r)
    (u : x < 2^(32*c.size)) (v : y < 2^(32*c.size)) (start : Start c s c.size l r) :
    ∃ z, Prefix P t R M N C s (if x < y then c.stop+11 else c.equal) z ∧ Frame c s z := by
  obtain ⟨a,path,ok,fr,h⟩ := Lex.loop (N := N) g.toCode hc arrays le_rfl start
  obtain ⟨z,p,f⟩ := g.finish (R := R) (M := M) (N := N) hc ok (compareWords u v h)
  exact ⟨z,⟨hc,path.before p.path,p.safe,p.line⟩,fr.frame.trans f⟩

theorem Gate.run (g : Gate c C) (hc : (P.env t).code = C)
    (arrays : Arrays c (P.env t) R M x y l r)
    (u : x < 2^(32*c.size)) (v : y < 2^(32*c.size))
    (safe : s.fault = false) (line : s.pc = c.pc)
    (left : s.regs c.left = some l) (right : s.regs c.right = some r) :
    ∃ z, Prefix P t R M N C s (if x < y then c.stop+11 else c.equal) z ∧ Frame c s z := by
  obtain ⟨a,path,ok,fr,h⟩ := Lex.run (N := N) g.toCode hc arrays safe line left right
  obtain ⟨z,p,f⟩ := g.finish (R := R) (M := M) (N := N) hc ok (compareWords u v h)
  exact ⟨z,⟨hc,path.before p.path,p.safe,p.line⟩,fr.frame.trans f⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lex

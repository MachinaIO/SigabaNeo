import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordGate

/-!
# Unsigned ordering, with a cleared result for equality
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lex
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 2250000

variable {T : Type} {P : Machine T} {t : T} {R : Loc → Prop} {M N : Mem}
  {s : Thread} {c : Site} {C : List PInstr} {x y l r i : ℕ}


structure Order (c : Site) (C : List PInstr) (yes no : ℕ) : Prop extends Code c C where
  clear : c.clear = true
  equal : c.equal = c.stop+11
  lt : C[c.stop+9]? = some (none,.alu (.setp .lt 32 false) (c.temp+6)
    [.reg (c.temp+4),.reg (c.temp+3)])
  sel : C[c.stop+10]? = some (none,.alu .selp (c.base+3) [.imm yes,.imm no,.reg (c.temp+6)])

def order (yes no x y : ℕ) : ℕ := if x = y then 0 else if x < y then yes else no

variable {yes no : ℕ}

theorem Order.finish (g : Order c C yes no) (hc : (P.env t).code = C)
    (safe : s.fault = false) (h : Comparison c s x y) :
    ∃ z, Prefix P t R M N C s c.equal z ∧ Outside c s z ∧
      z.regs (c.base+3) = some (order yes no x y) := by
  cases h with
  | same eq pc clear =>
    rw [order,ite_eq_left eq]
    exact ⟨s,Prefix.start hc safe pc,fun _ _ => rfl,clear g.clear⟩
  | @diff a b pc ha hb hl hr ne lt =>
    have h₀ := Prefix.start (R := R) (M := M) (N := N) hc safe pc
    have h₁ := h₀.alu g.lt [a,b] (if x < y then 1 else 0) rfl
      (by simp [TState.val,hl,hr]) rfl (lt32 ha hb lt)
    have h₂ := h₁.alu g.sel [yes,no,if x < y then 1 else 0] (order yes no x y) rfl
      (by simp [TState.val,TState.adv,TState.set]) rfl (by
        rw [order,ite_eq_right ne]
        split <;> rfl)
    rw [g.equal]
    refine ⟨_,h₂,?_,by simp [TState.set,TState.adv]⟩
    intro d hd
    simp [TState.adv,TState.set,hd.base (k := 3) (by decide),hd.temp (k := 6) (by decide)]

/-- The comparison preserves registers outside the loop's range. The result register
`base+3` holds `yes` or `no` for an unequal pair and zero for an equal one. -/
theorem Order.run (g : Order c C yes no) (hc : (P.env t).code = C)
    (arrays : Arrays c (P.env t) R M x y l r)
    (u : x < 2^(32*c.size)) (v : y < 2^(32*c.size))
    (safe : s.fault = false) (line : s.pc = c.pc)
    (left : s.regs c.left = some l) (right : s.regs c.right = some r) :
    ∃ z, Prefix P t R M N C s c.equal z ∧ Outside c s z ∧
      z.regs (c.base+3) = some (order yes no x y) := by
  obtain ⟨a,path,ok,fr,h⟩ := Lex.run (N := N) g.toCode hc arrays safe line left right
  obtain ⟨z,p,f,res⟩ := Order.finish (R := R) (M := M) (N := N) g hc ok (compareWords u v h)
  exact ⟨z,⟨hc,path.before p.path,p.safe,p.line⟩,fr.trans f,res⟩

/-- The quotient loop tests the sign of the three-way comparison. -/
structure Divide (c : Site) (C : List PInstr) (next : ℕ) : Prop extends Order c C 4294967295 1 where
  sign : C[c.equal]? = some (none,.alu (.setp .lt 32 true) (c.temp+7)
    [.reg (c.base+3),.imm 0])
  branch : C[c.equal+1]? = some (some (c.temp+7,true),.bra next)

theorem Divide.run {next : ℕ} (g : Divide c C next) (hc : (P.env t).code = C)
    (arrays : Arrays c (P.env t) R M x y l r)
    (u : x < 2^(32*c.size)) (v : y < 2^(32*c.size))
    (safe : s.fault = false) (line : s.pc = c.pc)
    (left : s.regs c.left = some l) (right : s.regs c.right = some r) :
    ∃ z, Prefix P t R M N C s (if x < y then next else c.equal+2) z ∧ Frame c s z := by
  obtain ⟨a,h₀,fr,cmp⟩ :=
    g.toOrder.run (N := N) hc arrays u v safe line left right
  have h₁ := h₀.alu g.sign [order 4294967295 1 x y,0] (if x < y then 1 else 0)
    rfl (by simp [TState.val,cmp]) rfl (by unfold order;split_ifs <;> first | omega | rfl)
  have keep : Frame c s (a.set (c.temp+7) (if x < y then 1 else 0)).adv := by
    intro d hd
    simp [TState.set,TState.adv,fr d (.inl hd),show d ≠ c.temp+7 by unfold Site.temp;omega]
  split
  · rename_i e
    exact ⟨_,h₁.jump g.branch (by simp [Guard.eval,TState.val,TState.set,TState.adv,e]),keep⟩
  · rename_i e
    exact ⟨_,h₁.skip g.branch (by simp [Guard.eval,TState.val,TState.set,TState.adv,e]),keep⟩

theorem order_bit : order 1 0 x y = if x < y then 1 else 0 := by
  unfold order
  split_ifs <;> omega

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Lex

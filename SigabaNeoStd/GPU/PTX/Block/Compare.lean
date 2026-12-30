import SigabaNeoStd.GPU.PTX.Block.Symbolic

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

variable {T : Type} {P : Machine T} {t : T} {R : Loc → Prop} {M N : Mem}
  {s : Thread} {pc : ℕ} {ρ : SymRegs} {C : List PInstr}

/-- Unsigned comparison of two in-range register operands. -/
theorem unsignedLE (h : Abs s pc ρ) (hc : (P.env t).code = C)
    (w dst lhs rhs : ℕ) (a b : UInt64)
    (instr : C[pc]? = some (none,.alu (.setp .le w false) dst [.reg lhs,.reg rhs]))
    (x : look ρ lhs = some a) (y : look ρ rhs = some b)
    (ha : a.toNat < 2^w) (hb : b.toNat < 2^w) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z (pc+1) ((dst,if a.toNat ≤ b.toNat then 1 else 0)::ρ) := by
  have act : (P.env t).code[s.pc]? = some (none,.alu (.setp .le w false)
      dst [.reg lhs,.reg rhs]) := by rw [hc,h.2.1]; exact instr
  have hv : ([.reg lhs,.reg rhs] : List (Src Reg)).mapM (s.val (P.env t)) =
      some [a.toNat,b.toNat] := by
    simp [TState.val,h.2.2 _ _ x,h.2.2 _ _ y]
  have step := ptx_step_alu h.1 act rfl hv rfl
  have ev : (AluOp.setp .le w false).apply [a.toNat,b.toNat] =
      (if a.toNat ≤ b.toNat then (1:UInt64) else 0).toNat := by
    simp only [AluOp.apply,Cmp.on,Cmp.test,Bool.false_eq_true,↓reduceIte,decide_eq_true_eq,
      Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb,Int.ofNat_le]
    split_ifs <;> rfl
  rw [ev] at step
  exact ⟨_,Lane.pure (fun sc => by cases sc <;> simp [reached,act]) step,h.set _ _⟩

end PtxSym.Block

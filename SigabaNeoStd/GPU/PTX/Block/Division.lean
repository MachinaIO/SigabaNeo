import SigabaNeoStd.GPU.PTX.Block.Symbolic
import SigabaNeoStd.GPU.PTX.Grid.Index

namespace PtxSym.Block
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec


variable {T : Type} {P : Machine T} {t : T} {R : Loc → Prop} {M N : Mem}
  {s : Thread} {pc : ℕ} {ρ : SymRegs} {C : List PInstr}

/-- A nonzero, in-range divisor discharges the PTX undefined-result condition.
For the narrow instruction both operands must have been zero-extended. -/
theorem unsigned (h : Abs s pc ρ) (hc : (P.env t).code = C)
    (quot : Bool) (w dst num den : ℕ) (a b : UInt64)
    (instr : C[pc]? = some (none,.alu (if quot then .div w false else .rem w false)
        dst [.reg num,.reg den]))
    (x : look ρ num = some a) (y : look ρ den = some b)
    (ha : a.toNat < 2^w) (hb : b.toNat < 2^w) (pos : 0 < b.toNat) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z (pc+1) ((dst,if quot then a / b else a % b)::ρ) := by
  have act : (P.env t).code[s.pc]? = some (none,.alu
      (if quot then .div w false else .rem w false) dst [.reg num,.reg den]) := by
    rw [hc,h.2.1]; exact instr
  have hv : ([.reg num,.reg den] : List (Src Reg)).mapM (s.val (P.env t)) =
      some [a.toNat,b.toNat] := by
    simp [TState.val,h.2.2 _ _ x,h.2.2 _ _ y]
  have step := ptx_step_alu h.1 act (by cases quot <;> rfl) hv (by
    cases quot <;> simp [AluOp.unspec,Nat.mod_eq_of_lt hb,pos.ne'])
  have ev : (if quot then AluOp.div w false else AluOp.rem w false).apply
      [a.toNat,b.toNat] = (if quot then a / b else a % b).toNat := by
    cases quot <;> simp [AluOp.apply,Nat.mod_eq_of_lt ha,Nat.mod_eq_of_lt hb]
  rw [ev] at step
  exact ⟨_,Lane.pure (fun sc => by cases sc <;> simp [reached,act]) step,h.set _ _⟩

theorem low_iff (a : UInt64) : low32 a = a ↔ a.toNat < 2^32 := by
  rw [← UInt64.toNat_inj,low32_toNat]
  constructor
  · intro e
    have h := Nat.mod_lt a.toNat (by decide : 0 < 2^32)
    rwa [e] at h
  · exact Nat.mod_eq_of_lt

theorem high_clear (a : UInt64) (h : a &&& 18446744069414584320 = 0) : a.toNat < 2^32 := by
  exact ((Grid.Index.high_mask a a).mp (by simpa using h)).1

theorem low_rem (a b : UInt64) (pos : 0 < b.toNat) (hb : b.toNat < 2^32) :
    low32 (a % b) = a % b := by
  rw [low_iff,UInt64.toNat_mod]
  exact (Nat.mod_lt _ pos).trans hb

theorem low_div (a b : UInt64) (ha : a.toNat < 2^32) :
    low32 (a / b) = a / b := by
  rw [low_iff,UInt64.toNat_div]
  exact lt_of_le_of_lt (Nat.div_le_self _ _) ha

end PtxSym.Block

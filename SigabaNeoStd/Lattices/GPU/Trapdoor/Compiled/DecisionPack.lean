import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Landing
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Product128
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.PairStores

/-!
# Single-instruction rules for the wide sign fold in decision_first_kernel
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
    {s : Thread} {pc : ℕ} {C : List PInstr} {ρ : SymRegs}

/-- One ALU instruction whose operands are read from the symbolic registers. -/
theorem op {o : AluOp} {dst : Reg} {args : List (Src Reg)} {xs : List UInt64}
    (h : Abs s pc ρ) (hc : (P.env t).code = C) (hw : (P.env t).window = 0)
    (hi : C[pc]? = some (none,.alu o dst args))
    (hs : sources ρ args = some xs) (ha : xs.length = o.arity)
    (hu : o.unspec (xs.map UInt64.toNat) = none)
    (v : UInt64) (he : o.apply (xs.map UInt64.toNat) = v.toNat) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) ((dst,v)::ρ) := by
  obtain ⟨vals,len⟩ := sources_ok h hw hs
  exact aluStep h hc hi (len.trans ha) _ vals hu v he

theorem signBit {x : UInt64} (hx : x.toNat < 2^63) :
    (AluOp.shr 64 true).apply [x.toNat,(63:UInt64).toNat] = (0:UInt64).toNat := by
  change ofInt 64 (Lachesis.toInt 64 x.toNat / 2^63) = 0
  unfold ofInt Lachesis.toInt
  split <;> omega

theorem widen (x : UInt64) : (AluOp.cvt 128 64 false).apply [x.toNat] = x.toNat := by
  have := x.toNat_lt
  change x.toNat % 2^64 % 2^128 = _
  omega

theorem narrow (x : UInt64) : (AluOp.cvt 64 128 false).apply [x.toNat] = x.toNat := by
  have := x.toNat_lt
  change x.toNat % 2^128 % 2^64 = _
  omega

theorem addZero (x : UInt64) :
    (AluOp.add 128).apply [x.toNat,(0:UInt64).toNat] = x.toNat := by
  have := x.toNat_lt
  change (x.toNat + 0) % 2^128 = _
  omega

theorem noCarry (x : UInt64) :
    (AluOp.setp .ge 128 false).apply [x.toNat,18446744073709551616] = (0:UInt64).toNat := by
  have := x.toNat_lt
  change (if Cmp.on .ge 128 false x.toNat (2^64) then 1 else 0) = 0
  simp only [Cmp.on,Cmp.test,Bool.false_eq_true,ite_false,decide_eq_true_eq]
  split <;> omega

theorem carryStep {x : UInt64} {src dst : Reg} (h : Abs s pc ρ) (hc : (P.env t).code = C)
    (hi : C[pc]? = some (none,.alu (.setp .ge 128 false) dst
      [.reg src,.imm 18446744073709551616]))
    (hr : look ρ src = some x) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) ((dst,0)::ρ) := by
  apply aluStep h hc hi rfl [x.toNat,18446744073709551616] _ rfl 0 (noCarry x)
  simp [TState.val,h.2.2 _ _ hr]

theorem xor64 (x y : UInt64) :
    (AluOp.xor 64).apply [x.toNat,y.toNat] = (x ^^^ y).toNat := by
  have := x.toNat_lt
  have := y.toNat_lt
  change (x.toNat ^^^ y.toNat) % 2^64 = _
  rw [UInt64.toNat_xor,Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 64) x.toNat_lt y.toNat_lt)]

theorem xorZero (x : UInt64) :
    (AluOp.xor 64).apply [x.toNat,(0:UInt64).toNat] = x.toNat := by
  rw [xor64,UInt64.xor_zero]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst

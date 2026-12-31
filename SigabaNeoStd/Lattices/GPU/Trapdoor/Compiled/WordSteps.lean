import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Memory

/-!
# Single-instruction rules for bit extraction and signed shifts
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {s : Thread} {pc : ℕ} {ρ : SymRegs} {C : List PInstr}

/-- For predicates outside Block.eval's fast path use the underlying
PTX transition, including its definedness check. -/
theorem aluStep {o : AluOp} {dst : Reg} {args : List (Src Reg)}
    (h : Abs s pc ρ) (hc : (P.env t).code = C)
    (hi : C[pc]? = some (none,.alu o dst args))
    (ha : args.length = o.arity)
    (vs : List ℕ) (hv : List.mapM (s.val (P.env t)) args = some vs)
    (hu : o.unspec vs = none)
    (v : UInt64) (he : o.apply vs = v.toNat) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) ((dst,v)::ρ) := by
  have hr : (P.env t).code[s.pc]? = some (none,.alu o dst args) := by rw [hc,h.2.1,hi]
  refine ⟨_,Lane.pure (fun sc => by cases sc <;> simp [reached,hr])
    (ptx_step_alu h.1 hr ha hv hu),?_⟩
  rw [he]
  exact h.set dst v

theorem bitTest {b : UInt64} {src dst : Reg} (h : Abs s pc ρ) (hc : (P.env t).code = C)
    (hi : C[pc]? = some (none,.alu (.setp .eq 32 false) dst [.reg src,.imm 1]))
    (hb : look ρ src = some b) (hlt : b = 0 ∨ b = 1) :
    ∃ z, Lane P t R M N s z blank ∧ Abs z (pc+1) ((dst,b)::ρ) := by
  apply aluStep h hc hi rfl [b.toNat,1] _ rfl
  · rcases hlt with rfl|rfl <;> rfl
  · simp [TState.val,h.2.2 _ _ hb]

theorem unpack32 {x : UInt64} {src lo hi : Reg} (h : Abs s pc ρ) (hc : (P.env t).code = C)
    (hi' : C[pc]? = some (none,.unpack 32 [lo,hi] (.reg src)))
    (hx : look ρ src = some x) :
    ∃ z, Lane P t R M N s z blank ∧
      Abs z (pc+1) ((hi,u (bits x.toNat 32 32))::(lo,u (bits x.toNat 0 32))::ρ) := by
  have hr : (P.env t).code[s.pc]? = some (none,.unpack 32 [lo,hi] (.reg src)) := by
    rw [hc,h.2.1,hi']
  have a := loaded_ok (ds := [lo,hi])
    (vs := [u (bits x.toNat 0 32),u (bits x.toNat 32 32)]) h
  refine ⟨_,Lane.pure (fun sc => by cases sc <;> simp [reached,hr]) ?_,a⟩
  have ht (k : ℕ) : (u (bits x.toNat k 32)).toNat = bits x.toNat k 32 :=
    toNat_ofNat_lt (by unfold bits; omega)
  simp [Valid,hr,Lachesis.step,Instr.step,h.1,Guard.eval,TState.val,h.2.2 _ _ hx,
    putRegs,choices,ht,recPure]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled

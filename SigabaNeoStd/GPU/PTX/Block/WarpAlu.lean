import SigabaNeoStd.GPU.PTX.Block.WarpRegs

namespace PtxSym.Block.Warp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

/-! Register-only instructions between full-warp exchanges. -/

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

variable {T : Type} {P : Machine T} {t : T} {ρ : Bank} {pc : ℕ} {s : Thread}
  {M : Mem} {d lo hi a : Reg} {w : ℕ}

def compute (o : AluOp) (vs : List Value) : Value :=
  fun k => o.apply (vs.map (· k))

theorem alu {o : AluOp} {as : List (Src Reg)} {vs : List Value}
    (h : Holds (P.env t) s pc ρ)
    (hc : (P.env t).code[pc]? = some (none,.alu o d as))
    (ha : as.length = o.arity) (hv : args ρ as = some vs)
    (hu : ∀ k : Fin 32, o.unspec (vs.map (· k)) = none) :
    ∃ z, Lane P t blank M M s z blank ∧ Holds (P.env t) z (pc+1) ((d,compute o vs)::ρ) := by
  rw [← h.line] at hc
  exact ⟨_,Lane.pure (fun sc => by cases sc <;> simp [reached,hc])
    (ptx_step_alu h.safe hc ha (h.args hv) (hu (P.env t).lane)),(h.set d (compute o vs)).adv⟩

def piece (x : Value) (offset width : ℕ) : Value := fun k => bits (x k) offset width

theorem unpack {x : Value} (h : Holds (P.env t) s pc ρ)
    (hc : (P.env t).code[pc]? = some (none,.unpack w [lo,hi] (.reg a)))
    (hx : find ρ a = some x) :
    ∃ z, Lane P t blank M M s z blank ∧ Holds (P.env t) z (pc+1)
        ((hi,piece x w w)::(lo,piece x 0 w)::ρ) := by
  rw [← h.line] at hc
  refine ⟨_,Lane.pure (fun sc => by cases sc <;> simp [reached,hc]) ?_,
    ((h.set lo (piece x 0 w)).set hi (piece x w w)).adv⟩
  simp [Valid,hc,Lachesis.step,Instr.step,h.safe,Guard.eval,TState.val,h.get _ _ hx,piece,recPure]

end PtxSym.Block.Warp

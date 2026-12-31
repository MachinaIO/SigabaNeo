import SigabaNeoStd.GPU.PTX.Block.View
import SigabaNeoStd.GPU.PTX.Block.Symbolic

/-!
# Symbolic evaluation at a parameter-dependent immediate

The operand decoder rejects numbers that do not fit in a register. These
steps let a lane proof supply the bound from the launch parameters while
leaving the rest of the basic block to the same reflective checker.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Immediate
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000

variable {inPlace : Bool} {e : Env Reg Loc} {R : WriteSet} {M N : Mem} {ρ : SymRegs} {vs : List UInt64}
  {ws : List WriteSet} {Q : SymRegs → Prop} {d a k r : ℕ} {xs : List PInstr}
  {op : AluOp} {args : List (Src ℕ)} {v x : UInt64}

theorem alu (h : (sources ρ args).bind (eval op) = some v)
    (next : evaluate inPlace e R M N xs ((d,v)::ρ) vs ws Q) :
    evaluate inPlace e R M N ((none,.alu op d args)::xs) ρ vs ws Q := by
  change (match (sources ρ args).bind (eval op) with
    | some y => evaluate inPlace e R M N xs ((d,y)::ρ) vs ws Q
    | none => False)
  rw [h]
  exact next

theorem imm (hk : k < 2^64) : sources ρ [.imm k] = some [u k] := by
  have e : Nat.blt k 18446744073709551616 = true := Nat.ble_eq_true_of_le hk
  change ((cond (Nat.blt k 18446744073709551616) (some (UInt64.ofNat k)) none).bind
    fun a => some [a]) = _
  rw [e]
  rfl

theorem regImm (h : look ρ r = some x) (hk : k < 2^64) :
    sources ρ [.reg r,.imm k] = some [x,u k] := by
  change (look ρ r).bind (fun a => (sources ρ [.imm k]).map (a :: ·)) = _
  rw [h,imm hk]
  rfl

theorem regImmReg {s : ℕ} {y : UInt64}
    (h : look ρ r = some x) (hk : k < 2^64) (g : look ρ s = some y) :
    sources ρ [.reg r,.imm k,.reg s] = some [x,u k,y] := by
  have e : sources ρ [.reg s] = some [y] := by
    change (look ρ s).bind (fun c => (sources ρ []).map (c :: ·)) = _
    rw [g]
    rfl
  have ok : Nat.blt k 18446744073709551616 = true := Nat.blt_eq.mpr hk
  change (look ρ r).bind (fun a => ((cond (Nat.blt k 18446744073709551616)
    (some (UInt64.ofNat k)) none).bind fun c => (sources ρ [.reg s]).map (c :: ·)).map (a :: ·)) = _
  rw [h,ok,e]
  rfl

theorem step (hk : k < 2^64) (hv : look ρ a = some x)
    (val : eval op [x,u k] = some v)
    (next : evaluate inPlace e R M N xs ((d,v)::ρ) vs ws Q) :
    evaluate inPlace e R M N ((none,.alu op d [.reg a,.imm k])::xs) ρ vs ws Q := by
  apply alu _ next
  rw [regImm hv hk]
  exact val

theorem add (hk : k < 2^64) (hv : look ρ a = some x)
    (next : evaluate inPlace e R M N xs ((d,x+u k)::ρ) vs ws Q) :
    evaluate inPlace e R M N ((none,.alu (.add 64) d [.reg a,.imm k])::xs) ρ vs ws Q := by
  exact step hk hv rfl next

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Immediate

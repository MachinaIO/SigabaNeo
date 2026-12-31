import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetIntervalModel
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetReciprocalCode

/-!
# The filter endpoints of gadget_kernel: code and frame

Instructions 288 to 301 of gadget_kernel compute the endpoint words of the lift into
registers 255 and 257. Instructions 2745 to 2758 compute the endpoint words of a digit
into registers 2463 and 2465. The first block writes registers 244 to 257 only and the
second one registers 2452 to 2465 only. The proofs read the instructions through
`LiftCode` and `DigitCode`, which hold for every instruction list that carries the same
instructions at the same positions.

Both blocks take their four operands from any register list that holds them and keep
that list whole, because none of its registers is written.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Interval
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec Lachesis.Float
open SigabaNeo.Lattices.GPU.Trapdoor
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst (convertOp)
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Reciprocal (scale64)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {C : List PInstr} {ρ : SymRegs}

/-! ## The instructions -/

/-- Instructions 288 to 301 of gadget_kernel. -/
def liftSegment : List PInstr :=
  [(none,.alu (convertOp .rm) 244 [.reg 243]),
   (none,.alu (Double.PTX.alu .mul .rn) 245 [.reg 244,.imm scale64]),
   (none,.alu (convertOp .rm) 246 [.reg 242]),
   (none,.alu (Double.PTX.alu .add .rm) 247 [.reg 245,.reg 246]),
   (none,.alu (Double.PTX.alu .mul .rn) 248 [.reg 247,.imm scale4]),
   (none,.alu (convertOp .rp) 249 [.reg 243]),
   (none,.alu (Double.PTX.alu .mul .rn) 250 [.reg 249,.imm scale64]),
   (none,.alu (convertOp .rp) 251 [.reg 242]),
   (none,.alu (Double.PTX.alu .add .rp) 252 [.reg 250,.reg 251]),
   (none,.alu (Double.PTX.alu .mul .rn) 253 [.reg 252,.imm scale4]),
   (none,.alu (Double.PTX.alu .mul .rm) 254 [.reg 248,.reg 248]),
   (none,.alu (Double.PTX.alu .mul .rm) 255 [.reg 254,.reg 177]),
   (none,.alu (Double.PTX.alu .mul .rp) 256 [.reg 253,.reg 253]),
   (none,.alu (Double.PTX.alu .mul .rp) 257 [.reg 256,.reg 185])]

/-- Instructions 2745 to 2758 of gadget_kernel. -/
def digitSegment : List PInstr :=
  [(none,.alu (convertOp .rm) 2452 [.reg 2451]),
   (none,.alu (Double.PTX.alu .mul .rn) 2453 [.reg 2452,.imm scale64]),
   (none,.alu (convertOp .rm) 2454 [.reg 2450]),
   (none,.alu (Double.PTX.alu .add .rm) 2455 [.reg 2453,.reg 2454]),
   (none,.alu (Double.PTX.alu .mul .rn) 2456 [.reg 2455,.imm scale4]),
   (none,.alu (convertOp .rp) 2457 [.reg 2451]),
   (none,.alu (Double.PTX.alu .mul .rn) 2458 [.reg 2457,.imm scale64]),
   (none,.alu (convertOp .rp) 2459 [.reg 2450]),
   (none,.alu (Double.PTX.alu .add .rp) 2460 [.reg 2458,.reg 2459]),
   (none,.alu (Double.PTX.alu .mul .rn) 2461 [.reg 2460,.imm scale4]),
   (none,.alu (Double.PTX.alu .mul .rm) 2462 [.reg 2456,.reg 2456]),
   (none,.alu (Double.PTX.alu .mul .rm) 2463 [.reg 2462,.reg 2398]),
   (none,.alu (Double.PTX.alu .mul .rp) 2464 [.reg 2461,.reg 2461]),
   (none,.alu (Double.PTX.alu .mul .rp) 2465 [.reg 2464,.reg 2392])]

/-- The instruction list carries the lift endpoints at instructions 288 to 301. -/
def LiftCode (C : List PInstr) : Prop := (C.drop 288).take 14 = liftSegment

/-- The instruction list carries the digit endpoints at instructions 2745 to 2758. -/
def DigitCode (C : List PInstr) : Prop := (C.drop 2745).take 14 = digitSegment

/-- The compiled gadget_kernel carries its own lift endpoints. -/
theorem lift_code : LiftCode gadget_kernel.body := rfl

/-- The compiled gadget_kernel carries its own digit endpoints. -/
theorem digit_code : DigitCode gadget_kernel.body := rfl

/-- Read one instruction of the lift endpoints. -/
theorem LiftCode.get (K : LiftCode C) {pc : ℕ} {x : PInstr}
    (h : liftSegment[pc - 288]? = some x) (hp : 288 ≤ pc := by decide) : C[pc]? = some x := by
  rw [← K,List.getElem?_take] at h
  split at h
  · rw [List.getElem?_drop] at h
    rwa [show 288 + (pc - 288) = pc by omega] at h
  · cases h

/-- Read one instruction of the digit endpoints. -/
theorem DigitCode.get (K : DigitCode C) {pc : ℕ} {x : PInstr}
    (h : digitSegment[pc - 2745]? = some x) (hp : 2745 ≤ pc := by decide) :
    C[pc]? = some x := by
  rw [← K,List.getElem?_take] at h
  split at h
  · rw [List.getElem?_drop] at h
    rwa [show 2745 + (pc - 2745) = pc by omega] at h
  · cases h

/-! ## The frame -/

/-- Operands that a register list already holds add nothing in front of it. -/
theorem front : ∀ {ins : SymRegs}, Live ρ ins →
    ∀ r v, look (ins ++ ρ) r = some v → look ρ r = some v
  | [], _, _, _, k => k
  | (a,x) :: rest, h, r, v, k => by
    change look ((a,x)::(rest ++ ρ)) r = some v at k
    unfold look at k
    cases e : Nat.beq a r <;> rw [e] at k
    · exact front h.2 r v k
    · obtain rfl := Nat.eq_of_beq_eq_true e
      cases k
      exact h.1

/-- Operands that a register list already holds hide nothing behind them. -/
theorem behind : ∀ {ins : SymRegs}, Live ρ ins →
    ∀ r v, look ρ r = some v → look (ins ++ ρ) r = some v
  | [], _, _, _, k => k
  | (a,x) :: rest, h, r, v, k => by
    change look ((a,x)::(rest ++ ρ)) r = some v
    unfold look
    cases e : Nat.beq a r
    · exact behind h.2 r v k
    · obtain rfl := Nat.eq_of_beq_eq_true e
      exact h.1.symm.trans k

/-- A common prefix preserves an inclusion of register lists. -/
theorem above {σ τ : SymRegs} (h : ∀ r v, look σ r = some v → look τ r = some v) :
    ∀ (live : SymRegs) r v, look (live ++ σ) r = some v → look (live ++ τ) r = some v
  | [], r, v, k => h r v k
  | (a,x) :: rest, r, v, k => by
    change look ((a,x)::(rest ++ σ)) r = some v at k
    change look ((a,x)::(rest ++ τ)) r = some v
    unfold look at k ⊢
    cases e : Nat.beq a r <;> rw [e] at k
    · exact above h rest r v k
    · exact k

/-- Put operands that the register list holds in front of it. -/
theorem focus {pc : ℕ} {y : Thread} {ins : SymRegs} (hy : Abs y pc ρ) (hl : Live ρ ins) :
    Abs y pc (ins ++ ρ) := hy.sub (front hl)

/-- Drop the operands again below the results. -/
theorem settle {pc : ℕ} {y : Thread} {live ins : SymRegs}
    (hy : Abs y pc (live ++ (ins ++ ρ))) (hl : Live ρ ins) : Abs y pc (live ++ ρ) :=
  hy.sub (above (behind hl) live)

/-- The operands stay outside the written registers when the whole list does. -/
theorem outer {lo hi : ℕ} {ins : SymRegs} (hρ : ∀ x ∈ ρ, x.1 < lo ∨ hi < x.1)
    (hn : ∀ r ∈ ins.map Prod.fst, r < lo ∨ hi < r) :
    ∀ x ∈ ins ++ ρ, x.1 < lo ∨ hi < x.1 :=
  fun x hx => (List.mem_append.mp hx).elim (fun m => hn x.1 (List.mem_map_of_mem m)) (hρ x)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Interval

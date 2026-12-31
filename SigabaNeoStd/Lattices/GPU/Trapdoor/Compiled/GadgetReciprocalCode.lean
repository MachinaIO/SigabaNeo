import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetReciprocalModel
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeGadgetDefs

/-!
# The directed reciprocals of gadget_kernel: code and frame

Instructions 197 to 216 of gadget_kernel compute the reciprocal pair of the lift into
registers 177 and 185. Instructions 2666 to 2678 compute the reciprocal pair of a digit
into registers 2398 and 2392. The first block writes registers 166 to 185 only and the
second one registers 2386 to 2398 only. The proofs read the instructions through
`LiftCode` and `DigitCode`, which hold for every instruction list that carries the same
instructions at the same positions.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Reciprocal
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec Lachesis.Float
open SigabaNeo.Lattices.GPU.Trapdoor
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst (convertOp)
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP (look_mem)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

variable {C : List PInstr} {ρ σ : SymRegs} {lo hi : ℕ}

/-! ## The instructions -/

/-- Instructions 197 to 216 of gadget_kernel. -/
def liftSegment : List PInstr :=
  [(none,.alu .mov 166 [.imm 0]),
   (none,.alu (convertOp .rp) 167 [.reg 166]),
   (none,.alu (Double.PTX.alu .mul .rn) 168 [.reg 167,.imm scale64]),
   (none,.alu .mov 169 [.imm liftNorm]),
   (none,.alu (convertOp .rp) 170 [.reg 169]),
   (none,.alu (Double.PTX.alu .add .rp) 171 [.reg 168,.reg 170]),
   (none,.alu .mov 172 [.imm 1]),
   (none,.alu (convertOp .rp) 173 [.reg 172]),
   (none,.alu (Double.PTX.alu .add .rp) 174 [.reg 168,.reg 173]),
   (none,.alu (Double.PTX.alu .mul .rp) 175 [.reg 171,.reg 174]),
   (none,.alu .mov 176 [.imm oneWord]),
   (none,.alu (Double.PTX.alu .div .rm) 177 [.reg 176,.reg 175]),
   (none,.alu (convertOp .rm) 178 [.reg 166]),
   (none,.alu (Double.PTX.alu .mul .rn) 179 [.reg 178,.imm scale64]),
   (none,.alu (convertOp .rm) 180 [.reg 169]),
   (none,.alu (Double.PTX.alu .add .rm) 181 [.reg 179,.reg 180]),
   (none,.alu (convertOp .rm) 182 [.reg 172]),
   (none,.alu (Double.PTX.alu .add .rm) 183 [.reg 179,.reg 182]),
   (none,.alu (Double.PTX.alu .mul .rm) 184 [.reg 181,.reg 183]),
   (none,.alu (Double.PTX.alu .div .rp) 185 [.reg 176,.reg 184])]

/-- Instructions 2666 to 2678 of gadget_kernel. -/
def digitSegment : List PInstr :=
  [(none,.alu (convertOp .rm) 2386 [.reg 2260]),
   (none,.alu (Double.PTX.alu .add .rm) 2387 [.reg 179,.reg 2386]),
   (none,.alu (convertOp .rm) 2388 [.reg 2256]),
   (none,.alu (Double.PTX.alu .add .rm) 2389 [.reg 179,.reg 2388]),
   (none,.alu (Double.PTX.alu .mul .rm) 2390 [.reg 2389,.reg 2387]),
   (none,.alu .mov 2391 [.imm oneWord]),
   (none,.alu (Double.PTX.alu .div .rp) 2392 [.reg 2391,.reg 2390]),
   (none,.alu (convertOp .rp) 2393 [.reg 2260]),
   (none,.alu (Double.PTX.alu .add .rp) 2394 [.reg 168,.reg 2393]),
   (none,.alu (convertOp .rp) 2395 [.reg 2256]),
   (none,.alu (Double.PTX.alu .add .rp) 2396 [.reg 168,.reg 2395]),
   (none,.alu (Double.PTX.alu .mul .rp) 2397 [.reg 2396,.reg 2394]),
   (none,.alu (Double.PTX.alu .div .rm) 2398 [.reg 2391,.reg 2397])]

/-- The instruction list carries the lift reciprocals at instructions 197 to 216. -/
def LiftCode (C : List PInstr) : Prop := (C.drop 197).take 20 = liftSegment

/-- The instruction list carries the digit reciprocals at instructions 2666 to 2678. -/
def DigitCode (C : List PInstr) : Prop := (C.drop 2666).take 13 = digitSegment

/-- The compiled gadget_kernel carries its own lift reciprocals. -/
theorem lift_code : LiftCode gadget_kernel.body := rfl

/-- The compiled gadget_kernel carries its own digit reciprocals. -/
theorem digit_code : DigitCode gadget_kernel.body := rfl

/-- Read one instruction of the lift reciprocals. -/
theorem LiftCode.get (K : LiftCode C) {pc : ℕ} {x : PInstr}
    (h : liftSegment[pc - 197]? = some x) (hp : 197 ≤ pc := by decide) : C[pc]? = some x := by
  rw [← K,List.getElem?_take] at h
  split at h
  · rw [List.getElem?_drop] at h
    rwa [show 197 + (pc - 197) = pc by omega] at h
  · cases h

/-- Read one instruction of the digit reciprocals. -/
theorem DigitCode.get (K : DigitCode C) {pc : ℕ} {x : PInstr}
    (h : digitSegment[pc - 2666]? = some x) (hp : 2666 ≤ pc := by decide) :
    C[pc]? = some x := by
  rw [← K,List.getElem?_take] at h
  split at h
  · rw [List.getElem?_drop] at h
    rwa [show 2666 + (pc - 2666) = pc by omega] at h
  · cases h

/-! ## The frame -/

/-- Registers outside `lo` to `hi` are untouched. -/
def Keep (lo hi : ℕ) (σ ρ : SymRegs) :=
  ∀ r v, (r < lo ∨ hi < r) → look ρ r = some v → look σ r = some v

theorem Keep.nil (lo hi : ℕ) (ρ : SymRegs) : Keep lo hi ρ ρ := fun _ _ _ h => h

theorem Keep.cons {d : ℕ} {w : UInt64} (hd : lo ≤ d ∧ d ≤ hi) (h : Keep lo hi σ ρ) :
    Keep lo hi ((d,w)::σ) ρ := by
  intro r v hr k
  have ne : Nat.beq d r = false := by
    cases e : Nat.beq d r
    · rfl
    · have := Nat.eq_of_beq_eq_true e
      omega
  rw [look,ne]
  exact h r v hr k

/-- Keep the listed live registers and the untouched outer registers. -/
theorem trim {pc : ℕ} {y : Thread} (hy : Abs y pc σ) (live : SymRegs) (hl : Live σ live)
    (hf : Keep lo hi σ ρ) (hρ : ∀ a ∈ ρ, a.1 < lo ∨ hi < a.1) :
    Abs y pc (live ++ ρ) := by
  refine hy.sub ?_
  induction live with
  | nil =>
    intro r v k
    obtain ⟨a,ha,rfl⟩ := look_mem k
    exact hf _ v (hρ a ha) k
  | cons a rest ih =>
    obtain ⟨b,x⟩ := a
    intro r v k
    change look ((b,x)::(rest ++ ρ)) r = some v at k
    unfold look at k
    cases e : Nat.beq b r <;> rw [e] at k
    · exact ih hl.2 r v k
    · obtain rfl := Nat.eq_of_beq_eq_true e
      cases k
      exact hl.1

/-- Discharge `Keep` for a register list built inside the written interval. -/
macro "reciprocal_keep" : tactic =>
  `(tactic| repeat (first | exact Keep.nil _ _ _ | refine Keep.cons (by decide) ?_))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget.Reciprocal

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionFPRun
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionConvertWords
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecodeWhiteDefs
import SigabaNeoStd.Lattices.GPU.Trapdoor.Normal

/-!
# The binary64 filter of white_kernel: code and frame

Instructions 54 to 155 of white_kernel convert the candidate magnitude to the two
endpoint words, evaluate `Double.PTX.test` at the candidate bucket and prepare the
operands of the first ballot. The radix changes only the scale `2^-(22+sh)` of the
conversion, where `sh` is its shift. The proofs of this block read the instructions
through `Code`, which holds for every instruction list that carries the same 102
instructions at the same positions. Registers outside 52 to 146 are untouched.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Filter
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst.FP (look_mem)

set_option maxRecDepth 8192
set_option maxHeartbeats 4000000

variable {C : List PInstr} {ρ σ : SymRegs} {sh : ℕ}

/-- A multiplication by the binary64 word of `2^-(22+sh)`. -/
def rescale (sh : ℕ) : PInstr → PInstr
  | (g,.alu o d [a,_]) => (g,.alu o d [a,.imm (Double.PTX.inverseBits (22+sh))])
  | i => i

/-- Instructions 54 to 155 of white_kernel at shift `sh`. -/
def segment (sh : ℕ) : List PInstr :=
  match (white_kernel.body.drop 54).take 102 with
  | a::b::c::d::rest => a::rescale sh b::c::rescale sh d::rest
  | l => l

/-- The instruction list carries the filter of white_kernel at instructions 54 to 155. -/
def Code (sh : ℕ) (C : List PInstr) : Prop := (C.drop 54).take 102 = segment sh

/-- The compiled white_kernel carries its own filter. -/
theorem white_code : Code 0 white_kernel.body := rfl

/-- Read one instruction of the filter. -/
theorem Code.get (K : Code sh C) {pc : ℕ} {x : PInstr} (h : (segment sh)[pc - 54]? = some x)
    (hp : 54 ≤ pc := by decide) : C[pc]? = some x := by
  rw [← K,List.getElem?_take] at h
  split at h
  · rw [List.getElem?_drop] at h
    rwa [show 54 + (pc - 54) = pc by omega] at h
  · cases h

/-- Registers outside 52 to 146 are untouched by instructions 54 to 155. -/
def Keep (σ ρ : SymRegs) :=
  ∀ r v, (r < 52 ∨ 146 < r) → look ρ r = some v → look σ r = some v

theorem Keep.nil (ρ : SymRegs) : Keep ρ ρ := fun _ _ _ h => h

theorem Keep.cons {d : ℕ} {w : UInt64} (hd : 52 ≤ d ∧ d ≤ 146) (h : Keep σ ρ) :
    Keep ((d,w)::σ) ρ := by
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
    (hf : Keep σ ρ) (hρ : ∀ a ∈ ρ, a.1 < 52 ∨ 146 < a.1) : Abs y pc (live ++ ρ) := by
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

/-- Discharge `Keep` for a register list built by instructions 54 to 155. -/
macro "white_keep" : tactic =>
  `(tactic| repeat (first | exact Keep.nil _ | refine Keep.cons (by decide) ?_))

/-- The inputs of the filter: the candidate magnitude in register 50, the bucket in
register 38 and the coin prefix in register 40, above the registers that are kept. -/
def inputs (d b p : ℕ) (ρ : SymRegs) : SymRegs := (50,u d)::(38,u b)::(40,u p)::ρ

/-- The three input registers are below the written registers. -/
theorem low {d b p : ℕ} (hρ : ∀ a ∈ ρ, a.1 < 52 ∨ 146 < a.1) :
    ∀ a ∈ inputs d b p ρ, a.1 < 52 ∨ 146 < a.1 := by
  intro a ha
  simp only [inputs,List.mem_cons] at ha
  rcases ha with rfl | rfl | rfl | ha
  · exact Or.inl (by decide : 50 < 52)
  · exact Or.inl (by decide : 38 < 52)
  · exact Or.inl (by decide : 40 < 52)
  · exact hρ a ha

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White.Filter

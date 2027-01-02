import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MacOps

/-!
# Running the unrolled products on the decoded instruction list

The checker consumes the exact interval of instructions. Only assignments
in the permitted register range can succeed. The rest of the registers
and all memory are preserved.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Mac
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1900000

set_option exponentiation.threshold 512

variable {p : Shape} {d : Data p} {s : Thread}

variable {ρ σ : File} {T : Type} {P : Machine T} {t : T} {R : WriteSet}
  {M N : Mem} {permit : Reg → Bool} {k : ℕ} {C : List PInstr}

open PtxSym.Block.Straight (find)

private theorem sound : Straight.Sound (op p) (value d) 0 := by
  intro s ρ o args v h e ok
  have hs : Straight.shift 0 = id := by funext a;cases a <;> simp [Straight.shift]
  have h' : Tracks d s ρ := by simpa [Straight.Tracks,Tracks] using h
  rw [hs,List.map_id]
  exact h'.sound e ok

def matchesFile (ρ : File) : File → Bool
  | [] => true
  | (r,v)::σ => decide (find ρ r = some v) && matchesFile ρ σ

/-- All entries demanded at the end of the segment are justified, even if
a register is requested more than once. -/
def Reads (d : Data p) (s : Thread) (σ : File) :=
  ∀ r v, (r,v) ∈ σ → s.regs r = some (value d v)

theorem Reads.tracks (h : Reads d s σ) : Tracks d s σ := by
  have h' : Straight.Reads (value d) 0 s σ := by simpa [Reads,Straight.Reads] using h
  simpa [Straight.Tracks,Tracks] using h'.tracks

theorem Tracks.reads (h : Tracks d s ρ) (ok : matchesFile ρ σ = true) : Reads d s σ := by
  intro a b e
  induction σ with
  | nil => cases e
  | cons u σ ih =>
    rcases u with ⟨r,v⟩
    rw [matchesFile,Bool.and_eq_true,decide_eq_true_eq] at ok
    rcases List.mem_cons.mp e with e|e
    · cases e
      exact h _ _ ok.1
    · exact ih ok.2 e

def verifies (p : Shape) (permit : Reg → Bool) (C : List PInstr) (pc k : ℕ) (ρ σ : File) :=
  (Straight.scan (op p) permit k (C.drop pc) ρ).any fun f => matchesFile f σ

theorem verified {pc : ℕ} (h : Tracks d s ρ) (safe : s.fault = false) (line : s.pc = pc)
    (hc : (P.env t).code = C) (ok : verifies p permit C pc k ρ σ = true) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧ z.pc = pc+k ∧
      Reads d z σ ∧ ∀ a, permit a = false → z.regs a = s.regs a := by
  unfold verifies at ok
  cases hr : Straight.scan (op p) permit k (C.drop pc) ρ <;> rw [hr] at ok
  · contradiction
  rename_i finalFile
  subst pc
  have h' : Straight.Tracks (value d) 0 s ρ := by simpa [Straight.Tracks,Tracks] using h
  have site : Straight.At 0 (C.drop s.pc) (P.env t).code s.pc k := by
    rw [hc]; exact Straight.localAt _ _ _
  obtain ⟨z,path,hz,loc,endRegs,frame⟩ :=
    Straight.scan_sound (R := R) (M := M) (N := N) sound h' safe site hr
  have e : Tracks d z finalFile := by simpa [Straight.Tracks,Tracks] using endRegs
  refine ⟨z,path,hz,loc,e.reads ok,fun a ha => frame a ?_⟩
  intro i hi
  rw [Nat.zero_add]
  rintro rfl
  simp [ha] at hi

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Mac

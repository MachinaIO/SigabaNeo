import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffSteps
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffALU

/-!
# Negating the rounded product and entering the first square
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 3800000

open PtxSym.Block.Straight
open Mac (Site)

set_option exponentiation.threshold 1024

variable {T : Type} {P : Machine T} {t : T} {R : WriteSet}
  {M N : Mem} {c : Site} {C : List PInstr} {s : Thread}

def scaledReg (i : ℕ) : Reg := if i = 0 then 422 else if i = 7 then 421 else 380+6*i

def scaled (w : ℕ → ℕ) : Straight.File ℕ :=
  (425,top w)::cells 8 scaledReg (sum w)

private def column (w : ℕ → ℕ) : ℕ → ℕ
  | 0 => (AluOp.neg 64).apply [(AluOp.cvt 64 32 false).apply [sum w 0]]
  | k+1 => (AluOp.sub 64).apply [(AluOp.shr 64 true).apply [column w k,63],
      (AluOp.cvt 64 32 false).apply [sum w (k+1)]]

private theorem column_eq (w : ℕ → ℕ) (i : ℕ) : column w i = acc w i := by
  induction i with
  | zero => exact (acc_zero_ptx w).symm
  | succ i ih => rw [column,ih,← acc_succ_ptx]

private def result (w : ℕ → ℕ) (i : ℕ) : ℕ :=
  let v := (AluOp.add 64).apply [top w,(AluOp.shr 64 true).apply [column w 7,63]]
  if i < 8 then column w i else if i = 8 then v else (AluOp.shr 64 true).apply [v,63]

private theorem result_eq (w : ℕ → ℕ) : result w = limb w := by
  funext i
  unfold result limb
  simp only [column_eq,← high_ptx,← sign_alu]

private def first (v : ℕ → ℕ) : Straight.File ℕ :=
  (479,0)::cells 14 (fun i => (⟨0,0⟩ : Site).limb i) v

private theorem seed_steps (w : ℕ → ℕ) :
    Segment 458 31 (scaled w) (first (result w)) :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,trivial⟩

theorem seed {w : ℕ → ℕ} {r : ℕ} (code : Regions c C) (hc : (P.env t).code = C)
    (hw : Product r w) (h : Ready c s 458 (scaled w)) :
    ∃ z, Lane P t R M N s z blank ∧ z.fault = false ∧ z.pc = c.entryPc+489 ∧
      z.regs c.counter = some 0 ∧ c.Words z (Fixed.initial r) ∧ Keep c s z := by
  obtain ⟨z,path,⟨safe,line,out⟩,keep⟩ := code.initial.run
    (R := R) (M := M) (N := N) hc (seed_steps w) h
  rw [first,Known,known_cells,result_eq] at out
  refine ⟨z,path,safe,line,out.1,Mac.Site.Words.initial hw ?_,keep⟩
  intro i hi
  simpa [Mac.Site.limb] using out.2 i hi

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff

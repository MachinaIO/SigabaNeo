import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffChain
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.CutoffOutput
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.MacLoop

/-!
# Correctness of the common inlined cutoff, including both early exits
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

structure Code (c : Site) (C : List PInstr) : Prop where
  products : c.checked C = true
  control : c.Control C
  regions : Regions c C

private theorem scale {r : ℕ} (code : Code c C) (hc : (P.env t).code = C)
    (h : Ready c s 40 (unpacked (Fixed.word r))) :
    ∃ z w, Lane P t R M N s z blank ∧ Product r w ∧ Ready c z 458 (scaled w) ∧ Keep c s z := by
  obtain ⟨a,inc,⟨ha,pc,regs⟩,preserve⟩ :=
    Increment.chain (R := R) (M := M) (N := N) (m := false) (p := Fixed.word r)
      code.regions hc (fun i _ => Fixed.word_lt _ i) h
  rw [Increment.completed,known_append,known_cells] at regs
  have inputs : ∀ i < 8, a.regs (c.qWord i) = some (Fixed.word (Fixed.add 8 r 1) i) := by
    intro i hi
    simpa [Increment.target,Mac.Site.qWord,Increment.sum_word r hi] using regs.2 i hi
  obtain ⟨u,w,mul,hu,loc,hw,out,frame⟩ :=
    c.scale_run (R := R) (M := M) (N := N) code.products hc ha pc inputs
  have step : Ready c u (Increment.offset true 0) (Increment.before true w 0) := by
    refine ⟨hu,loc,?_⟩
    rw [Increment.before,known_cells]
    intro i hi
    simpa [Increment.source,Mac.Site.piWord] using out i hi
  obtain ⟨z,second,hz,keep⟩ :=
    Increment.chain (R := R) (M := M) (N := N) code.regions hc (fun _ hi => hw.lt hi) step
  have hold : Keep c a u := fun i hi =>
    frame i (hi.trans_le (Nat.add_le_add_left (by decide : 36 ≤ 126) _))
  exact ⟨z,w,inc.before (mul.before second),hw,hz,preserve.trans (hold.trans keep)⟩

/-- From the byte-valued parameters of `cutoff` through the last ALU
instruction before return-value unpacking. No reads from memory, no
scheduling assumptions and no condition on the quotient argument. -/
theorem execute {r bucket : ℕ} (code : Code c C) (hc : (P.env t).code = C)
    (hk : bucket ≤ 31) (h : Ready c s 0 (arguments r ++ bytes 32 bucket)) :
    ∃ z, Lane P t R M N s z blank ∧
      Ready c z 1383 (returned (Fixed.word (Fixed.cutoff r bucket))) ∧ Keep c s z := by
  rcases h with ⟨safe,pc,args⟩
  rw [known_append] at args
  obtain ⟨a,entryPath,f₀,ha⟩ :=
    enter (R := R) (M := M) (N := N) r code.regions hc ⟨safe,pc,args.1⟩
  by_cases large : 64 ≤ Fixed.word r 7
  · rw [ite_eq_left large] at ha
    rw [Fixed.cutoff,ite_eq_left large]
    have zero : Fixed.word 0 = fun _ => 0 := by funext i;simp [Fixed.word]
    rw [zero]
    exact ⟨a,entryPath,ha,f₀⟩
  rw [ite_eq_right large] at ha
  obtain ⟨u,w,scalePath,hw,hu,f₁⟩ := scale (R := R) (M := M) (N := N) code hc ha
  obtain ⟨v,seedPath,sv,loc,start,initial,f₂⟩ :=
    seed (R := R) (M := M) (N := N) code.regions hc hw hu
  obtain ⟨y,squares,sy,here,words,pre⟩ :=
    c.loop (R := R) (M := M) (N := N) code.products code.control hc sv loc start initial
  have f₃ : Keep c v y := fun i hi =>
    pre i (hi.trans_le (Nat.add_le_add_left (by decide : 36 ≤ 454) _))
  have g := ((f₀.trans f₁).trans f₂).trans f₃
  obtain ⟨z,packPath,out,f₄⟩ := pack_run (R := R) (M := M) (N := N)
    code.regions hc sy here words hk (g.bucket args.2)
  rw [Fixed.cutoff,ite_eq_right large]
  exact ⟨z,entryPath.before (scalePath.before (seedPath.before (squares.before packPath))),
    out,g.trans f₄⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Cutoff

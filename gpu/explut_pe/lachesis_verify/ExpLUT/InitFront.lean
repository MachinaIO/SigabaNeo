import ExpLUT.InitSetup

/-! Checked setup entry through selection of the source row. The low
projection is loaded on the left path. The right path enters accumulator
initialization without touching global storage. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Setup
def continuePC (b : Bool) (i : Nat) :=
  if i < (mode b).rows then joinPC b else right b
def cost (b : Bool) (i : Nat) :=
  (mode b).prologue.length+1+spent b i+(if i < (mode b).rows then width b+4 else 0)

theorem prefix_run {l : Lane} {m : Bytes} {b : Bool}
    {x : Nat → Nat} {q : Nat} {fuel : Nat}
    (modeEq : l.a = mode b)
    (code : Static b l.body) (fits : l.p.fits) (fr : Fresh m) (act : l.i < l.a.n)
    (data : l.i < (mode b).rows → Source l b m x q)
    (budget : 144 ≤ fuel) :
    ∃ g : Replay.Frame, g.pc = continuePC b l.i ∧ ready b l.p l.i (regs (l.w m) g) ∧
      (l.i < (mode b).rows → Loaded b x q (regs (l.w m) g)) ∧
      run (l.w m) fuel {pc := 0} = run (l.w m) (fuel-cost b l.i) g := by
  have template : Template l.a l.body := modeEq.symm ▸ code.launch
  obtain ⟨f,entry,_,exec⟩ := active (h := l.h) (out := l.out)
    template.guard fits fr act (by omega : 26 ≤ fuel)
  change l.a.Entry l.p l.i (l.w m) f at entry
  change run (l.w m) fuel {pc := 0} = run (l.w m) (fuel-(l.a.prologue.length+1)) f at exec
  rw [modeEq] at entry exec
  have n : l.i < (mode b).n := modeEq ▸ act
  obtain ⟨z,pcz,readyz,step⟩ := fork (w := l.w m) code entry n
  let t := fuel-((mode b).prologue.length+1)
  have room : t ≥ spent b l.i + (width b+4) := by
    have := (mode b).budget
    have wid : width b ≤ 112 := by cases b <;> decide
    unfold t spent
    split <;> omega
  specialize step (t-spent b l.i)
  rw [Nat.sub_add_cancel (by omega)] at step
  have runZ := exec.trans step
  by_cases row : l.i < (mode b).rows
  · rw [pc,ite_eq_left row] at pcz
    obtain ⟨g,pg,rg,vals,path⟩ := leftRun code act pcz readyz (data row)
    specialize path (fuel-cost b l.i)
    rw [show fuel-cost b l.i+(width b+4) = t-spent b l.i by
          unfold cost; rw [ite_eq_left row]; unfold t at *; omega] at path
    exact ⟨g,by simpa [continuePC,row] using pg,rg,fun _ => vals,runZ.trans path⟩
  · refine ⟨z,by simpa [pc,continuePC,row] using pcz,readyz,fun h => False.elim (row h),?_⟩
    rw [cost,ite_eq_right row,Nat.add_zero,← Nat.sub_sub]
    exact runZ
end Setup
end ExpLUT.InitPTX

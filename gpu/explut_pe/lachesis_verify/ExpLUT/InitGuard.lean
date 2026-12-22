import ExpLUT.InitLead0
import ExpLUT.InitLead1
import ExpLUT.InitLead2
import ExpLUT.InitLead3
import ExpLUT.InitLead4
import ExpLUT.InitLead5
import ExpLUT.InitLead6
import ExpLUT.InitLead7

/-! From actual launch bytes to the first active PC, or a completed, silent
padding lane. These results use the same sparse replay as Checked.serial. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

variable {a : Mode} {p : Args} {body : Code} {h : Heap} {out : List PEArray}
  {i : Nat} {m : Bytes} {stop fuel : Nat}

def Mode.Entry (a : Mode) (p : Args) (i : Nat) (w : World) (g : Replay.Frame) :=
  g.pc = a.prologue.length + 1 ∧ regs w g = a.after p i w.e.initial

def Mode.Matches (a : Mode) (body : Code) (stop : Nat) :=
  body.take (a.head stop).length = a.head stop ∧ body[stop]? = some (none,.exit)

theorem prologue {w : World} (r : RF) (args : ABI a p w) (hi : i < 2^31) :
    Block w (seeded r i) a.prologue (a.after p i r) := by
  rcases a with ⟨t,b⟩
  cases t <;> cases b
  · exact lead0 r args hi
  · exact lead1 r args hi
  · exact lead2 r args hi
  · exact lead3 r args hi
  · exact lead4 r args hi
  · exact lead5 r args hi
  · exact lead6 r args hi
  · exact lead7 r args hi

theorem guardRun (code : a.Matches body stop) (fits : p.fits) (fr : Fresh m)
    (inside : i < (a.n+31)/32*32) :
    let w := a.world p body h out i m
    ∃ g, a.Entry p i w g ∧ regs w g (a.flag-1) = some i ∧
      ∀ n, run w (n+(a.prologue.length+1)) {pc := w.e.entry} =
        run w n (if i < a.n then g else {g with pc := stop}) := by
  let w := a.world p body h out i m
  let f : Replay.Frame := {pc := w.e.entry}
  obtain ⟨h0,h1,h2⟩ := launch (p := p) (body := body) (h := h) (out := out) (m := m) inside
  have start : regs w f = seeded w.e.initial i := by
    have eq : regs w f = w.e.initial := by
      funext d; simp [regs,f,Replay.Frame.view]
    rw [eq]
    funext d
    by_cases z : d = 0
    · subst d; exact h0
    by_cases o : d = 1
    · subst d; exact h1
    by_cases t : d = 2
    · subst d; exact h2
    simp [seeded,put,z,o,t]
  have hi : i < 2^31 := by have := a.size.2; omega
  let suffix := body.drop (a.head stop).length
  have head : w.e.code.drop f.pc = a.prologue ++ ((some (a.flag,true),.bra stop) :: suffix) := by
    change body.drop 0 = _
    have eq := List.take_append_drop (a.head stop).length body
    rw [code.1,Mode.head,List.append_assoc] at eq
    exact eq.symm
  have argOK : ABI a p w := abi fits fr
  obtain ⟨g,rg,pc,rest,replay⟩ := prologue _ argOK hi f _ start head
  have flag : regs w g a.flag = some (decide (a.n ≤ i)).toNat := rg ▸ a.after_flag p i _
  have step (n : Nat) := branch (n := n) (w := w) (access rest).1 flag
  have atPC : g.pc = a.prologue.length := pc.trans (Nat.zero_add _)
  refine ⟨g.adv,⟨congrArg Nat.succ atPC,rg⟩,?_,?_⟩
  · change regs w g (a.flag-1) = _
    rw [rg,a.after_index]
  intro n
  change run w (n+(a.prologue.length+1)) f = run w n _
  rw [show n+(a.prologue.length+1) = (n+1)+a.prologue.length by omega,replay,step]
  by_cases active : i < a.n
  · rw [ite_eq_right (by simp [Nat.not_le.mpr active]),ite_eq_left active]
  · rw [ite_eq_left (by simp [Nat.le_of_not_lt active]),ite_eq_right active]; rfl

theorem padding (code : a.Matches body stop) (fits : p.fits) (fr : Fresh m)
    (inside : i < (a.n+31)/32*32) (pad : a.n ≤ i) (room : 26 ≤ fuel) :
    let w := a.world p body h out i m
    ∃ g, run w fuel {pc := w.e.entry} = some ⟨g,m⟩ ∧ g.pc = body.length := by
  let w := a.world p body h out i m
  obtain ⟨g,_,_,step⟩ := guardRun (h := h) (out := out) code fits fr inside
  let n := fuel-(a.prologue.length+2)
  have eq : fuel = (n+1)+(a.prologue.length+1) := by
    have := a.budget
    unfold n
    omega
  have exit : w.e.code[({g with pc := stop} : Replay.Frame).pc]? = some (none,.exit) := code.2
  specialize step (n+1)
  rw [ite_eq_right (Nat.not_lt.mpr pad),← eq] at step
  exact ⟨_,step.trans (leave (w := w) exit rfl),rfl⟩

theorem active (code : a.Matches body stop) (fits : p.fits) (fr : Fresh m)
    (hi : i < a.n) (room : 26 ≤ fuel) :
    let w := a.world p body h out i m
    ∃ g, a.Entry p i w g ∧ regs w g (a.flag-1) = some i ∧
      run w fuel {pc := w.e.entry} = run w (fuel-(a.prologue.length+1)) g := by
  have inside : i < (a.n+31)/32*32 := by omega
  obtain ⟨g,entry,index,step⟩ := guardRun (h := h) (out := out) code fits fr inside
  specialize step (fuel-(a.prologue.length+1))
  rw [ite_eq_left hi,Nat.sub_add_cancel (by have := a.budget; omega)] at step
  exact ⟨g,entry,index,step⟩

end ExpLUT.InitPTX

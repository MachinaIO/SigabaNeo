import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionStage
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionLower
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionResult

/-!
# The complete comparison by thread zero

The first array is written, read, and overwritten by its owner. A late
store can replace a previous word even on the zero endpoint path.
-/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 4400000

variable {base w : ℕ} {key draw work coins : Buffer} {heap : List Alloc} {f : Data}
variable {a : Request} {s : Thread} {m : Mem}

def Data.quick (f : Data) (base : ℕ) (a : Request) :=
  Double.PTX.quick (filterBounds (initialWord base (f.total base)) (f.tail base a)) (highBits a.coin)

theorem compareBounds (h : Prepared base w key draw work coins heap f a) (ok : a.status = 0)
    (hb : initialWord base (f.total base) < 2^256) (hx : initialWord base (f.total base) < 2^230)
    (hs : Abs s 561 (frameRegs base w work f)) :
    ∃ z, Lane (machine base w key draw work coins heap) threadZero externalByte
        (start base w key draw work coins heap f) (Stack.image (initialWord base (f.total base)-256) 256 m)
        s z Stack.both ∧ Abs z 964 ((769,u (FP.code (f.quick base a)))::liveWords base (f.total base) (f.tail base a)) := by
  let P := machine base w key draw work coins heap
  let M := start base w key draw work coins heap f
  let x := initialWord base (f.total base)
  let F := Stack.image (x-256) 256 m
  obtain ⟨b,pre,hs'⟩ := beginComparison (m := M) h ok hb hx hs
  obtain ⟨z,post,hz⟩ := testBounds (m := m) h hx (tailFits h.radius hx (aligned base _)) (aligned base _) hs'
  have same (l) (e : Stack.both l) (ne : ¬Stack.left l) :
      staged base (f.total base) M l = F l := by
    exact Stack.right_same _ _ _ _ _ (Or.resolve_left e ne)
  have full := Block.Spec.seq pre post (fun l _ hn => Stack.outside x 256 M l hn) same
  have eq : (fun l => Stack.both l ∨ Stack.left l) = Stack.both :=
    funext fun _ => propext ⟨fun e => e.elim id Or.inl,Or.inl⟩
  rw [eq] at full
  exact ⟨z,full.inputs (fun l e => e.elim (stable_ext l) id),hz⟩

def Data.answer (f : Data) (base : ℕ) (a : Request) :=
  if initialWord base (f.total base) < 2^230 then f.quick base a else some false

def Data.reply (f : Data) (base w : ℕ) (a : Request) (draw work : Buffer) :=
  Refill.Save.totalMem base w draw work a (scaled base (f.total base)) (f.tail base a)
    (f.answer base a)

def Data.scratch (f : Data) (base : ℕ) :=
  if initialWord base (f.total base) < 2^230 then Stack.both else Stack.left

def Data.bottom (f : Data) (base : ℕ) :=
  if initialWord base (f.total base) < 2^230 then initialWord base (f.total base)-256 else initialWord base (f.total base)

def Data.output (f : Data) (base w : ℕ) (a : Request) (draw work : Buffer) :=
  Stack.image (f.bottom base) 256 (planeMem f (last base) (f.reply base w a draw work))

def Data.updated (f : Data) (base w : ℕ) (a : Request) (draw work : Buffer) (l : Loc) :=
  f.scratch base l ∨ resultWrites base w draw work (f.answer base a) l

theorem output_stable (f : Data) (base w : ℕ) (a : Request) (draw work : Buffer) (l) (hl : stable l) :
    f.output base w a draw work l = f.reply base w a draw work l :=
  (Stack.outside _ _ _ l (fun here => (Stack.privateByte here).1 hl)).symm.trans
    (outside (stable_ext l hl) _ _).symm

theorem dispatch (h : Prepared base w key draw work coins heap f a) (ok : a.status = 0)
    (hb : initialWord base (f.total base) < 2^256) :
    Dispatch base w (machine base w key draw work coins heap) work f (f.updated base w a draw work)
      (start base w key draw work coins heap f) (f.output base w a draw work) := by
  intro s hs
  let M := start base w key draw work coins heap f
  let F := f.output base w a draw work
  let extra := planeMem f (last base) (f.reply base w a draw work)
  by_cases hx : initialWord base (f.total base) < 2^230
  · obtain ⟨b,pre,hb⟩ := compareBounds (m := extra) h ok hb hx hs
    have take : f.answer base a = f.quick base a := ite_eq_left hx
    rw [← take] at hb
    obtain ⟨z,run,hz⟩ := resultRun h hb
    have post := recast (N' := F) run (fun l u =>
      (output_stable f base w a draw work l (resultWrites_stable _ u)).symm)
    have fEq : F = Stack.image (initialWord base (f.total base)-256) 256 extra := by
      simp only [F,Data.output,Data.bottom,ite_eq_left hx,extra]
    rw [← fEq] at pre
    have both := pre.follow post stable_ext (fun _ e => (Stack.privateByte e).1)
    have uw : f.updated base w a draw work = fun l =>
        Stack.both l ∨ resultWrites base w draw work (f.answer base a) l := by
      funext l
      simp only [Data.updated,Data.scratch,ite_eq_left hx]
    rw [uw]
    exact ⟨z,both,hz⟩
  · obtain ⟨b,pre,hb⟩ := retry (m := extra) h ok hb hx hs
    obtain ⟨z,run,hz⟩ := retryRun h hb
    have take : f.answer base a = some false := ite_eq_right hx
    have fEq : F = staged base (f.total base) extra := by
      simp only [F,Data.output,Data.bottom,ite_eq_right hx,staged,extra]
    rw [← fEq] at pre
    have post := recast (N' := F) run (by
      intro l u
      rw [show F l = f.reply base w a draw work l from output_stable _ _ _ _ _ _ _ (stable_field l u),
        Data.reply,take,Refill.Save.totalMem,Refill.Save.resultMem_status u]
      rfl)
    have full := pre.follow post args_stable (fun l e r => Stack.left_free l e (args_stable l r))
    refine ⟨z,?_,hz⟩
    have uw : f.updated base w a draw work = fun l => Stack.left l ∨ draw.field 4 (WorkLayout.drawStatus w) l := by
      funext l
      simp only [Data.updated,Data.scratch,ite_eq_right hx,take,resultWrites,Refill.Save.writes,
        reduceCtorEq,false_and,or_false]
    rw [uw]
    exact Block.Spec.inputs full stable_ext

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst

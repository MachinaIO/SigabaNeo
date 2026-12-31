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
set_option maxHeartbeats 1800000

variable {key draw work coins : Buffer} {heap : List Alloc} {f : Data}
variable {a : Request} {s : Thread} {m : Mem}

def Data.quick (f : Data) (a : Request) :=
  Double.PTX.quick (filterBounds (initialWord f.total) (f.tail a)) (highBits a.coin)

theorem compareBounds (h : Prepared key draw work coins heap f a) (ok : a.status = 0)
    (hd : 0 ≤ f.total) (hb : f.total < 2^112) (hx : initialWord f.total < 2^230)
    (hs : Abs s 292 (frameRegs key draw f)) :
    ∃ z, Lane (machine key draw work coins heap) threadZero externalByte
        (start key draw work coins heap f) (Stack.image (initialWord f.total-256) 256 m)
        s z Stack.both ∧ Abs z 661 ((495,u (FP.code (f.quick a)))::liveWords f.total (f.tail a)) := by
  let P := machine key draw work coins heap
  let M := start key draw work coins heap f
  let x := initialWord f.total
  let F := Stack.image (x-256) 256 m
  obtain ⟨b,pre,hs'⟩ := beginComparison (m := M) h ok hd hb hx hs
  obtain ⟨z,post,hz⟩ := testBounds (m := m) h hx (tailFits h.radius hx (aligned _)) (aligned _) hs'
  have same (l) (e : Stack.both l) (ne : ¬Stack.left l) :
      staged f.total M l = F l := by
    exact Stack.right_same _ _ _ _ _ (Or.resolve_left e ne)
  have full := Block.Spec.seq pre post (fun l _ hn => Stack.outside x 256 M l hn) same
  have eq : (fun l => Stack.both l ∨ Stack.left l) = Stack.both :=
    funext fun _ => propext ⟨fun e => e.elim id Or.inl,Or.inl⟩
  rw [eq] at full
  exact ⟨z,full.inputs (fun l e => e.elim (stable_ext l) id),hz⟩

def Data.answer (f : Data) (a : Request) :=
  if initialWord f.total < 2^230 then f.quick a else some false

def Data.reply (f : Data) (a : Request) (draw work : Buffer) :=
  resultMem draw work a (initialWord f.total) (f.tail a)
    (limb f.total 0) (limb f.total 1) (limb f.total 10) (f.answer a)

def Data.scratch (f : Data) :=
  if initialWord f.total < 2^230 then Stack.both else Stack.left

def Data.bottom (f : Data) :=
  if initialWord f.total < 2^230 then initialWord f.total-256 else initialWord f.total

def Data.output (f : Data) (a : Request) (draw work : Buffer) :=
  Stack.image f.bottom 256 (install f.terms (f.reply a draw work))

def Data.updated (f : Data) (a : Request) (draw work : Buffer) (l : Loc) :=
  f.scratch l ∨ resultWrites draw work (f.answer a) l

theorem output_stable (f : Data) (a : Request) (draw work : Buffer) (l) (hl : stable l) :
    f.output a draw work l = f.reply a draw work l :=
  (Stack.outside _ _ _ l (fun here => (Stack.privateByte here).1 hl)).symm.trans
    (outside (stable_ext l hl) _ _).symm

theorem dispatch (h : Prepared key draw work coins heap f a) (ok : a.status = 0)
    (hd : 0 ≤ f.total) (hb : f.total < 2^112) :
    Dispatch (machine key draw work coins heap) key draw f (f.updated a draw work)
      (start key draw work coins heap f) (f.output a draw work) := by
  intro s hs
  let M := start key draw work coins heap f
  let F := f.output a draw work
  let extra := install f.terms (f.reply a draw work)
  by_cases hx : initialWord f.total < 2^230
  · obtain ⟨b,pre,hb⟩ := compareBounds (m := extra) h ok hd hb hx hs
    have take : f.answer a = f.quick a := ite_eq_left hx
    rw [← take] at hb
    obtain ⟨z,run,hz⟩ := resultRun h hb
    have post := recast (N' := F) run (fun l u =>
      (output_stable f a draw work l (resultWrites_stable _ u)).symm)
    have fEq : F = Stack.image (initialWord f.total-256) 256 extra := by
      simp only [F,Data.output,Data.bottom,ite_eq_left hx,extra]
    rw [← fEq] at pre
    have both := pre.follow post stable_ext (fun _ e => (Stack.privateByte e).1)
    have uw : f.updated a draw work = fun l =>
        Stack.both l ∨ resultWrites draw work (f.answer a) l := by
      funext l
      simp only [Data.updated,Data.scratch,ite_eq_left hx]
    rw [uw]
    exact ⟨z,both,hz⟩
  · obtain ⟨b,pre,hb⟩ := retry (m := extra) h ok hd hb hx hs
    obtain ⟨z,run,hz⟩ := retryRun h M hb
    have take : f.answer a = some false := ite_eq_right hx
    have fEq : F = staged f.total extra := by
      simp only [F,Data.output,Data.bottom,ite_eq_right hx,staged,extra]
    rw [← fEq] at pre
    have post := recast (N' := F) run (by
      intro l u
      rw [show F l = f.reply a draw work l from output_stable _ _ _ _ _ (stable_field l u),
        Data.reply,take,resultMem_status u]
      rfl)
    have full := pre.follow post (fun _ e => e.elim) (fun _ _ e => e.elim)
    refine ⟨z,?_,hz.sub (Live.sub trivial)⟩
    have uw : f.updated a draw work = fun l => Stack.left l ∨ draw.field 4 drawStatus l := by
      funext l
      simp only [Data.updated,Data.scratch,ite_eq_right hx,take,resultWrites,
        reduceCtorEq,false_and,or_false]
    rw [uw]
    exact Block.Spec.inputs full stable_ext

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.DecisionFirst

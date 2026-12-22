import ExpLUT.InitImage

/-! The actual Setup and encryption stage lists, including the host
identities. Companion initializations can come from earlier bytes or
from the encryption launch. The modulus prefix is preserved by separation. -/
namespace ExpLUT.InitPTX
open Lachesis Lachesis.Front Replay LachesisReplayLink
set_option maxHeartbeats 2500000
set_option maxRecDepth 14000

namespace Verify

theorem pack_congr {n a : Nat} {u v : ByteMemory}
    (h : ∀ k < n, u (a+k) = v (a+k)) : pack n u a = pack n v a := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [pack_succ,pack_succ,show u a = v a from h 0 (by omega)]
    have rest (k : Nat) (hk : k < n) : u (a+1+k) = v (a+1+k) := by
      rw [show a+1+k = a+(k+1) by omega];exact h _ (by omega)
    rw [ih rest]

theorem apart {g : Launch} {x i : Nat} {b : Bank}
    (spa : Spaces (g.cfg 0) g.args g.p.heap) (diff : b ≠ (g.cfg 0).dest)
    (lo : b.base g.args ≤ x) (hi : x < b.base g.args + (g.cfg 0).span b) :
    ¬ g.owns i x := by
  intro hit
  have sep := spa.separate _ _ diff
  rw [ite_eq_right diff,ite_eq_left rfl] at sep
  simp only [Launch.owns,Dense.ownsByte,Bool.and_eq_true,List.any_eq_true,
    decide_eq_true_eq] at hit
  obtain ⟨r,mem,cnt,l,h⟩ := hit.2
  have tr : g.out = (g.cfg 0).ranges.map (addBase ((g.cfg 0).dest.base g.args)) :=
    translate _ _ _ rfl
  rw [tr] at mem
  obtain ⟨d,hd,rfl⟩ := List.mem_map.mp mem
  have limit := (ranges_end _ d hd).1
  have stride : d.width ≤ d.stride := by
    have aux {c : Context} {r : PEArray} (h : r ∈ c.ranges) : r.width ≤ r.stride := by
      rcases c with ⟨⟨t,b⟩,_,_,_,_,_⟩
      cases t <;> cases b <;>
        simp [Context.ranges,Mode.n,Mode.L,Mode.rows,Mode.stride,List.range_succ] at * <;>
        grind
    exact aux hd
  have step := Nat.mul_le_mul_right d.stride (show i+1 ≤ d.count from cnt)
  rw [Nat.succ_mul] at step
  simp only [addBase] at l h
  unfold PEArray.limit at limit
  omega

def extension (a : Mode) (p : Dense.Plan) (steps : Nat) (st : Stage)
    (image : ByteMemory) : Launch :=
  ⟨a,p.toLayout,steps,st,(p.kernel a.task.kind).body,p.fuel,
    fromBytes (a.task.args p.toLayout) image⟩

def Following (wide : Bool) (p : Dense.Layout) (steps : Nat) (m : Bytes) :=
  let first : Mode := ⟨.enc,wide⟩
  let a : Mode := ⟨.companion,wide⟩
  ∀ i < a.n, ∀ b u,
    let c := context a (a.task.args p) steps i
    c.valid b u → c.canRead b u → ∀ k < 8,
      let addr := b.base (a.task.args p)+u+k
      (snapshot p.heap m addr).isSome ∨ Launch.written (first.out p steps .enc) addr

theorem next_input {wide : Bool} {p : Dense.Plan} {steps : Nat} {m u : Bytes}
    (inputs : Input ⟨.enc,wide⟩ p.toLayout steps m)
    (extra : Following wide p.toLayout steps m)
    (pub : (actual ⟨.enc,wide⟩ p steps .enc m).Published m u)
    (comp : (actual ⟨.enc,wide⟩ p steps .enc m).Complete u) :
    Input ⟨.companion,wide⟩ p.toLayout steps u := by
  let g := actual ⟨.enc,wide⟩ p steps .enc m
  have view : snapshot p.heap u = g.paint (snapshot p.heap m) := (pub.paint_eq comp).2
  refine ⟨inputs.steps_ok,inputs.heaps,pub.fresh,?_,?_,?_,by simp⟩
  · have sp := inputs.spaces
    refine ⟨sp.fits,sp.align,?_,?_,sp.spare,sp.covered⟩
    · intro b; cases b <;> exact sp.limit _
    · intro b d ne; cases b <;> cases d <;> exact sp.separate _ _ ne
  · intro i hi b v c ok read k hk
    rw [view]
    exact (Launch.paint_some _ g _).mpr (extra i hi b v ok read k hk)
  · intro v align lim
    have eq : word (snapshot p.heap u) (p.cfg+v) = word (snapshot p.heap m) (p.cfg+v) := by
      apply pack_congr (n := 8)
      intro k hk
      refine (pub.outside _ ?_).2
      intro i _
      apply apart (g := g) (b := .cfg) inputs.spaces (by intro h; cases h)
      · change p.cfg ≤ _; omega
      · change p.cfg+v+k < p.cfg+(g.cfg 0).span .cfg
        have room : 16*g.a.L+8 ≤ (g.cfg 0).span .cfg := by
          cases wide <;> simp [g,actual,instanceOf,Launch.cfg,context,variant,Context.span,Mode.L]
        change v < 16*g.a.L at lim
        omega
    rw [eq];exact inputs.moduli _ align lim

def encImages (wide : Bool) (p : Dense.Plan) (steps : Nat) (initial prev : ByteMemory) :=
  let f := extension ⟨.enc,wide⟩ p steps .enc initial
  let s := extension ⟨.companion,wide⟩ p steps .enc (f.paint initial)
  s.paint (f.paint prev)


end Verify
end ExpLUT.InitPTX

namespace ExpLUT
open Lachesis Lachesis.Front Replay LachesisReplayLink InitPTX InitPTX.Verify

theorem dense_setup_stage {b : Bool} {p : Dense.Plan} {steps : Nat} {m : Bytes}
    (code : codeReady ⟨.setup,b⟩ (p.kernel .setup))
    (budget : ceiling ⟨.setup,b⟩ ≤ p.fuel)
    (inputs : Input ⟨.setup,b⟩ p.toLayout steps m) :
    let a : Mode := ⟨.setup,b⟩
    let s := a.shape steps
    let g := actual a p steps .setup m
    ∃ u, (Dense.stageJobs s .setup).foldlM (Checked.job p s) m = some u ∧
      g.Published m u ∧ g.Complete u ∧
      stored p.heap u = g.paint (stored p.heap m) ∧
      snapshot p.heap u = g.paint (snapshot p.heap m) := by
  obtain ⟨u,ok,rest⟩ := dense_init_numeric (st := .setup) code budget inputs
  refine ⟨u,?_,rest⟩
  let a : Mode := ⟨.setup,b⟩
  change (Checked.job p (a.shape steps) m (.setup,.grid a.task.op a.n)).bind
    (fun x => some x) = some u
  rw [ok];rfl

theorem dense_enc_stage {b : Bool} {p : Dense.Plan} {steps : Nat} {m : Bytes}
    (code : codeReady ⟨.enc,b⟩ (p.kernel .enc))
    (next : codeReady ⟨.companion,b⟩ (p.kernel .companion))
    (budget : ceiling ⟨.enc,b⟩ ≤ p.fuel)
    (inputs : Input ⟨.enc,b⟩ p.toLayout steps m)
    (extra : Following b p.toLayout steps m) :
    let s := (Mode.mk .enc b).shape steps
    let f := actual ⟨.enc,b⟩ p steps .enc m
    ∃ u v, (Dense.stageJobs s .enc).foldlM (Checked.job p s) m = some v ∧
      f.Published m u ∧ f.Complete u ∧
      (actual ⟨.companion,b⟩ p steps .enc u).Published u v ∧
      (actual ⟨.companion,b⟩ p steps .enc u).Complete v ∧
      stored p.heap v = encImages b p steps (snapshot p.heap m) (stored p.heap m) ∧
      snapshot p.heap v = encImages b p steps (snapshot p.heap m) (snapshot p.heap m) := by
  obtain ⟨u,ok,pub,comp,st,sn⟩ := dense_init_numeric (st := .enc) code budget inputs
  have fee : ceiling ⟨.companion,b⟩ ≤ ceiling ⟨.enc,b⟩ := by cases b <;> decide
  obtain ⟨v,go,found,endc,last,view⟩ := dense_init_numeric (st := .enc) next
    (fee.trans budget) (next_input inputs extra pub comp)
  refine ⟨u,v,?_,pub,comp,found,endc,?_,?_⟩
  · let a : Mode := ⟨.enc,b⟩
    let c : Mode := ⟨.companion,b⟩
    change (Checked.job p (a.shape steps) m (.enc,.grid a.task.op a.n)).bind
      (fun x => (Checked.job p (c.shape steps) x (.enc,.grid .companion c.n)).bind (fun y => some y)) = some v
    rw [ok];change (Checked.job p (c.shape steps) u (.enc,.grid c.task.op c.n)).bind (fun y => some y) = some v
    rw [go];rfl
  · change stored p.heap v = (extension ⟨.companion,b⟩ p steps .enc
      (snapshot p.heap u)).paint (stored p.heap u) at last
    rw [sn,st] at last
    exact last
  · change snapshot p.heap v = (extension ⟨.companion,b⟩ p steps .enc
      (snapshot p.heap u)).paint (snapshot p.heap u) at view
    rw [sn] at view
    exact view

end ExpLUT

import ExpLUT.InitRingWeights

/-! Public interface for the pinned table order. 'codeReady', 'setupCheck'
and 'Formula.verify' are static predicates on decoded code, checked by
the native runners. None of them takes a memory image or input argument. -/

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

open Replay LachesisReplayLink

namespace Fixtures
variable {b : Bool} {p : Dense.Plan} {m : Bytes} {steps : Nat}

/-- Both four- and seven-limb Setup entries. `WholeSetup` does not
require a CRT witness. The last conjunct supplies the projected
FiniteCore first-row interpretation for every matching pair of arrays. -/
theorem setup_entry {r : Raw}
    (code : codeReady (setupMode b) (p.kernel .setup))
    (check : setupCheck b (p.kernel .setup).body.toArray)
    (budget : ceiling (setupMode b) ≤ p.fuel)
    (init : Input (setupMode b) p.toLayout steps m)
    (hw : Inputs (setupMode b).L (setupMode b).rows
      (actual (setupMode b) p steps .setup m).input fixture r) :
    let s := (setupMode b).shape steps
    let g := actual (setupMode b) p steps .setup m
    ∃ u, SegmentRun p s (Dense.stageJobs s .setup) m u ∧
      SetupResult g u fixture r ∧ WholeSetup g u fixture r ∧
      stored p.heap u = g.paint (stored p.heap m) ∧
      snapshot p.heap u = g.paint (snapshot p.heap m) ∧
      ∀ c, Compact16.Source fixture (setupMode b).L (setupMode b).rows c r →
        FiniteSetup g u fixture c r := by
  obtain ⟨u,run,arithmetic,whole,st,sn⟩ := whole_setup code check budget init hw (valid b)
  exact ⟨u,run,arithmetic,whole,st,sn,fun _ rep => whole_to_finite (crt b) rep whole⟩

structure Cells (g : Launch) : Prop extends Encoded g.a.L g.input fixture where
  operands : ∀ i < g.a.n, ∀ f ∈ Formula.fields (g.cfg i),
    Fed (basis g.a.wide) g.input g.a.L f.count f.expr

theorem Cells.sources {g : Launch} (h : Cells g) : Sources g (basis g.a.wide) := by
  refine ⟨h.toEncoded,?_,h.operands⟩
  intro t ht
  exact (size (b := g.a.wide) (t := t)
    (show t < 2*g.a.L by omega)).1

theorem entry {mode : Mode} {st : Stage}
    (code : codeReady mode (p.kernel mode.task.kind))
    (check : Formula.verify mode (p.kernel mode.task.kind).body.toArray)
    (budget : ceiling mode ≤ p.fuel)
    (init : Input mode p.toLayout steps m)
    (hw : Cells (actual mode p steps st m)) :
    let g := actual mode p steps st m
    ∃ u, SegmentRun p (mode.shape steps) [(st,.grid mode.task.op mode.n)] m u ∧
      g.Published m u ∧ WholeGrid g u (basis mode.wide) ∧
      stored p.heap u = g.paint (stored p.heap m) ∧
      snapshot p.heap u = g.paint (snapshot p.heap m) :=
  whole_grid code check budget init (hw.sources.supplied init.steps_ok) (valid mode.wide)

open Carry

theorem enc_pair
    (code : codeReady (encrypt b) (p.kernel .enc))
    (subsequent : codeReady (companion b) (p.kernel .companion))
    (x : Formula.verify (encrypt b) (p.kernel .enc).body.toArray)
    (y : Formula.verify (companion b) (p.kernel .companion).body.toArray)
    (budget : ceiling (encrypt b) ≤ p.fuel)
    (init : Input (encrypt b) p.toLayout steps m)
    (extra : Following b p.toLayout steps m)
    (hw : Cells (prior b p steps m))
    (sup : SuppliedBefore b (basis b) (prior b p steps m).input) :
    let s := (encrypt b).shape steps
    ∃ u v, SegmentRun p s (Dense.stageJobs s .enc) m v ∧
      (prior b p steps m).Published m u ∧ WholeGrid (prior b p steps m) u (basis b) ∧
      (after b p steps u).Published u v ∧ WholeGrid (after b p steps u) v (basis b) ∧
      stored p.heap v = encImages b p steps (snapshot p.heap m) (stored p.heap m) ∧
      snapshot p.heap v = encImages b p steps (snapshot p.heap m) (snapshot p.heap m) :=
  encryption code subsequent x y budget init extra hw.sources sup (valid b)

abbrev keyMode (b : Bool) : Mode := ⟨.key,b⟩

def KeyTarget (g : Launch) (u : Bytes) :=
  let l := g.a.L
  let n := g.a.rows+3*l
  ∀ i < 4, ∀ t < l, ∀ j < 16,
    let x := Direct.coeff (basis g.a.wide) g.input l l (Formula.keygen l n i g.steps) t j
    x < fixture.q t ∧
      g.At u i (g.p.sample+(8*l+128*l*n+i*g.a.stride+Layout.index t j)) x

theorem key_target {g : Launch} {u : Bytes} (hg : g.a = keyMode b)
    (hs : g.steps = 1 ∨ g.steps = 2) (out : WholeGrid g u (basis b)) :
    KeyTarget g u := by
  unfold KeyTarget
  intro l n i hi t ht j hj
  have mem : Formula.first (g.cfg i) ∈ Formula.fields (g.cfg i) := by
    unfold Formula.fields; split <;> exact List.mem_cons_self
  have field := out i (by rw [hg];exact hi) _ mem
  have task : g.a.task = .key := by rw [hg]
  have len : (g.cfg i).steps = g.steps := (ranks (p := g.args) i hs).2.2 task
  have first : Formula.first (g.cfg i) =
      ⟨8*l+128*l*n+i*g.a.stride,l,Formula.keygen l n i g.steps⟩ := by
    unfold Formula.first Formula.principal
    dsimp only
    rw [len]
    rw [show (g.cfg i).a = g.a from rfl]
    unfold n l
    rw [hg];cases b <;> rfl
  rw [first] at field
  have addr : g.a.origin g.p = g.p.sample := by rw [hg]; rfl
  have flag : g.a.wide = b := by rw [hg]
  rw [addr] at field
  dsimp only
  rw [flag]
  exact field t ht j hj

theorem key_entry {st : Stage}
    (code : codeReady (keyMode b) (p.kernel .keyGen))
    (check : Formula.verify (keyMode b) (p.kernel .keyGen).body.toArray)
    (budget : ceiling (keyMode b) ≤ p.fuel)
    (init : Input (keyMode b) p.toLayout steps m)
    (hw : Cells (actual (keyMode b) p steps st m)) :
    let g := actual (keyMode b) p steps st m
    ∃ u, SegmentRun p ((keyMode b).shape steps) [(st,.grid (keyMode b).task.op 4)] m u ∧
      g.Published m u ∧ KeyTarget g u ∧ stored p.heap u = g.paint (stored p.heap m) ∧
      snapshot p.heap u = g.paint (snapshot p.heap m) := by
  obtain ⟨u,run,pub,out,rest⟩ := entry code check budget init hw
  exact ⟨u,run,pub,key_target (b := b) rfl init.steps_ok out,rest⟩

end Fixtures
end ExpLUT.InitPTX.Ring

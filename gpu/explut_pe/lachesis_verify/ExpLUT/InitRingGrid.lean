import ExpLUT.InitRingTarget

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

open LachesisReplayLink Replay

def Target.value (f : Target) (a : Basis) (w : Words) (l : Nat) :=
  f.expr.eval (a.ops w) l f.count

def Output (g : Launch) (u : Bytes) (a : Basis) :=
  ∀ i < g.a.n, ∀ f ∈ Formula.fields (g.cfg i), ∀ t < f.count, ∀ j < 16,
    let v := f.value a g.input g.a.L t j
    v < a.table.q t ∧ g.At u i (g.a.origin g.p+(f.offset+Layout.index t j)) v

structure Supplied (g : Launch) (a : Basis) : Prop extends Encoded g.a.L g.input a.table where
  low : ∀ t < g.a.L, 512 < a.table.q t
  sources : ∀ i < g.a.n, ∀ f ∈ Formula.fields (g.cfg i),
    f.expr.Ready a g.input (environment g i) g.a.L f.count

theorem field_address {g : Launch} {u : Bytes} {i t j : Nat} {f : Target}
    (loc : Formula.Located (g.cfg i) f) (ht : t < f.count) (hj : j < 16)
    (pub : g.Complete u) :
    let x := g.a.origin g.p+(f.offset+Layout.index t j)
    g.At u i x (g.number i x) := by
  let c := g.cfg i
  obtain ⟨d,hd,hi,off,len⟩ := loc
  have tr : g.out = c.ranges.map (addBase (c.dest.base g.args)) := translate _ _ _ rfl
  have base : c.dest.base g.args = g.a.origin g.p := by
    simp only [c,Launch.cfg,context,variant,Context.dest,Launch.args,Mode.origin]
    cases g.a.task <;> rfl
  have mem : addBase (c.dest.base g.args) d ∈ g.out := by
    rw [tr];exact List.mem_map.mpr ⟨_,hd,rfl⟩
  have out := pub _ mem i hi (16*t+j) (by change 16*t+j < d.width/8;omega)
  dsimp only [addBase] at out
  rw [base,show g.a.origin g.p+d.base+i*d.stride+8*(16*t+j) =
      g.a.origin g.p+(f.offset+Layout.index t j) by
    change f.offset = d.base+i*d.stride at off;unfold Layout.index;omega] at out
  exact out

theorem output {g : Launch} {u : Bytes} {a : Basis}
    (check : Formula.verify g.a g.body.toArray) (steps : g.steps = 1 ∨ g.steps = 2)
    (small : ∀ b k, g.input b k < B)
    (hw : Supplied g a) (pub : g.Complete u) :
    Output g u a := by
  intro i hi f hf t ht j hj
  obtain ⟨size,loc⟩ := Formula.geometry (c := g.cfg i) hi hf
  have adr := field_address loc ht hj pub
  dsimp only at adr
  have rc := Formula.certified check steps hi hf
  let k := 16*t+j
  have hk : k < 16*f.count := by unfold k;omega
  have eq := compare_terms (j := k) rc hk hk
  change (graph (g.cfg i) g.body.toArray).word (g.cfg i).dest (f.offset+8*k) =
    f.expr.eval (Codegen.extra g.a.L) g.a.L f.count (k/16) (k%16) at eq
  rw [show k/16 = t by unfold k;omega,show k%16 = j by unfold k;omega,
    show 8*k = Layout.index t j by unfold k Layout.index;omega] at eq
  have init : Initial a (environment g i) g.a.L := ⟨hw.toEncoded,hw.low⟩
  have hm := init.correct _ size (hw.sources i hi f hf) t ht j hj
  rw [numeric_word _ _ _ small,eq,hm.1] at adr
  exact ⟨hm.2,adr⟩

/-- Companion, Enc and KeyGen. The kernel kind and width are shared
across the static analysis, actual launch and independent input formulas. -/
theorem grid {mode : Mode} {p : Dense.Plan} {steps : Nat} {m : Bytes} {st : Stage} {a : Basis}
    (code : codeReady mode (p.kernel mode.task.kind))
    (check : Formula.verify mode (p.kernel mode.task.kind).body.toArray)
    (budget : ceiling mode ≤ p.fuel)
    (inputs : Input mode p.toLayout steps m)
    (hw : Supplied (actual mode p steps st m) a) :
    let g := actual mode p steps st m
    ∃ u, SegmentRun p (mode.shape steps) [(st,.grid mode.task.op mode.n)] m u ∧
      g.Published m u ∧ Output g u a ∧ stored p.heap u = g.paint (stored p.heap m) ∧
      snapshot p.heap u = g.paint (snapshot p.heap m) := by
  obtain ⟨u,head,pub,comp,rest⟩ := dense_init_steps (st := st) code budget inputs
  exact ⟨u,head.close,pub,output check inputs.steps_ok (words_lt _ _) hw comp,rest⟩
end ExpLUT.InitPTX.Ring

import SigabaNeoStd.GPU.PTX.Block.Trace
import SigabaNeoStd.Lattices.GPU.Run.Switching.Address

namespace SigabaNeo.Lattices.GPU.Switching
open PtxSym PtxSym.Block SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec

set_option maxRecDepth 8192
set_option maxHeartbeats 1800000


/-! Replay each interval with the loads in program order. The first
inverse stage uses both vector loads and stores. The last forward
stage has vector loads but scalar stores. -/


macro "ditPackedPair(" a:term ", " t:term ", " r:term ", " next:term ")" : term =>
  `(And.intro (Eq.refl (2:ℕ)) <|
    And.intro (($a).input2 $r (by decide) (Pass.adjacent ($t).2 $r)) <|
    And.intro (($a).sh $r (ws := Pass.pending Pass.s1 true ($t).1 ($t).2 $r) (($a).weight $r true)) <|
    And.intro (($a).tw $r (ws := Pass.pending Pass.s1 true ($t).1 ($t).2 $r) (($a).weight $r false)) <|
    And.intro (($a).output2 $r (by decide) (Pass.adjacent ($t).2 $r)) <|
    $next)

macro "ditPacked " σ:term : tactic =>
  `(tactic| (
    refine Step.checked (by rfl) ?_
    intro t v M N a
    ptx_trace ditPackedPair(a, t, 0,
      ditPackedPair(a, t, 1,
      ditPackedPair(a, t, 2,
      ditPackedPair(a, t, 3,
        expect ($σ t)))))))

macro "ditStagePair(" a:term ", " t:term ", " b:term ", " r:term ", " next:term ")" : term =>
  `(And.intro (($a).sh $r (ws := Pass.pending $b true ($t).1 ($t).2 $r) (($a).weight $r true)) <|
    And.intro (($a).input $r 1 (by decide) (by decide) (Pass.atOne $b ($t).2 $r)) <|
    And.intro (($a).tw $r (ws := Pass.pending $b true ($t).1 ($t).2 $r) (($a).weight $r false)) <|
    And.intro (($a).input $r 0 (by decide) (by decide) (Pass.atZero $b ($t).2 $r)) <|
    And.intro (($a).first $r (by decide) (Pass.atZero $b ($t).2 $r)) <|
    And.intro (($a).second $r (by decide) (Pass.atOne $b ($t).2 $r)) <|
    $next)

macro "ditStage " b:term " with " σ:term : tactic =>
  `(tactic| (
    refine Step.checked (by rfl) ?_
    intro t v M N a
    ptx_trace ditStagePair(a, t, $b, 0,
      ditStagePair(a, t, $b, 1,
      ditStagePair(a, t, $b, 2,
      ditStagePair(a, t, $b, 3,
        expect ($σ t)))))))

macro "difPackedPair(" a:term ", " t:term ", " r:term ", " next:term ")" : term =>
  `(And.intro (Eq.refl (2:ℕ)) <|
    And.intro (($a).input2 $r (by decide) (Pass.adjacent ($t).2 $r)) <|
    And.intro (($a).first $r (by decide) (Pass.atZero Pass.s1 ($t).2 $r)) <|
    And.intro (($a).sh $r (ws := (Pass.pending Pass.s1 false ($t).1 ($t).2 $r).tail) (($a).weight $r true)) <|
    And.intro (($a).tw $r (ws := (Pass.pending Pass.s1 false ($t).1 ($t).2 $r).tail) (($a).weight $r false)) <|
    And.intro (($a).second $r (by decide) (Pass.atOne Pass.s1 ($t).2 $r)) <|
    $next)

macro "difPacked " σ:term : tactic =>
  `(tactic| (
    refine Step.checked (by rfl) ?_
    intro t v M N a
    ptx_trace difPackedPair(a, t, 0,
      difPackedPair(a, t, 1,
      difPackedPair(a, t, 2,
      difPackedPair(a, t, 3,
        expect ($σ t)))))))

macro "difStagePair(" a:term ", " t:term ", " b:term ", " r:term ", " next:term ")" : term =>
  `(And.intro (($a).input $r 1 (by decide) (by decide) (Pass.atOne $b ($t).2 $r)) <|
    And.intro (($a).input $r 0 (by decide) (by decide) (Pass.atZero $b ($t).2 $r)) <|
    And.intro (($a).first $r (by decide) (Pass.atZero $b ($t).2 $r)) <|
    And.intro (($a).sh $r (ws := (Pass.pending $b false ($t).1 ($t).2 $r).tail) (($a).weight $r true)) <|
    And.intro (($a).tw $r (ws := (Pass.pending $b false ($t).1 ($t).2 $r).tail) (($a).weight $r false)) <|
    And.intro (($a).second $r (by decide) (Pass.atOne $b ($t).2 $r)) <|
    $next)

macro "difStage " b:term " with " σ:term : tactic =>
  `(tactic| (
    refine Step.checked (by rfl) ?_
    intro t v M N a
    ptx_trace difStagePair(a, t, $b, 0,
      difStagePair(a, t, $b, 1,
      difStagePair(a, t, $b, 2,
      difStagePair(a, t, $b, 3,
        expect ($σ t)))))))

end SigabaNeo.Lattices.GPU.Switching

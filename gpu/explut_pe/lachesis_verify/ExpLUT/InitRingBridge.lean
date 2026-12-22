import ExpLUT.InitRingInput

namespace ExpLUT.InitPTX.Ring
open Lachesis Lachesis.Front Verify
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000

open Replay LachesisReplayLink

def environment (g : Launch) (i : Nat) : Env := ⟨g.args,seed g.a g.args i g.input⟩

theorem compare_terms {n n' j : Nat} {f f' : Nat → T}
    (h : Ring.compare ((List.range n).map f) ((List.range n').map f'))
    (hj : j < n) (hj' : j < n') : f j = f' j := by
  have eq := congrArg (fun z => z[j]?) (compare_ok h)
  simpa [List.getElem?_map,List.getElem?_eq_getElem,hj,hj'] using eq

theorem numeric_word (g : Launch) (i j : Nat) (small : ∀ b k, g.input b k < B) :
    g.number i (g.a.origin g.p + j) =
      T.val (environment g i) ((graph (g.cfg i) g.body.toArray).word (g.cfg i).dest j) := by
  unfold Launch.number
  rw [Nat.add_sub_cancel_left,g.numeric_eq]
  exact ((graph_ok (g.cfg i) g.body.toArray g.args g.input small).word _ j).symm

theorem primary_word {g : Launch} {u : Bytes} {i t j n : Nat} {p : Poly T} {v : Poly Nat}
    {a : Tables} (pub : g.Complete u) (small : ∀ b k, g.input b k < B)
    (hi : i < g.a.n) (hn : 16*n = 32*g.a.L) (hc : g.a.destinationPort.count = 32*g.a.L)
    (rc : Ring.compare (actualTerms (g.cfg i) g.body.toArray) (flatten n p))
    (ok : PolyAgree (Matches (environment g i) a) n p v)
    (ht : t < n) (hj : j < 16) :
    v t j < a.q t ∧ g.At u i (g.a.dest g.p i+Layout.index t j) (v t j) := by
  let k := 16*t+j
  have hk : k < 32*g.a.L := by unfold k;omega
  have m := pub.primary hi (j := k) (by omega)
  have eq := compare_terms (j := k) rc hk (by omega)
  change (graph (g.cfg i) g.body.toArray).word (g.cfg i).dest
    (g.a.destinationPort.off+i*g.a.stride+8*k) = p (k/16) (k%16) at eq
  rw [show k/16 = t by unfold k;omega,show k%16 = j by unfold k;omega] at eq
  have adr : g.a.dest g.p i + 8*k =
      g.a.origin g.p+(g.a.destinationPort.off+i*g.a.stride+8*k) := by
    unfold Mode.dest Mode.pointer;omega
  refine ⟨(ok t ht j hj).2,?_⟩
  rw [show Layout.index t j = 8*k by unfold Layout.index k;omega]
  dsimp only at m
  rw [adr,numeric_word _ _ _ small,eq,(ok t ht j hj).1] at m
  rw [adr]
  exact m

abbrev setupMode (b : Bool) : Mode := ⟨.setup,b⟩

def SetupResult (g : Launch) (u : Bytes) (a : Tables) (r : Raw) :=
  ∀ i < g.a.rows+3*g.a.L, ∀ t < 2*g.a.L, ∀ j < 16,
    let x := expected g.a.L g.a.rows a r i t j
    x < a.q t ∧ g.At u i (g.p.pk+i*Layout.poly g.a.L+Layout.index t j) x

theorem setup_result {g : Launch} {b : Bool} {u : Bytes} {a : Tables} {r : Raw}
    (hg : g.a = setupMode b)
    (check : setupCheck b g.body.toArray)
    (small : ∀ b k, g.input b k < B)
    (hw : Inputs g.a.L g.a.rows g.input a r) (pub : g.Complete u) :
    SetupResult g u a r := by
  intro i hi t ht j hj
  have hn : g.a.n = g.a.rows + 3*g.a.L := by rw [hg];rfl
  have hn' : i < g.a.n := by omega
  have cfg : g.cfg i = variant (setupMode b) i 0 := by unfold Launch.cfg;rw [hg];rfl
  have checki := List.all_eq_true.mp check i (List.mem_range.mpr (hg ▸ hn' : i < (setupMode b).n))
  have m := primary_word (i := i) (a := a) pub small hn' (n := 2*g.a.L)
    (by omega) (by rw [hg];cases b <;> rfl)
    (p := (Codegen.data g.a.L).setup (Codegen.ops g.a.L) g.a.L g.a.rows i)
    (by rw [cfg,hg];exact checki)
    (Inputs.transfer (e := environment g i) hw hi) ht hj
  rw [show g.a.dest g.p i = g.p.pk+i*Layout.poly g.a.L by rw [hg];cases b <;> rfl] at m
  exact m

/-- The code conditions depend on decoded instructions alone. The
remaining premises are about the launch geometry, initial heap and fuel. -/
theorem setup {b : Bool} {p : Dense.Plan} {steps : Nat} {m : Bytes} {a : Tables} {r : Raw}
    (code : codeReady (setupMode b) (p.kernel .setup))
    (circuit : setupCheck b (p.kernel .setup).body.toArray)
    (budget : ceiling (setupMode b) ≤ p.fuel)
    (inputs : Input (setupMode b) p.toLayout steps m)
    (hw : Inputs (setupMode b).L (setupMode b).rows
      (actual (setupMode b) p steps .setup m).input a r) :
    let s := (setupMode b).shape steps
    let g := actual (setupMode b) p steps .setup m
    ∃ u, SegmentRun p s (Dense.stageJobs s .setup) m u ∧
      SetupResult g u a r ∧ stored p.heap u = g.paint (stored p.heap m) ∧
      snapshot p.heap u = g.paint (snapshot p.heap m) := by
  obtain ⟨u,head,body,st,sn⟩ := dense_setup_steps code budget inputs
  exact ⟨u,head.close,setup_result (b := b) rfl circuit (words_lt _ _) hw body,st,sn⟩
end ExpLUT.InitPTX.Ring

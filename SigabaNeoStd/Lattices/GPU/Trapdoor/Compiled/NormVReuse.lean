import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.NormVStore

/-! # Reuse of the shared array by the cross term and the second square -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Pass (Saved liveAt)


set_option maxRecDepth 16384
set_option maxHeartbeats 4500000

variable {n : ℕ} {P : Machine (CTA n)} {c : Fin n} {t : CTA n} {M N : Mem}
  {x : ℕ → ℤ}

theorem storeCross (dev : Device P norm_v_kernel.body) (hc : c.val < 2^64)
    (snap : Snapshot c x N) (b : ℕ → ℤ) :
    Pass.Tail P c M N 450 452 (Pass.totals crossEnd x (crossIn c b))
      (Pass.list (crossOut c b)) (fun t => share c t.2.val) := by
  intro t ht s hs
  have h := t.2.isLt
  have live := wire.mpr hs
  rw [Pass.totals,crossEnd,paired,crossInWire hc h] at live
  let i := t.2.val
  let y := inWarp x (i/32) (i%32)
  let rest : Bindings := [(239,skipStore i),(243,storeAt i),(246,loadAt i),
    (247,noTree i),(324,noPost i),(7,c.val),(82,(lo (b i))),(83,(hi (b i))),(2,i)]
  let data := (457,lo y)::(461,hi y)::rest
  let initial := (457,lo y)::(461,hi y)::(338,1)::rest
  have transfer : Sends P t (share c t.2) M N (point 450 initial) (point 452 rest) := by
    apply store_one dev ht snap
    · intro e _ _ write
      have g := (test_skip (i:=i)).trans (decide_eq_false (not_not.mpr e))
      have take : Through P t blank blank M (point 450 initial) M (point 451 data) := by
        refine through (C:=norm_v_kernel.body) (path:=.branch false .stop) (dev.code t) ?_
        exact path%[congrArg some g,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      rfl,True.intro]
      refine take.precede (Sends.vector (vs:=[u (lo y),u (hi y)]) (ptr:=.disp 243 32 0)
        (xs:=[.reg 457,.reg 461]) (by rw [dev.code];rfl)
        (congrArg some (disp_word (by unfold storeAt i; omega : storeAt i < 2^32)))
        ?_ rfl write rfl ?_)
      · simp only [List.map_cons,List.map_nil,word_lo,word_hi]; rfl
      · exact path%[rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
    · intro ne
      refine through (C:=norm_v_kernel.body) (path:=.branch true .stop) (dev.code t) ?_
      exact path%[congrArg some ((test_skip (i:=i)).trans (decide_eq_true ne)),
        rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
  obtain ⟨z,go,hz⟩ := transfer s live
  refine ⟨z,go,wire.mp ?_⟩
  rw [crossOutWire hc h]
  exact hz

theorem storeLast (dev : Device P norm_v_kernel.body) (hc : c.val < 2^64)
    (snap : Snapshot c x N) :
    Pass.Tail P c M N 646 648 (Pass.totals lastEnd x (lastIn c))
      (Pass.list (lastIn c)) (fun t => share c t.2.val) := by
  intro t ht s hs
  have h := t.2.isLt
  have live := wire.mpr hs
  rw [Pass.totals,lastEnd,paired,lastInWire hc h] at live
  let i := t.2.val
  let y := inWarp x (i/32) (i%32)
  let rest : Bindings := [(239,skipStore i),(243,storeAt i),(246,loadAt i),
    (247,noTree i),(324,noPost i),(7,c.val),(2,i)]
  let data := (665,lo y)::(669,hi y)::rest
  let initial := (665,lo y)::(669,hi y)::rest
  have transfer : Sends P t (share c t.2) M N (point 646 initial) (point 648 rest) := by
    apply store_one dev ht snap
    · intro e _ _ write
      have g := (test_skip (i:=i)).trans (decide_eq_false (not_not.mpr e))
      have take : Through P t blank blank M (point 646 initial) M (point 647 data) := by
        refine through (C:=norm_v_kernel.body) (path:=.branch false .stop) (dev.code t) ?_
        exact path%[congrArg some g,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
      refine take.precede (Sends.vector (vs:=[u (lo y),u (hi y)]) (ptr:=.disp 243 32 0)
        (xs:=[.reg 665,.reg 669]) (by rw [dev.code];rfl)
        (congrArg some (disp_word (by unfold storeAt i; omega : storeAt i < 2^32)))
        ?_ rfl write rfl ?_)
      · simp only [List.map_cons,List.map_nil,word_lo,word_hi]; rfl
      · exact path%[rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
    · intro ne
      refine through (C:=norm_v_kernel.body) (path:=.branch true .stop) (dev.code t) ?_
      exact path%[congrArg some ((test_skip (i:=i)).trans (decide_eq_true ne)),
        rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,True.intro]
  obtain ⟨z,go,hz⟩ := transfer s live
  refine ⟨z,go,wire.mp ?_⟩
  rw [lastInWire hc h]
  exact hz

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.NormV

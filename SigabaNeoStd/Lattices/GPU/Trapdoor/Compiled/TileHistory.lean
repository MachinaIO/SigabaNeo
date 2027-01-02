import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TilePhase

/-! # Composing an arbitrary interleaving across different synchronization scopes -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}

variable {x y z : State b.Tiles} {l : Loc} {prev w : Bool}


/-- A warp-local interval has an anchor at the last CTA-wide synchronization.
Its disjoint partial executions start at this common state. They may advance
at different rates until they reach the next CTA barrier. -/
def History (b : Plan) (d : Job) (κ : Bool) (heap : List Alloc)
    (c : b.Index) (w : Bool) (x : State b.Tiles) : Prop :=
  if w = short b then Prefix b d κ heap c x
  else ∃ z, Prefix b d κ heap c z ∧ Stable b c z x ∧ Warps b κ heap c z x

theorem isLocal (n : usesWarp b κ r prev ≠ short b) :
    short b = false ∧ usesWarp b κ r prev = true ∧ prev = true ∧
    Tile.bits κ r = 2 ∧ gap b κ r < 6 := by
  unfold usesWarp at n ⊢
  split
  · rename_i h; simp [h] at n
  · cases e : short b <;> cases prev <;> simp [e,warpLocal,gap] at n ⊢
    exact n.2

theorem continueHistory (h : b.Tiled κ) (hr : 0 < r) (hl : r ≤ b.n.log2)
    (u : History b d κ heap c (usesWarp b κ r prev) x)
    (now : Joined b d κ c r prev x)
    (next : Joined b d κ c (left κ r) (update b κ r) y)
    (fixed : Stable b c x y)
    (go : Phase b κ heap c (gap b κ r) (Tile.bits κ r) (advance x) y) :
    History b d κ heap c (usesWarp b κ (left κ r) (update b κ r)) y := by
  have a := now.atBarrier heap
  have f := next.atBarrier heap
  have fit : gap b κ r+Tile.bits κ r ≤ b.n.log2 := shift_ok κ hr hl
  unfold History at u ⊢
  split at u
  · rename_i all
    rw [all] at a
    have past : Prefix b d κ heap c (advance x) := (h.shapeOf heap).release (whole b) u a
    split
    · rename_i all'
      rw [all'] at f
      exact past.extend (go.whole h fit f (whole b)) fixed
    · rename_i notAll
      have localPass := (isLocal notAll).2.2.1
      exact ⟨_,past,fixed,go.warps h fit f (of_decide_eq_true localPass)⟩
  · rename_i notAll
    obtain ⟨small,warp,_,localPass⟩ := isLocal notAll
    obtain ⟨z,past,keep,parts⟩ := u
    rw [warp] at a
    have together := parts.more h a (go.warps h fit f localPass) keep
    split
    · rename_i all'
      rw [all',small] at f
      exact past.extend (together.join h f) (keep.trans fixed)
    · exact ⟨_,past,keep.trans fixed,together⟩

theorem passes (u : Ready κ b d heap c) (hl : r ≤ b.n.log2) (small : Small v)
    (mem : x.mem = current b d κ heap v) (live : Joined b d κ c r prev x)
    (past : History b d κ heap c (usesWarp b κ r prev) x) :
    ∃ y a w, Prefix b d κ heap c (advance y) ∧ Joined b d κ c 0 w y ∧
      Tile.Small a ∧ y.mem = current b d κ heap a ∧
      finalRow d.toRow b.n κ a = Tile.run d.toRow b.n κ r v := by
  induction r using Nat.strong_induction_on generalizing x v prev with
  | ind r ih =>
    by_cases hr : r = 0
    · subst r
      rw [History,usesWarp,ite_eq_left rfl,ite_eq_left rfl] at past
      have endAt := live.atBarrier heap
      rw [usesWarp,ite_eq_left rfl] at endAt
      exact ⟨x,v,prev,(u.h.shapeOf heap).release (whole b) past endAt,
        live,small,mem,by rw [Tile.run,dite_eq_left rfl]⟩
    · have pos := Nat.pos_of_ne_zero hr
      obtain ⟨z,mem',fixed,next,moves⟩ := onePhase u pos hl live small mem
      have history := continueHistory u.h pos hl past live next fixed moves
      rw [Tile.run,dite_eq_right hr]
      exact ih (left κ r) (fewer _ pos) ((fewer _ pos).le.trans hl)
        (step_small _ _ _ _ _) mem' next history

theorem allPasses (u : Ready κ b d heap c) :
    ∃ y a w, Prefix b d κ heap c (advance y) ∧ Joined b d κ c 0 w y ∧
      Tile.Small a ∧ y.mem = current b d κ heap a ∧
      finalRow d.toRow b.n κ a = Tile.result d.toRow b.n κ := by
  obtain ⟨x,m,live,past⟩ := first u
  exact passes u le_rfl (initial_small _ _ _) m live (by
    rw [History,ite_eq_left (by simp [usesWarp])]
    exact past)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

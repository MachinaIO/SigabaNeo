import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TilePartition

/-! # From synchronized threads to a simultaneous pass -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}

variable {x y z : State b.Tiles} {l : Loc} {prev w : Bool}


def Joined (b : Plan) (d : Job) (κ : Bool) (c : b.Index) (r : ℕ) (prev : Bool) (x : State b.Tiles) :=
  ∀ a, Live (x.thread (c,a)) (boundary κ b d (c,a) r prev)

theorem Joined.atBarrier (live : Joined b d κ c r prev x) (heap : List Alloc) :
    Flexible.At (b.fast κ heap) c x (scope (usesWarp b κ r prev)) :=
  fun a => ⟨(live a).safe,at_gate (live a)⟩

def Phase (b : Plan) (κ : Bool) (heap : List Alloc) (c : b.Index) (s j : ℕ)
    (x y : State b.Tiles) :=
  let P := b.fast κ heap
  ∀ a, Lane P (c,a) (needCells b c s j a) x.mem y.mem
    (x.thread (c,a)) (y.thread (c,a)) (own b c s j a)

theorem Phase.whole (go : Phase b κ heap c s j x y) (h : b.Tiled κ) (hj : s+j ≤ b.n.log2)
    (a : Flexible.At (b.fast κ heap) c y (scope w)) (full : Flexible.Whole b.m (scope w)) :
    Between b κ heap c x y := by
  have u := groups h.powers hj
  refine (h.shapeOf heap).raiseBlock full a
    (Flexible.independent (c:=c) (needCells b c s j) (own b c s j) (fun _ x => x) ?_ ?_
      (free u) go a.waiting)
  · rintro t _ l (x|x)
    · exact (area_iff _).mpr (.inr x)
    · exact subRow (own_inside u x)
  · intro l
    rw [row_iff h hj]
    exact ⟨fun ⟨i,x⟩ => ⟨(c,i),rfl,x⟩,fun ⟨t,_,x⟩ => ⟨t.2,x⟩⟩

theorem Phase.warps (go : Phase b κ heap c s j x y) (h : b.Tiled κ) (hj : s+j ≤ b.n.log2)
    (a : Flexible.At (b.fast κ heap) c y (scope w)) (within : j = 2 ∧ s < 6) :
    Warps b κ heap c x y := by
  obtain ⟨rfl,hs⟩ := within
  replace hs : s ≤ 5 := by omega
  intro p
  refine (h.shapeOf heap).raiseWarp (simple w) a
    (Flexible.independent (c:=c) (needCells b c s 2) (own b c s 2) (fun _ x => x.1)
      ?_ (inSlice hs h hj) (free (groups h.powers hj)) go a.waiting)
  rintro t ht l (x|x)
  · exact .inl x
  · exact .inr ((inSlice hs h hj _).mpr ⟨t,ht,x⟩)

def current (b : Plan) (d : Job) (κ : Bool) (heap : List Alloc) (v : ℕ → ℕ) :=
  buffer b d v (b.fast κ heap).init

def step (b : Plan) (d : Job) (κ : Bool) (r : ℕ) :=
  Tile.pass d.toRow b.n κ (gap b κ r) (Tile.bits κ r)

theorem step_small (b : Plan) (d : Job) (κ : Bool) (r : ℕ) (v : ℕ → ℕ) :
    Small (step b d κ r v) := pass_small _ _ _ _ _ _

theorem resumed {s t : Thread} (a : Live s t) : Live (resume s) (resume t) :=
  ⟨a.adv.pc,a.safe,a.reg⟩

theorem onePhase (u : Ready κ b d heap c) (hr : 0 < r) (hl : r ≤ b.n.log2)
    (live : Joined b d κ c r prev x) (small : Small v)
    (mem : x.mem = current b d κ heap v) :
    ∃ y : State b.Tiles,
      y.mem = current b d κ heap (step b d κ r v) ∧ Stable b c x y ∧
      Joined b d κ c (left κ r) (update b κ r) y ∧
      Phase b κ heap c (gap b κ r) (Tile.bits κ r) (advance x) y := by
  let P := b.fast κ heap
  let N := current b d κ heap (step b d κ r v)
  have h : Round b κ r (Tile.bits κ r) := ⟨u.h,hr,hl,rfl⟩
  have w : JobPass κ b d heap c (gap b κ r) (Tile.bits κ r) v x.mem N :=
    ⟨u,h.fit,small,by rw [mem];exact filled _ _ _ _ _,filled _ _ _ _ _⟩
  have move (a : b.Lane) :=
    (Moves.pureStart (enterPass (d:=d) κ (c,a) hr (usesWarp b κ r prev))
      ((body (t:=(c,a)) h w).after (nextGate u.h hr hl (c,a)))) _ (resumed (live a))
  choose f go post using move
  refine ⟨⟨fun t => f t.2,N⟩,rfl,?_,post,go⟩
  intro l a
  rw [mem]
  exact keep_tables _ _ l a

theorem first (u : Ready κ b d heap c) :
    ∃ x : State b.Tiles, x.mem = current b d κ heap (startRow b d κ) ∧
      Joined b d κ c b.n.log2 false x ∧ Prefix b d κ heap c x := by
  let P := b.fast κ heap
  have move (a : b.Lane) := toFirstGate (t:=(c,a)) u _ (.refl rfl)
  choose f go post using move
  let x : State b.Tiles := ⟨fun t => f t.2,firstBuffer b d κ heap⟩
  have live : Joined b d κ c b.n.log2 false x := post
  have atB := live.atBarrier heap
  have eq : usesWarp b κ b.n.log2 false = short b := by simp [usesWarp]
  rw [eq] at atB
  refine ⟨x,rfl,live,(u.h.shapeOf heap).raiseBlock (whole b) atB ?_⟩
  refine Flexible.independent (c:=c) (fun _ => d.read b) (written b c) (fun _ x => x)
    (fun _ _ _ => Or.inl) ?_ ?_ go atB.waiting
  · intro l
    rw [cover u.h]
    exact ⟨fun ⟨i,x⟩ => ⟨(c,i),rfl,x⟩,fun ⟨t,_,x⟩ => ⟨t.2,x⟩⟩
  · intro i j l a b
    exact unique a (b.resolve_left (area_read (within u.h a)))

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

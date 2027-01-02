import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileBlock
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.Ntt

/-! # Both shared-memory transforms for arbitrary valid batches -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}


variable {ds : ℕ → Job} {numOut : ℕ}

def scratch (b : Plan) (ds : ℕ → Job) (v : b.Index → ℕ → ℕ) (M : Mem) :=
  SharedArray.fill M name b.count 4 (2*b.n)
    (fun i => if h : i < b.count then bank b (ds i) (v ⟨i,h⟩) else fun _ => 0)

def result (b : Plan) (ds : ℕ → Job) (κ : Bool) (v : b.Index → ℕ → ℕ) (M : Mem) :=
  Word.scatter (scratch b ds v M) b.count (fun i =>
    (ds i).output.edits b.w b.n (Tile.result (ds i).toRow b.n κ))

variable {a : b.Index → ℕ → ℕ}

theorem result_lt (h : b.Tiled κ) (d : Job) (i : ℕ) :
    Tile.result d.toRow b.n κ i < 2^(8*b.w) := by
  rw [h.four]
  exact Tile.result_small _ _ _ i

theorem result_at (h : b.Tiled κ) (sep : Separate b ds) (M : Mem) (c : b.Index) :
    (ds c).output.holds (result b ds κ a M) b.w b.n (Tile.result (ds c).toRow b.n κ) :=
  Span.scatter (w:=fun _ => b.w) (n:=fun _ => b.n)
    (a:=fun j => (ds j).output) (v:=fun j => Tile.result (ds j).toRow b.n κ)
    c.isLt (fun j _ => result_lt h (ds c) j) (fun j hj l x y =>
      congrArg Fin.val (sep.output c ⟨j,hj⟩ l x y))

theorem frame (l : Loc) (miss : ∀ c : b.Index, ¬ changes b (ds c) c l) :
    result b ds κ a M l = M l := by
  refine (Word.scatter_miss (fun j hj h => miss ⟨j,hj⟩ (.inr (Span.touches.mp h)))).trans ?_
  exact SharedArray.outside (by decide) (fun c hc h => miss ⟨c,hc⟩ (.inl h))

theorem output_eq (h : b.Tiled κ) (sep : Separate b ds) (c : b.Index) (l : Loc)
    (w : changes b (ds c) c l) :
    (ds c).image b (current b (ds c) κ heap (a c)) (Tile.result (ds c).toRow b.n κ) l =
      result b ds κ a (b.fast κ heap).init l := by
  let M := (b.fast κ heap).init
  rcases w with x|⟨i,hi,j,hj,rfl⟩
  · refine (Span.outside h.wpos (area_dest x)).trans ?_
    have skip : result b ds κ a M l = scratch b ds a M l :=
      Word.scatter_miss (fun j hj t => area_dest (d:=ds j) (b:=b) x (Span.touches.mp t))
    refine Eq.trans ?_ skip.symm
    obtain ⟨i,hi,j,hj,rfl⟩ := x
    have z : contents b (ds c) c (a c) (scratch b ds a M) := by
      have ok := SharedArray.filled (name:=name) (M:=M) (w:=4) (count:=2*b.n)
        (f:=fun i => if g : i < b.count then bank b (ds i) (a ⟨i,g⟩) else fun _ => 0) c.isLt
      rw [dite_eq_left c.isLt] at ok
      exact ok
    exact (filled M b (ds c) c (a c) i hi j hj).trans (z i hi j hj).symm
  · have src : (ds c).output.holds
        ((ds c).image b (current b (ds c) κ heap (a c)) (Tile.result (ds c).toRow b.n κ))
        b.w b.n (Tile.result (ds c).toRow b.n κ) :=
      Span.painted (fun j _ => result_lt h (ds c) j)
    exact ((src i hi).2 j hj).trans (((result_at h sep M c i hi).2 j hj).symm)

theorem separate (sep : Separate b ds) (i j : b.Index) (l : Loc)
    (w : changes b (ds i) i l) (x : access b (ds j) j l ∨ changes b (ds j) j l) : i = j := by
  rcases w with u|u
  · rcases x with (r|r)|(r|r)
    · exact (area_read u r).elim
    · exact Fin.ext (SharedArray.owner u r)
    · exact Fin.ext (SharedArray.owner u r)
    · exact (area_dest u r).elim
  · apply sep.free i j l u
    rcases x with (r|r)|(r|r)
    · exact .inl (.inl r)
    · exact (area_dest r u).elim
    · exact (area_dest r u).elim
    · exact .inr r

/-- The existential records only the last contents of CTA-local scratch.
All global bytes and the complete evaluation of each row are fixed. -/
theorem run (h : b.Tiled κ) (placed : Placed heap) (sep : Separate b ds)
    (buf : ∀ c : b.Index, (ds c).Layout b c heap)
    (allowed : ∀ c : b.Index, isWritableAllocIdx numOut (ds c).output.slot = true)
    (adm : (b.native κ heap).Admits (Plan.kernel κ))
    (data : ∀ c : b.Index, (ds c).Data b (b.fast κ heap).init) :
    let P := b.fast κ heap
    ∃ a, Total P numOut (fun z => Ended P z ∧ z.mem = result b ds κ a P.init) (initial P) := by
  let P := b.fast κ heap
  have u (c : b.Index) : Ready κ b (ds c) heap c :=
    ⟨h,placed,buf c,sep.privateAt c,adm,data c⟩
  choose y a go done out using fun c => block (u c)
  refine ⟨a,PtxSym.Block.collect (P:=P) (R:=fun c => access b (ds c) c)
    (W:=fun c => changes b (ds c) c) (separate sep) ?_ frame ?_⟩
  · rintro c _ (⟨_,_,_,_,rfl⟩|⟨_,_,_,_,rfl⟩)
    · cases κ <;> rfl
    · exact allowed c
  · intro c
    refine ⟨y c,go c,done c,?_⟩
    intro l w
    rw [out c]
    exact output_eq h sep c l w

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

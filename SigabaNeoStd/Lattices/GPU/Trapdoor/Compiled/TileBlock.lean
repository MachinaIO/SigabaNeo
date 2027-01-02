import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileStoreForward
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.TileStoreInverse

/-! # All lanes leave the last rendezvous and drain the tile -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Transform Transform.Tile

set_option maxRecDepth 16384
set_option maxHeartbeats 4200000

variable {b : Plan} {d : Job} {heap : List Alloc} {c : b.Index} {t : b.Tiles} {a : b.Lane}
  {i j k r s g : ℕ} {κ : Bool} {v : ℕ → ℕ} {M N : Mem} {e : Env Reg Loc} {R W : Loc → Prop}


variable {x y : State b.Tiles} {w : Bool} {l : Loc}

def stores (b : Plan) (d : Job) (a : b.Lane) (l : Loc) := ∃ k < 4, outgoing b d a k l
def changes (b : Plan) (d : Job) (c : b.Index) (l : Loc) := area b c l ∨ d.dest b l

theorem stores_iff (l : Loc) :
    outgoing b d a 0 l ∨ outgoing b d a 1 l ∨ outgoing b d a 2 l ∨ outgoing b d a 3 l ↔
    stores b d a l := by
  constructor
  · rintro (x|x|x|x)
    · exact ⟨0,by decide,x⟩
    · exact ⟨1,by decide,x⟩
    · exact ⟨2,by decide,x⟩
    · exact ⟨3,by decide,x⟩
  · rintro ⟨k,hk,x⟩
    interval_cases k <;> tauto

theorem outputCover (h : b.Tiled κ) (l : Loc) :
    d.dest b l ↔ ∃ t, Flexible.block c t ∧ stores b d t.2 l := by
  constructor
  · rintro ⟨j,hj,x⟩
    obtain ⟨a,k,hk,rfl⟩ := idx_owner h hj
    exact ⟨(c,a),rfl,k,hk,x⟩
  · rintro ⟨t,_,k,hk,x⟩
    exact ⟨_,idx_lt h t.2 hk,x⟩

theorem Ready.outFree (u : Ready κ b d heap c) (hk : k < 4)
    (l : Loc) (x : outgoing b d a k l) : ¬ readingBack b d c l := by
  have w : d.dest b l := ⟨_,idx_lt u.h a hk,x⟩
  exact fun h => h.elim (u.free.protect l w) (fun z => area_dest z w)

theorem Ready.uniqueOut (u : Ready κ b d heap c) (i j : b.Lane) (l : Loc)
    (x : stores b d i l) (y : readingBack b d c l ∨ stores b d j l) : i = j := by
  obtain ⟨p,hp,z⟩ := x
  obtain ⟨q,_,e⟩ := y.resolve_left (u.outFree hp l z)
  apply Fin.ext
  rw [← idx_mod b i p,Span.unique z e,idx_mod]

theorem leave (u : Ready κ b d heap t.1) (sm : Tile.Small v) :
    let P := b.fast κ heap
    Moves P t (readingBack b d t.1) (stores b d t.2)
      (current b d κ heap v) (putRow b d κ heap v)
      (drain κ b d t) (point (P.env t).code.length []) := by
  cases κ
  · have go := (F.store0 (t:=t) u sm).chain ((F.store1 (t:=t) u sm).chain
      ((F.store2 (t:=t) u sm).chain (F.store3 (t:=t) u sm) (u.outFree (by decide)))
        (u.outFree (by decide))) (u.outFree (by decide))
    exact (go.after (F.exit t)).cast stores_iff
  · have go := (I.store0 (t:=t) u sm).chain ((I.store1 (t:=t) u sm).chain
      ((I.store2 (t:=t) u sm).chain (I.store3 (t:=t) u sm) (u.outFree (by decide)))
        (u.outFree (by decide))) (u.outFree (by decide))
    exact (go.after (I.exit t)).cast stores_iff

def Finished (b : Plan) (κ : Bool) (heap : List Alloc) (c : b.Index) (y : State b.Tiles) :=
  ∀ a, (y.thread (c,a)).pc = ((b.fast κ heap).env (c,a)).code.length ∧
    (y.thread (c,a)).fault = false

theorem lastPart (u : Ready κ b d heap c) (sm : Tile.Small v)
    (mem : x.mem = current b d κ heap v) (live : Joined b d κ c 0 w x) :
    ∃ y, Spec (b.fast κ heap) (Flexible.block c) 2 (readingBack b d c) (d.dest b) (advance x) y ∧
      Finished b κ heap c y ∧ y.mem = putRow b d κ heap v := by
  let P := b.fast κ heap
  have move (a : b.Lane) :=
    (Moves.pureStart (enterDrain (d:=d) κ (c,a) (usesWarp b κ 0 w))
      (leave (t:=(c,a)) u sm)) _ (resumed (live a))
  choose f go post using move
  let y : State b.Tiles := ⟨fun t => f t.2,putRow b d κ heap v⟩
  have done : Finished b κ heap c y := fun i => ⟨(post i).pc,(post i).safe⟩
  have halt (t : b.Tiles) (e : t.1 = c) : (y.thread t).pc = (P.env t).code.length := by
    obtain ⟨c',a⟩ := t
    change c' = c at e
    subst c'
    exact (done a).1
  refine ⟨y,?_,done,rfl⟩
  have work : Spec P (Flexible.block c) 0 (readingBack b d c) (d.dest b) (advance x) y := by
    refine Flexible.independent (c:=c) (fun _ => readingBack b d c) (stores b d)
      (fun _ h => h) (fun _ _ _ => id) (outputCover u.h) u.uniqueOut ?_
      (fun t a => .inl (halt t a))
    intro i
    rw [show (advance x).mem = _ from mem]
    exact go i
  apply work.liftFinal 2
  intro t sc ht _ hs
  have off := List.getElem?_eq_none (halt t ht).ge
  cases sc <;> simp [reached,off] at hs

theorem block (u : Ready κ b d heap c) :
    let P := b.fast κ heap
    ∃ y v, Spec P (Flexible.block c) 2 (access b d c) (changes b d c) (initial P) y ∧
      Finished b κ heap c y ∧
      y.mem = d.image b (current b d κ heap v) (Tile.result d.toRow b.n κ) := by
  obtain ⟨x,a,w,past,live,sm,mem,last⟩ := allPasses u
  obtain ⟨y,go,h,eq⟩ := lastPart u sm mem live
  refine ⟨y,a,?_,h,by rw [eq,putRow,last]⟩
  have keep : ∀ l, readingBack b d c l → ¬area b c l →
      (b.fast κ heap).init l = x.mem l := by
    intro l r n
    rw [mem]
    exact keep_read a l (.inl (r.resolve_right n))
  have rest : ∀ l, area b c l → ¬d.dest b l → x.mem l = y.mem l := by
    intro l _ n
    rw [mem,eq]
    exact (Span.outside u.h.wpos n).symm
  refine (Spec.seq past go keep rest).inputs ?_
  exact fun l r => r.elim id (fun a => a.elim (fun h => .inl (.inl h)) Or.inr)

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Ntt.Blocked

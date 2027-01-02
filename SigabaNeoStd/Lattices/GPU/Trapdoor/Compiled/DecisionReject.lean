import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionPost
import SigabaNeoStd.GPU.PTX.Block.PairStore

/-! # Forwarding a nonzero key status without reading the proposal -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits

set_option maxRecDepth 40960
set_option maxHeartbeats 5100000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


def keyInput (p : Plan) (l : Loc) := Word.Param l ∨ bytes 7 p.s.keyStatus 4 l
def status (p : Plan) := bytes 3 p.s.drawStatus 4
def flag (p : Plan) (M : Mem) (x : ℕ) := Word.put M 3 p.s.drawStatus 4 x

theorem status_own (l : Loc) (h : p.status l) : p.own l := by
  obtain ⟨_,_,rfl⟩ := h
  exact .inl ⟨_,rfl⟩

theorem Link.draw_lt (b : Link p heap d) : p.addr.draw+p.s.drawStatus < 2^64 := by
  have := b.layout.drawFlag.end_le b.placed
  omega

theorem Link.writeFlag (b : Link p heap d) (t : Id)
    (h : Word.At M 3 p.s.drawStatus 4 x) :
    Store ((p.prog heap).env t) M .generic 4 (disp (flagAddress p.s p.addr.draw)) x p.status := by
  rw [flag_eq b.valid.shape b.draw_lt,disp_eq b.draw_lt]
  exact h.store (b.layout.drawFlag.generic b.placed b.adm p.mode.regular rfl t.1 t.2
    (by decide) (show 0 < 1 by decide))

theorem atFlag (p : Plan) (M : Mem) (hx : x < 2^32) :
    Word.At (p.flag M x) 3 p.s.drawStatus 4 x := by
  have e := Word.stored M 3 p.s.drawStatus 4 x
  rw [Nat.mod_eq_of_lt (show x < 2^(8*4) from hx)] at e
  exact e

def shortAddr (s : Shape) (draw : ℕ) :=
  let a := ((s.count+s.dim)%2^64*extend s.n)%2^64
  let b := aligned (((a <<< 3)%2^64+15)%2^64)
  ((((((s.width*extend s.n)%2^64) <<< 4)%2^64+draw)%2^64+b)%2^64)

theorem short_eq {s : Shape} (h : s.Valid) (draw : ℕ) : shortAddr s draw = flagAddress s draw := by
  rw [shortAddr,flagAddress,wide_eq (Norm.w32 h) (Norm.n32 h),
    extend_eq (Norm.n32 h),extend_eq h.dim,extend_eq (show s.count < 2^32 by have := h.towers;omega),
    Nat.mod_eq_of_lt (show s.width*s.n < 2^64 from h.cells_range.2.trans_lt (by decide))]

theorem Link.fail (b : Link p heap d) (first : p.mode = .first) (bad : d.keyFlag ≠ 0)
    (t : Id) :
    let P := p.prog heap
    ∃ z, Lane P t p.keyInput P.init (p.flag P.init d.keyFlag) (P.env t).start z
      (leader p.status t) ∧ finished P t z := by
  let P := p.prog heap
  let Y := p.flag P.init d.keyFlag
  have hc := (p.device heap).code t
  rw [first] at hc
  have args := b.params t
  have read : ∀ l, Word.Param l → p.keyInput l := fun _ => Or.inl
  have test := b.test first t read (fun _ => Or.inr)
  have bound : d.keyFlag < 2^32 := (b.input.keyFlag first).1
  have g := (isZero32_eq bound).trans (decide_eq_false bad)
  have follower := nonzero32_eq (x:=t.2.val) (by omega)
  have step : Moves P t p.keyInput (leader p.status t) P.init Y
      (p.keyTest d.keyFlag t.2) (haltPoint p.mode) := by
    rw [leader,first]
    split
    next hl =>
      rw [decide_eq_false (not_not.mpr hl)] at follower
      have store := b.writeFlag t (atFlag p P.init bound)
      rw [← short_eq b.valid.shape] at store
      refine moves (path:=.read (.block 1 [] (.branch false (.block 2 [] (.branch false
        (.block 10 [.load p.s.width] .stop))))) (.send p.status false
          (.read (.branch true .stop) .stop))) hc (by simp [TransferPath.writes,blank]) ?_
      exact path%[1,congrArg some g,2,congrArg some follower,5,
        Word.load_param args.width read [],4,rfl,store,True.intro,rfl,rfl,rfl,True.intro]
    next hl =>
      rw [decide_eq_true hl] at follower
      refine moves (path:=.read (.block 1 [] (.branch false (.block 2 [] (.branch true .stop))))
        .stop) hc (fun _ => Iff.rfl) ?_
      exact path%[1,congrArg some g,2,congrArg some follower,rfl,rfl,True.intro]
  obtain ⟨z,pre,hz⟩ := Moves.before test step _ (start p heap t)
  obtain ⟨u,q,endStep⟩ := stop p heap t blank P.init Y hz
  exact ⟨u,pre.pureEnd q,endStep⟩

theorem Link.reject (b : Link p heap d) (first : p.mode = .first) (bad : d.keyFlag ≠ 0)
    {n : ℕ} (ok : isWritableAllocIdx n 3 = true) :
    let P := p.prog heap
    Total P n (fun y => Ended P y ∧ y.mem = p.flag P.init d.keyFlag) (initial P) := by
  classical
  let P := p.prog heap
  let Y := p.flag P.init d.keyFlag
  choose f paths halt using b.fail first bad
  have go : Block.Spec P (blockOf zero) 2 p.keyInput p.status (initial P) ⟨f,Y⟩ := by
    refine blockLanes (p.device heap).geom (fun _ => p.keyInput) (leader p.status)
      (fun _ _ _ => id) ?_ ?_ (fun t _ => paths t) (fun t _ => .inl (halt t).1)
    · exact fun _ => ⟨fun h => ⟨lead,rfl,h⟩,fun ⟨_,_,h⟩ => (only_leader h).2⟩
    · intro t u _ _ l a e
      obtain ⟨z,w⟩ := only_leader a
      rcases e with (⟨_,_,e⟩|⟨_,_,e⟩)|h
      · obtain ⟨_,_,rfl⟩ := w;cases e
      · obtain ⟨_,_,rfl⟩ := w;cases e
      · exact Prod.ext (Subsingleton.elim _ _) (Fin.ext (z.trans (only_leader h).1.symm))
  rw [allThreads] at go
  refine go.terminal ?_ halt (fun _ h => (Word.frame _ h).symm)
  rintro _ ⟨_,_,rfl⟩
  exact ok

end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

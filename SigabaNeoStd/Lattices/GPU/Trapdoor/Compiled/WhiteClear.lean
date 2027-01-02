import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteZero
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WhiteReserve

/-! # Zero filling and reporting exhaustion on lane zero -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Warp64 Ballot

set_option maxRecDepth 24576
set_option maxHeartbeats 3600000


variable {p : Plan} {heap : List Alloc} {M N : Mem} {x : State p.Id} {s z : Thread}
  {u : p.Id} {a : Round p} {i j k n : ℕ} {r : Round.Result} {tape : WordTape} {l : Loc}
  {R W : WriteSet}


def contribution {p : Plan} (u : p.Id) (v : ℕ) := if lane u = 0 then v else 0

namespace Clear

theorem header (f : Input p heap tape M) (hu : members k u) (hj : j < p.need k) :
    Moves (p.prog heap) u p.common blank M N (clearStart p k j u)
      (if j+lane u < p.need k then body p k (j+lane u) u else atEnd u) := by
  have hi := lane_lt u
  have le := p.need_lt k
  have e : (j+AluOp.apply (.and 32) [u.2.val%64,31])%2^32 = j+lane u := by
    rw [Plan.lane_word,Nat.mod_eq_of_lt (by omega)]
  have g := (congrArg (fun n => taken (geU 32 n (p.need k))) e).trans
    ((congrArg IntOp.taken (geU_eq (by omega) (by omega))).trans (taken_bit _))
  split
  · rename_i lt
    have test := g.trans (decide_eq_false (not_le.mpr lt))
    have addr := (congrArg (fun n => (((p.draw+(AluOp.apply (.shr 64 false)
      [Linear.atWidth (Linear.dims p.s.coords) u.1 u.2 64,5] <<< 10)%2^64)%2^64+IntOp.wide n 8)%2^64))
        e).trans (start_addr f hu lt)
    refine moves (C:=white_kernel.body)
      (path:=.read (.block 4 [] (.branch false (.block 23 [] .stop))) .stop)
      rfl (fun _ => Iff.rfl) ?_
    exact path%[4,congrArg some test,23,rfl,rfl,congrArg some e,congrArg some addr,kept% 2]
  · rename_i ge
    have test := g.trans (decide_eq_true (not_lt.mp ge))
    refine moves (C:=white_kernel.body)
      (path:=.read (.block 4 [] (.branch true .stop)) .stop) rfl (fun _ => Iff.rfl) ?_
    exact path%[4,congrArg some test,rfl,rfl,kept% 1]

theorem stores (f : Input p heap tape M) (hu : members k u) (hj : j < p.need k)
    (out : p.Filled N k j Round.failed) :
    Moves (p.prog heap) u p.common (assigned p k (j+lane u)) M N
      (clearStart p k j u) (atEnd u) := by
  have start := header (N:=N) f hu hj
  by_cases lt : j+lane u < p.need k
  · rw [ite_eq_left lt] at start
    intro s live
    obtain ⟨x,l,hx⟩ := start s live
    obtain ⟨y,r,hy⟩ := loop f u out (Nat.le_add_right _ _) lt _ hx
    exact ⟨y,l.before r,hy⟩
  · rw [ite_eq_right lt] at start
    rw [assigned,Stride.empty (not_lt.mp lt)]
    exact start

theorem done (f : Input p heap tape M) (u : p.Id) (hs : Scalar.Live s (atEnd u))
    (allow : ∀ l, Word.Param l → R l) :
    Maximum.Path (p.prog heap) u p.status R M N (Maximum.halt (p.prog heap) u) s blank
      (contribution u 1) := by
  have test : taken (AluOp.apply (.setp .ne 32 true)
      [AluOp.apply (.and 32) [u.2.val%64,31],0]) = decide (lane u ≠ 0) := by
    rw [Plan.lane_word]
    exact (show ∀ i : Fin 32, taken (AluOp.apply (.setp .ne 32 true) [i.val,0]) =
      decide (i.val ≠ 0) from by decide) ⟨_,lane_lt u⟩
  unfold contribution
  split
  · rename_i yes
    have g := test.trans (decide_eq_false (not_not.mpr yes))
    have path : Moves (p.prog heap) u R blank M N (atEnd u) Plan.leader := by
      refine moves (C:=white_kernel.body)
        (path:=.read (.block 3 [] (.branch false .stop)) .stop) rfl (fun _ => Iff.rfl) ?_
      exact path%[3,congrArg some g,rfl,rfl,True.intro]
    obtain ⟨y,l,hy⟩ := path _ hs
    exact .before l (Plan.raiseFlag f u hy allow)
  · rename_i no
    have g := test.trans (decide_eq_true no)
    have path : Moves (p.prog heap) u R blank M N (atEnd u) Plan.exitPoint := by
      refine moves (C:=white_kernel.body)
        (path:=.read (.block 3 [] (.branch true .stop)) .stop) rfl (fun _ => Iff.rfl) ?_
      exact path%[3,congrArg some g,rfl,rfl,True.intro]
    obtain ⟨y,l,hy⟩ := path _ hs
    exact .before l (Plan.exit u hy)

theorem fail (f : Input p heap tape M) (hu : members k u) (hj : j < p.need k)
    (out : p.Filled N k j Round.failed) (hs : Scalar.Live s (clearStart p k j u))
    (allow : ∀ l, p.common l → R l) :
    Maximum.Path (p.prog heap) u p.status R M N (Maximum.halt (p.prog heap) u) s
      (assigned p k (j+lane u)) (contribution u 1) := by
  obtain ⟨y,l,hy⟩ := stores f hu hj out _ hs
  simpa only [blank,or_false] using Maximum.Path.segment (l.read allow)
    (done (N:=N) f u hy (fun l h => allow l (.inl h)))

end Clear


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.White

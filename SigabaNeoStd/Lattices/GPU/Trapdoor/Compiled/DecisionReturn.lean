import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionStash

/-! # Return or save all live words for the next refinement -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Digits SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX

set_option maxRecDepth 65536
set_option maxHeartbeats 15000000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


variable {y : ℕ}

def endPoint (p : Plan) (y : ℕ) (o : Option Bool) :=
  point (p.mode.atSite 1200 4718) ((p.mode.atSite 934 1365,Screen.code o)::
    (p.contractWords y ++ p.mode.atSite [(2,1835008)]
      [(4,p.work),(13,262216),(33,1835072),(559,(p.work+68)%2^64)]))

theorem Link.suspend (b : p.Link heap d) (fb : p.Fallback heap d x M) (y : ℕ) :
    Moves (p.prog heap) lead p.laterReads p.suspended M (p.save d x y M)
      (p.endPoint y none) (haltPoint p.mode) := by
  have hc := (p.device heap).code lead
  have args := fb.1.same.args b
  have store := b.writeFlag lead (p.save_flag d x y M)
  have ld := readStash fb.2.1 heap
  have word := b.persistSum M x y
  have last := b.persistTail M x y
  unfold endPoint contractWords haltPoint suspended
  cases e : p.mode with
  | first =>
    have coin := b.persistCoin fb.1.same x y
    rw [e] at hc
    simp only [tailStore,saveAddr,e,Mode.atSite] at coin word last
    refine moves (path:=.read
          (.block 22 [.load p.addr.draw,.vector [p.s.width,p.s.dim],
            .load p.s.n,.vector [p.s.count,p.s.digits]] .stop)
        (.send p.status true (.read
          (.block 1 [] (.branch false
          (.block 15 [.load p.coin,
            .load p.work,
            .load (d.comparison 0),
            .load p.s.n,
            .load p.s.stride,
            .load p.s.tiles] .stop)))
        (.send (bytes 3 (p.baseCoin+8*0) 8) true (.read
          (.block 1 [.load (d.comparison 1)] .stop)
        (.send (bytes 3 (p.baseCoin+8*1) 8) true (.read
          (.block 1 [.load (d.comparison 2)] .stop)
        (.send (bytes 3 (p.baseCoin+8*2) 8) true (.read
          (.block 1 [.load (Fixed.word x 0)] .stop)
        (.send (bytes 3 (p.baseSum+4*0) 4) true (.read
          (.block 1 [.load (Fixed.word x 1)] .stop)
        (.send (bytes 3 (p.baseSum+4*1) 4) true (.read
          (.block 1 [.load (Fixed.word x 2)] .stop)
        (.send (bytes 3 (p.baseSum+4*2) 4) true (.read
          (.block 1 [.load (Fixed.word x 3)] .stop)
        (.send (bytes 3 (p.baseSum+4*3) 4) true (.read
          (.block 1 [.load (Fixed.word x 4)] .stop)
        (.send (bytes 3 (p.baseSum+4*4) 4) true (.read
          (.block 1 [.load (Fixed.word x 5)] .stop)
        (.send (bytes 3 (p.baseSum+4*5) 4) true (.read
          (.block 1 [.load (Fixed.word x 6)] .stop)
        (.send (bytes 3 (p.baseSum+4*6) 4) true (.read
          (.block 1 [.load (Fixed.word x 7)] .stop)
        (.send (bytes 3 (p.baseSum+4*7) 4) true (.read
          (.block 1 [.load (Fixed.word x 8)] .stop)
        (.send (bytes 3 (p.baseSum+4*8) 4) true (.read
          (.block 1 [.load (Fixed.word x 9)] .stop)
        (.send (bytes 3 (p.baseSum+4*9) 4) true (.read
          (.block 1 [.load (Fixed.word x 10)] .stop)
        (.send (bytes 3 (p.baseSum+4*10) 4) true
        (.send (bytes 3 (p.baseTail+4*0) 4) true
        (.send (bytes 3 (p.baseTail+4*1) 4) true
        (.send (bytes 3 (p.baseTail+4*2) 4) true
        (.send (bytes 3 (p.baseTail+4*3) 4) true
        (.send (bytes 3 (p.baseTail+4*4) 4) true
        (.send (bytes 3 (p.baseTail+4*5) 4) true
        (.send (bytes 3 (p.baseTail+4*6) 4) true
        (.send (bytes 3 (p.baseTail+4*7) 4) true .stop)))))))))))))))))))))))))))))))))))))) hc (fun _ => Iff.rfl) ?_
    exact path%[2,Word.load_param args.draw p.later_param [],4,rfl,Word.vector_param args.dimensions p.later_param [],1,
      Word.load_param args.n p.later_param [],1,rfl,Word.vector_param args.shape p.later_param [],10,rfl,store,
      p.distinctRead _ _,1,rfl,Word.load_param args.coin p.later_param [],3,
      Word.load_param args.work p.later_param [],1,b.again fb.1.same e 0 (by decide),
      Word.load_param args.n p.later_param [],Word.load_param args.stride p.later_param [],1,
      Word.load_param args.tiles p.later_param [],4,rfl,coin 0 (by decide),p.distinctRead _ _,
      b.again fb.1.same e 1 (by decide),rfl,coin 1 (by decide),p.distinctRead _ _,
      b.again fb.1.same e 2 (by decide),rfl,coin 2 (by decide),p.distinctRead _ _,ld 0 (by decide),rfl,
      word 0 (by decide),p.distinctRead _ _,ld 1 (by decide),rfl,word 1 (by decide),p.distinctRead _ _,
      ld 2 (by decide),rfl,word 2 (by decide),p.distinctRead _ _,ld 3 (by decide),rfl,word 3 (by decide),
      p.distinctRead _ _,ld 4 (by decide),rfl,word 4 (by decide),p.distinctRead _ _,ld 5 (by decide),rfl,
      word 5 (by decide),p.distinctRead _ _,ld 6 (by decide),rfl,word 6 (by decide),p.distinctRead _ _,
      ld 7 (by decide),rfl,word 7 (by decide),p.distinctRead _ _,ld 8 (by decide),rfl,word 8 (by decide),
      p.distinctRead _ _,ld 9 (by decide),rfl,word 9 (by decide),p.distinctRead _ _,ld 10 (by decide),rfl,
      word 10 (by decide),p.distinctRead _ _,last 0 (by decide),p.distinctRead _ _,last 1 (by decide),
      p.distinctRead _ _,last 2 (by decide),p.distinctRead _ _,last 3 (by decide),p.distinctRead _ _,
      last 4 (by decide),p.distinctRead _ _,last 5 (by decide),p.distinctRead _ _,last 6 (by decide),
      p.distinctRead _ _,last 7 (by decide),p.distinctRead _ _,rfl,True.intro]
  | refill =>
    have positive := (branch_ne b.valid.round_lt (by decide : 0 < 2^32)).trans
      (decide_eq_true (Nat.ne_of_gt (b.valid.positive e)))
    rw [e] at hc
    simp only [tailStore,saveAddr,e,Mode.atSite] at word last
    refine moves (path:=.read
          (.block 20 [.load p.addr.draw,.vector [p.s.width,p.s.dim],
            .load p.s.n,.vector [p.s.count,p.s.digits]] .stop)
        (.send p.status true (.read
          (.block 1 [] (.branch false
          (.block 2 [.load p.round] (.branch true
          (.block 9 [.load p.s.n,
            .load p.s.stride,
            .load p.s.tiles,
            .load (Fixed.word x 0)] .stop)))))
        (.send (bytes 3 (p.baseSum+4*0) 4) true (.read
          (.block 1 [.load (Fixed.word x 1)] .stop)
        (.send (bytes 3 (p.baseSum+4*1) 4) true (.read
          (.block 1 [.load (Fixed.word x 2)] .stop)
        (.send (bytes 3 (p.baseSum+4*2) 4) true (.read
          (.block 1 [.load (Fixed.word x 3)] .stop)
        (.send (bytes 3 (p.baseSum+4*3) 4) true (.read
          (.block 1 [.load (Fixed.word x 4)] .stop)
        (.send (bytes 3 (p.baseSum+4*4) 4) true (.read
          (.block 1 [.load (Fixed.word x 5)] .stop)
        (.send (bytes 3 (p.baseSum+4*5) 4) true (.read
          (.block 1 [.load (Fixed.word x 6)] .stop)
        (.send (bytes 3 (p.baseSum+4*6) 4) true (.read
          (.block 1 [.load (Fixed.word x 7)] .stop)
        (.send (bytes 3 (p.baseSum+4*7) 4) true (.read
          (.block 1 [.load (Fixed.word x 8)] .stop)
        (.send (bytes 3 (p.baseSum+4*8) 4) true (.read
          (.block 1 [.load (Fixed.word x 9)] .stop)
        (.send (bytes 3 (p.baseSum+4*9) 4) true (.read
          (.block 1 [.load (Fixed.word x 10)] .stop)
        (.send (bytes 3 (p.baseSum+4*10) 4) true (.read
          (.block 1 [] .stop)
        (.send (bytes 3 (p.baseTail+4*0) 4) true
        (.send (bytes 3 (p.baseTail+4*1) 4) true
        (.send (bytes 3 (p.baseTail+4*2) 4) true
        (.send (bytes 3 (p.baseTail+4*3) 4) true
        (.send (bytes 3 (p.baseTail+4*4) 4) true
        (.send (bytes 3 (p.baseTail+4*5) 4) true
        (.send (bytes 3 (p.baseTail+4*6) 4) true
        (.send (bytes 3 (p.baseTail+4*7) 4) true .stop))))))))))))))))))))))))))))))))) hc (fun _ => Iff.rfl) ?_
    exact path%[Word.load_param args.draw p.later_param [],4,rfl,Word.vector_param args.dimensions p.later_param [],1,
      Word.load_param args.n p.later_param [],1,rfl,Word.vector_param args.shape p.later_param [],10,rfl,store,
      p.distinctRead _ _,1,rfl,Word.load_param args.round p.later_param [],1,congrArg some positive,
      Word.load_param args.n p.later_param [],Word.load_param args.stride p.later_param [],1,
      Word.load_param args.tiles p.later_param [],4,ld 0 (by decide),rfl,word 0 (by decide),p.distinctRead _ _,
      ld 1 (by decide),rfl,word 1 (by decide),p.distinctRead _ _,ld 2 (by decide),rfl,word 2 (by decide),
      p.distinctRead _ _,ld 3 (by decide),rfl,word 3 (by decide),p.distinctRead _ _,ld 4 (by decide),rfl,
      word 4 (by decide),p.distinctRead _ _,ld 5 (by decide),rfl,word 5 (by decide),p.distinctRead _ _,
      ld 6 (by decide),rfl,word 6 (by decide),p.distinctRead _ _,ld 7 (by decide),rfl,word 7 (by decide),
      p.distinctRead _ _,ld 8 (by decide),rfl,word 8 (by decide),p.distinctRead _ _,ld 9 (by decide),rfl,
      word 9 (by decide),p.distinctRead _ _,ld 10 (by decide),rfl,word 10 (by decide),p.distinctRead _ _,1,rfl,
      last 0 (by decide),p.distinctRead _ _,last 1 (by decide),p.distinctRead _ _,last 2 (by decide),
      p.distinctRead _ _,last 3 (by decide),p.distinctRead _ _,last 4 (by decide),p.distinctRead _ _,
      last 5 (by decide),p.distinctRead _ _,last 6 (by decide),p.distinctRead _ _,last 7 (by decide),
      p.distinctRead _ _,rfl,True.intro]

theorem Link.returnCode (b : p.Link heap d) (fb : p.Fallback heap d x M) (y : ℕ)
    (v : Bool) :
    Moves (p.prog heap) lead p.readSet p.status M (p.flag M (verdict (some v)))
      (p.endPoint y (some v)) (haltPoint p.mode) := by
  have hc := (p.device heap).code lead
  have args := fb.1.same.args b
  have store := b.writeFlag lead (p.atFlag M (x:=verdict (some v)) (by cases v <;> decide))
  unfold endPoint contractWords haltPoint
  cases e : p.mode with
  | first =>
    rw [e] at hc
    cases v <;> refine moves (path:=.read
          (.block 22 [.load p.addr.draw,.vector [p.s.width,p.s.dim],
            .load p.s.n,.vector [p.s.count,p.s.digits]] .stop)
        (.send p.status false (.read
          (.block 1 [] (.branch true .stop)) .stop))) hc (by simp [TransferPath.writes,blank]) ?_
    all_goals exact path%[2,Word.load_param args.draw p.param [],4,rfl,Word.vector_param args.dimensions p.param [],1,
      Word.load_param args.n p.param [],1,rfl,Word.vector_param args.shape p.param [],10,rfl,store,True.intro,1,
      rfl,rfl,rfl,True.intro]
  | refill =>
    rw [e] at hc
    cases v <;> refine moves (path:=.read
          (.block 20 [.load p.addr.draw,.vector [p.s.width,p.s.dim],
            .load p.s.n,.vector [p.s.count,p.s.digits]] .stop)
        (.send p.status false (.read
          (.block 1 [] (.branch true .stop)) .stop))) hc (by simp [TransferPath.writes,blank]) ?_
    all_goals exact path%[Word.load_param args.draw p.param [],4,rfl,Word.vector_param args.dimensions p.param [],1,
      Word.load_param args.n p.param [],1,rfl,Word.vector_param args.shape p.param [],10,rfl,store,True.intro,1,
      rfl,rfl,rfl,True.intro]

theorem Link.publish (b : p.Link heap d) (fb : p.Fallback heap d x M) (y : ℕ)
    (o : Option Bool) :
    p.Post heap M (p.endImage d x y (p.prog heap).init o) (p.endPoint y o) := by
  cases o with
  | some v =>
    exact issue (b.returnCode fb y v) status_own (fun _ _ h => Word.frame _ h)
      (fun l h => put_same _ _ _ (fb.1 l h))
  | none =>
    exact issue ((b.suspend fb y).read p.readLater) suspended_own
      (fun l _ h => (p.save_out d x y M l h).symm) (fun l h => p.save_same d x y (fb.1 l h))
end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

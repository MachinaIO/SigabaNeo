import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionTake

/-! # First pass over the low window and conditional high words -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec


set_option maxRecDepth 51200
set_option maxHeartbeats 10500000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


def edge (p : Plan) (x : ℕ) := point 723
  ([(594,p.skip),(599,p.cursor),(605,p.bits),(638,bit (Cmp.gt.on 32 false ((p.skip+6)%2^32) 10))] ++
    (p.firstWords x).take 6 ++ Mode.first.addresses p.work p.count 0)

theorem Valid.firstSix (v : p.Valid) (a : p.mode = .first)
    (src : p.Holds M 16 11 x) (dst : p.Holds N 27 8 (p.low x)) (heap : List Alloc) :
    Moves (p.prog heap) lead p.takeFrom (p.strip 27 6) M N p.beginRead (p.edge x) := by
  have hc := (p.device heap).code lead
  rw [a] at hc
  have h := v.skip_le
  have e : IntOp.narrow p.bits = p.bits := by have := p.bits_lt;unfold IntOp.narrow;omega
  rw [beginRead,a]
  refine moves (path:=.read (.branch false
        (.block 4 [.load (Fixed.word x (p.skip+0))] (.branch false
        (.block 5 [.load (Fixed.word x (p.skip+1))] .stop))))
      (.send (p.cell 27) true (.read
        (.block 1 [] (.branch false
        (.block 4 [.load (Fixed.word x (p.skip+1))] (.branch false
        (.block 4 [.load (Fixed.word x (p.skip+2))] .stop)))))
      (.send (p.cell 28) true (.read
        (.block 1 [] (.branch false
        (.block 4 [.load (Fixed.word x (p.skip+2))] (.branch false
        (.block 4 [.load (Fixed.word x (p.skip+3))] .stop)))))
      (.send (p.cell 29) true (.read
        (.block 1 [] (.branch false
        (.block 4 [.load (Fixed.word x (p.skip+3))] (.branch false
        (.block 4 [.load (Fixed.word x (p.skip+4))] .stop)))))
      (.send (p.cell 30) true (.read
        (.block 1 [] (.branch false
        (.block 4 [.load (Fixed.word x (p.skip+4))] (.branch false
        (.block 4 [.load (Fixed.word x (p.skip+5))] .stop)))))
      (.send (p.cell 31) true (.read
        (.block 1 [] (.branch false
        (.block 4 [.load (Fixed.word x (p.skip+5))] (.branch false
        (.block 4 [.load (Fixed.word x (p.skip+6))] .stop)))))
      (.send (p.cell 32) true .stop)))))))))))) hc (fun _ => Iff.rfl) ?_
  exact path%[rfl,v.directWord heap src 0 (by omega),3,congrArg some (p.readBranch 1 (by omega)),
    v.directWord heap src 1 (by omega),4,rfl,p.putRaw heap dst 0 (by decide) (p.takeFull x 0),
    take_free (p:=p) (i:=27) (by decide),1,congrArg some (p.readBranch 1 (by omega)),
    v.directWord heap src 1 (by omega),3,congrArg some (p.readBranch 2 (by omega)),
    v.directWord heap src 2 (by omega),3,rfl,p.putRaw heap dst 1 (by decide) (p.takeFull x 1),
    take_free (p:=p) (i:=28) (by decide),1,congrArg some (p.readBranch 2 (by omega)),
    v.directWord heap src 2 (by omega),3,congrArg some (p.readBranch 3 (by omega)),
    v.directWord heap src 3 (by omega),3,rfl,p.putRaw heap dst 2 (by decide) (p.takeFull x 2),
    take_free (p:=p) (i:=29) (by decide),1,congrArg some (p.readBranch 3 (by omega)),
    v.directWord heap src 3 (by omega),3,congrArg some (p.readBranch 4 (by omega)),
    v.directWord heap src 4 (by omega),3,rfl,p.putRaw heap dst 3 (by decide) (p.takeFull x 3),
    take_free (p:=p) (i:=30) (by decide),1,congrArg some (p.readBranch 4 (by omega)),
    v.directWord heap src 4 (by omega),3,congrArg some (p.readBranch 5 (by omega)),
    v.directWord heap src 5 (by omega),3,rfl,p.putRaw heap dst 4 (by decide) (p.takeFull x 4),
    take_free (p:=p) (i:=31) (by decide),1,congrArg some (p.readBranch 5 (by omega)),
    v.directWord heap src 5 (by omega),3,congrArg some (p.readBranch 6 (by omega)),
    v.directWord heap src 6 (by omega),3,rfl,p.putRaw heap dst 5 (by decide) (p.takeFull x 5),
    take_free (p:=p) (i:=32) (by decide),rfl,rfl,rfl,congrArg some e,rfl,congrArg some (p.takeFull x 0),
    congrArg some (p.takeFull x 1),congrArg some (p.takeFull x 2),congrArg some (p.takeFull x 3),
    congrArg some (p.takeFull x 4),congrArg some (p.takeFull x 5),kept% 6]

theorem Valid.firstEdge (v : p.Valid) (a : p.mode = .first)
    (src : p.Holds M 16 11 x) (dst : p.Holds N 27 8 (p.low x)) (heap : List Alloc)
    (d : Data) (hx : x < 2^352) :
    Moves (p.prog heap) lead p.takeFrom (p.strip 33 2) M N (p.edge x) (p.cutoffTest d x) := by
  have hc := (p.device heap).code lead
  rw [a] at hc
  have h := v.skip_le
  rw [cutoffTest,a]
  by_cases e : p.skip ≤ 2
  · refine moves (path:=.read
          (.block 1 [] (.branch false
          (.block 4 [.load (Fixed.word x (p.skip+6))] (.branch false
          (.block 4 [.load (Fixed.word x (p.skip+7))] .stop)))))
        (.send (p.cell 33) true (.read
          (.block 1 [] (.branch false
          (.block 4 [.load (Fixed.word x (p.skip+7))] (.branch false
          (.block 5 [.load (Fixed.word x (p.skip+8))] .stop)))))
        (.send (p.cell 34) true .stop)))) hc (fun _ => Iff.rfl) ?_
    exact path%[1,congrArg some (p.readBranch 6 (by omega)),v.directWord heap src 6 (by omega),3,
      congrArg some (p.readBranch 7 (by omega)),v.directWord heap src 7 (by omega),3,rfl,
      p.putRaw heap dst 6 (by decide) (show Window.raw x (p.skip+6) p.bits = p.shifted x 6 from rfl),
      take_free (p:=p) (i:=33) (by decide),1,congrArg some (p.readBranch 7 (by omega)),
      v.directWord heap src 7 (by omega),3,congrArg some (p.readBranch 8 (by omega)),
      v.directWord heap src 8 (by omega),4,rfl,
      p.putCvt heap dst 7 (by decide) (show Window.raw x (p.skip+7) p.bits = p.shifted x 7 from rfl),
      take_free (p:=p) (i:=34) (by decide),rfl,
      congrArg some ((congrArg IntOp.narrow (show Window.raw x (p.skip+7) p.bits = p.shifted x 7 from rfl)).trans (p.captured x 7 (by decide))),
      rfl,rfl,rfl,rfl,rfl,rfl,congrArg some (show Window.raw x (p.skip+6) p.bits = p.shifted x 6 from rfl),
      congrArg some (show Window.raw x (p.skip+7) p.bits = p.shifted x 7 from rfl),kept% 6]
  by_cases e₁ : p.skip = 3
  · refine moves (path:=.read
          (.block 1 [] (.branch false
          (.block 4 [.load (Fixed.word x (p.skip+6))] (.branch false
          (.block 4 [.load (Fixed.word x (p.skip+7))] .stop)))))
        (.send (p.cell 33) true (.read
          (.block 1 [] (.branch false
          (.block 4 [.load (Fixed.word x (p.skip+7))] (.branch true
          (.block 2 [] .stop)))))
        (.send (p.cell 34) true .stop)))) hc (fun _ => Iff.rfl) ?_
    exact path%[1,congrArg some (p.readBranch 6 (by omega)),v.directWord heap src 6 (by omega),3,
      congrArg some (p.readBranch 7 (by omega)),v.directWord heap src 7 (by omega),3,rfl,
      p.putRaw heap dst 6 (by decide) (show Window.raw x (p.skip+6) p.bits = p.shifted x 6 from rfl),
      take_free (p:=p) (i:=33) (by decide),1,congrArg some (p.readBranch 7 (by omega)),
      v.directWord heap src 7 (by omega),3,congrArg some (skipBranch v 8 (by omega) (by decide)),2,rfl,
      p.putCvt heap dst 7 (by decide) (p.takeShort hx 7 (by omega)),take_free (p:=p) (i:=34) (by decide),rfl,
      congrArg some ((congrArg IntOp.narrow (p.takeShort hx 7 (by omega))).trans (p.captured x 7 (by decide))),
      rfl,rfl,rfl,rfl,rfl,rfl,congrArg some (show Window.raw x (p.skip+6) p.bits = p.shifted x 6 from rfl),
      congrArg some (p.takeShort hx 7 (by omega)),kept% 6]
  · refine moves (path:=.read
          (.block 1 [] (.branch false
          (.block 4 [.load (Fixed.word x (p.skip+6))] (.branch true
          (.block 1 [] .stop)))))
        (.send (p.cell 33) true (.read
          (.block 1 [] (.branch true
          (.block 3 [] (.branch true
          (.block 2 [] .stop)))))
        (.send (p.cell 34) true .stop)))) hc (fun _ => Iff.rfl) ?_
    exact path%[1,congrArg some (p.readBranch 6 (by omega)),v.directWord heap src 6 (by omega),3,
      congrArg some (skipBranch v 7 (by omega) (by decide)),1,rfl,
      p.putRaw heap dst 6 (by decide) (p.takeShort hx 6 (by omega)),take_free (p:=p) (i:=33) (by decide),1,
      congrArg some (skipBranch v 7 (by omega) (by decide)),3,
      congrArg some (skipBranch v 8 (by omega) (by decide)),2,rfl,
      p.putCvt heap dst 7 (by decide) (p.takeEmpty hx 7 (by omega)),take_free (p:=p) (i:=34) (by decide),rfl,
      congrArg some ((congrArg IntOp.narrow (p.takeEmpty hx 7 (by omega))).trans (p.captured x 7 (by decide))),
      rfl,rfl,rfl,rfl,rfl,rfl,congrArg some (p.takeShort hx 6 (by omega)),
      congrArg some (p.takeEmpty hx 7 (by omega)),kept% 6]
end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionNextSix

/-! # Final indirect reads of the refinement window -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec


set_option maxRecDepth 65536
set_option maxHeartbeats 12600000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


theorem Link.refillEdge (b : p.Link heap d) (r : p.mode = .refill)
    (src : p.Holds M 16 11 x) (dst : p.Holds N 27 8 (p.low x))
    (same : p.Same heap M) (hx : x < 2^352) :
    Moves (p.prog heap) lead p.takeFrom (p.strip 33 2) M N (p.atWord d x 6) (p.cutoffTest d x) := by
  have hc := (p.device heap).code lead
  rw [r] at hc
  have v := b.valid
  have h := v.skip_le
  have args := same.args b
  rw [cutoffTest,r]
  by_cases e : p.skip ≤ 2
  · refine moves (path:=.read
          (.block 10 [.vector [p.s.scale,p.s.gap]] (.branch false
          (.block 4 [.load (Fixed.word x (p.skip+6))] (.branch false
          (.block 6 [.load (Fixed.word x (p.skip+7))] .stop)))))
        (.send (p.cell 33) true (.read
          (.block 19 [.load p.s.n,
            .load p.s.stride,
            .load p.s.tiles,
            .load (Fixed.word d.tail 6),.vector [p.s.scale,p.s.gap]] (.branch false
          (.block 4 [.load (Fixed.word x (p.skip+7))] (.branch false
          (.block 6 [.load (Fixed.word x (p.skip+8))] .stop)))))
        (.send (p.cell 34) true (.read
          (.block 9 [.load p.s.n,
            .load p.s.stride,
            .load p.s.tiles,
            .load (Fixed.word d.tail 7)] (.branch true .stop)) .stop))))) hc (fun _ => Iff.rfl) ?_
    exact path%[rfl,Word.vector_param args.exponents (take_param (p:=p)) [],9,congrArg some (p.readBranch 6 (by omega)),
      v.fetchWord heap src 6 0 (by omega),3,congrArg some (p.readBranch 7 (by omega)),
      v.fetchWord heap src 6 1 (by omega),5,rfl,
      p.putCvt heap dst 6 (by decide) (show Window.raw x (p.skip+6) p.bits = p.shifted x 6 from rfl),
      take_free (p:=p) (i:=33) (by decide),Word.load_param args.n (take_param (p:=p)) [],
      Word.load_param args.stride (take_param (p:=p)) [],1,Word.load_param args.tiles (take_param (p:=p)) [],4,
      b.tailRead r same 6 (by decide),rfl,Word.vector_param args.exponents (take_param (p:=p)) [],9,
      congrArg some (p.readBranch 7 (by omega)),v.fetchWord heap src 7 0 (by omega),3,
      congrArg some (p.readBranch 8 (by omega)),v.fetchWord heap src 7 1 (by omega),5,rfl,
      p.putCvt heap dst 7 (by decide) (show Window.raw x (p.skip+7) p.bits = p.shifted x 7 from rfl),
      take_free (p:=p) (i:=34) (by decide),Word.load_param args.n (take_param (p:=p)) [],
      Word.load_param args.stride (take_param (p:=p)) [],1,Word.load_param args.tiles (take_param (p:=p)) [],4,
      b.tailRead r same 7 (by decide),rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      congrArg some ((congrArg IntOp.narrow (show Window.raw x (p.skip+6) p.bits = p.shifted x 6 from rfl)).trans (p.captured x 6 (by decide))),
      rfl,
      congrArg some ((congrArg IntOp.narrow (show Window.raw x (p.skip+7) p.bits = p.shifted x 7 from rfl)).trans (p.captured x 7 (by decide))),
      rfl,kept% 13]
  by_cases e₁ : p.skip = 3
  · refine moves (path:=.read
          (.block 10 [.vector [p.s.scale,p.s.gap]] (.branch false
          (.block 4 [.load (Fixed.word x (p.skip+6))] (.branch false
          (.block 6 [.load (Fixed.word x (p.skip+7))] .stop)))))
        (.send (p.cell 33) true (.read
          (.block 19 [.load p.s.n,
            .load p.s.stride,
            .load p.s.tiles,
            .load (Fixed.word d.tail 6),.vector [p.s.scale,p.s.gap]] (.branch false
          (.block 4 [.load (Fixed.word x (p.skip+7))] (.branch true
          (.block 3 [] .stop)))))
        (.send (p.cell 34) true (.read
          (.block 9 [.load p.s.n,
            .load p.s.stride,
            .load p.s.tiles,
            .load (Fixed.word d.tail 7)] (.branch true .stop)) .stop))))) hc (fun _ => Iff.rfl) ?_
    exact path%[rfl,Word.vector_param args.exponents (take_param (p:=p)) [],9,congrArg some (p.readBranch 6 (by omega)),
      v.fetchWord heap src 6 0 (by omega),3,congrArg some (p.readBranch 7 (by omega)),
      v.fetchWord heap src 6 1 (by omega),5,rfl,
      p.putCvt heap dst 6 (by decide) (show Window.raw x (p.skip+6) p.bits = p.shifted x 6 from rfl),
      take_free (p:=p) (i:=33) (by decide),Word.load_param args.n (take_param (p:=p)) [],
      Word.load_param args.stride (take_param (p:=p)) [],1,Word.load_param args.tiles (take_param (p:=p)) [],4,
      b.tailRead r same 6 (by decide),rfl,Word.vector_param args.exponents (take_param (p:=p)) [],9,
      congrArg some (p.readBranch 7 (by omega)),v.fetchWord heap src 7 0 (by omega),3,
      congrArg some (skipBranch v 8 (by omega) (by decide)),3,rfl,
      p.putCvt heap dst 7 (by decide) (p.takeShort hx 7 (by omega)),take_free (p:=p) (i:=34) (by decide),
      Word.load_param args.n (take_param (p:=p)) [],Word.load_param args.stride (take_param (p:=p)) [],1,
      Word.load_param args.tiles (take_param (p:=p)) [],4,b.tailRead r same 7 (by decide),rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      congrArg some ((congrArg IntOp.narrow (show Window.raw x (p.skip+6) p.bits = p.shifted x 6 from rfl)).trans (p.captured x 6 (by decide))),
      rfl,
      congrArg some ((congrArg IntOp.narrow (p.takeShort hx 7 (by omega))).trans (p.captured x 7 (by decide))),
      rfl,kept% 13]
  · refine moves (path:=.read
          (.block 10 [.vector [p.s.scale,p.s.gap]] (.branch false
          (.block 4 [.load (Fixed.word x (p.skip+6))] (.branch true
          (.block 3 [] .stop)))))
        (.send (p.cell 33) true (.read
          (.block 19 [.load p.s.n,
            .load p.s.stride,
            .load p.s.tiles,
            .load (Fixed.word d.tail 6),.vector [p.s.scale,p.s.gap]] (.branch true
          (.block 3 [] (.branch true
          (.block 3 [] .stop)))))
        (.send (p.cell 34) true (.read
          (.block 9 [.load p.s.n,
            .load p.s.stride,
            .load p.s.tiles,
            .load (Fixed.word d.tail 7)] (.branch true .stop)) .stop))))) hc (fun _ => Iff.rfl) ?_
    exact path%[rfl,Word.vector_param args.exponents (take_param (p:=p)) [],9,congrArg some (p.readBranch 6 (by omega)),
      v.fetchWord heap src 6 0 (by omega),3,congrArg some (skipBranch v 7 (by omega) (by decide)),3,rfl,
      p.putCvt heap dst 6 (by decide) (p.takeShort hx 6 (by omega)),take_free (p:=p) (i:=33) (by decide),
      Word.load_param args.n (take_param (p:=p)) [],Word.load_param args.stride (take_param (p:=p)) [],1,
      Word.load_param args.tiles (take_param (p:=p)) [],4,b.tailRead r same 6 (by decide),
      rfl,Word.vector_param args.exponents (take_param (p:=p)) [],9,
      congrArg some (skipBranch v 7 (by omega) (by decide)),3,
      congrArg some (skipBranch v 8 (by omega) (by decide)),3,rfl,
      p.putCvt heap dst 7 (by decide) (p.takeEmpty hx 7 (by omega)),take_free (p:=p) (i:=34) (by decide),
      Word.load_param args.n (take_param (p:=p)) [],Word.load_param args.stride (take_param (p:=p)) [],1,
      Word.load_param args.tiles (take_param (p:=p)) [],4,b.tailRead r same 7 (by decide),rfl,rfl,rfl,rfl,rfl,
      rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
      congrArg some ((congrArg IntOp.narrow (p.takeShort hx 6 (by omega))).trans (p.captured x 6 (by decide))),
      rfl,
      congrArg some ((congrArg IntOp.narrow (p.takeEmpty hx 7 (by omega))).trans (p.captured x 7 (by decide))),
      rfl,kept% 13]
end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

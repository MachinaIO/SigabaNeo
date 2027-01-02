import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionTake

/-! # Interleaved accumulator and saved upper-bound reads -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec


set_option maxRecDepth 65536
set_option maxHeartbeats 18500000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


def atWord (p : Plan) (d : Data) (x i : ℕ) :=
  point (623+32*i) (p.nextWords d x i ++ p.keepAddr)

theorem Link.refillSix (b : p.Link heap d) (r : p.mode = .refill)
    (src : p.Holds M 16 11 x) (dst : p.Holds N 27 8 (p.low x)) (same : p.Same heap M) :
    Moves (p.prog heap) lead p.takeFrom (p.strip 27 6) M N p.beginRead (p.atWord d x 6) := by
  have hc := (p.device heap).code lead
  rw [r] at hc
  have v := b.valid
  have h := v.skip_le
  have args := same.args b
  have b0 : taken (bit (Cmp.gt.on 32 false p.amount 351)) = false := by rw [v.gt_off];rfl
  rw [beginRead,r]
  refine moves (path:=.read
        (.block 2 [] (.branch false
        (.block 4 [.load (Fixed.word x (p.skip+0))] (.branch false
        (.block 6 [.load (Fixed.word x (p.skip+1))] .stop)))))
      (.send (p.cell 27) true (.read
        (.block 19 [.load p.s.n,
          .load p.s.stride,
          .load p.s.tiles,
          .load (Fixed.word d.tail 0),.vector [p.s.scale,p.s.gap]] (.branch false
        (.block 4 [.load (Fixed.word x (p.skip+1))] (.branch false
        (.block 6 [.load (Fixed.word x (p.skip+2))] .stop)))))
      (.send (p.cell 28) true (.read
        (.block 19 [.load p.s.n,
          .load p.s.stride,
          .load p.s.tiles,
          .load (Fixed.word d.tail 1),.vector [p.s.scale,p.s.gap]] (.branch false
        (.block 4 [.load (Fixed.word x (p.skip+2))] (.branch false
        (.block 6 [.load (Fixed.word x (p.skip+3))] .stop)))))
      (.send (p.cell 29) true (.read
        (.block 19 [.load p.s.n,
          .load p.s.stride,
          .load p.s.tiles,
          .load (Fixed.word d.tail 2),.vector [p.s.scale,p.s.gap]] (.branch false
        (.block 4 [.load (Fixed.word x (p.skip+3))] (.branch false
        (.block 6 [.load (Fixed.word x (p.skip+4))] .stop)))))
      (.send (p.cell 30) true (.read
        (.block 19 [.load p.s.n,
          .load p.s.stride,
          .load p.s.tiles,
          .load (Fixed.word d.tail 3),.vector [p.s.scale,p.s.gap]] (.branch false
        (.block 4 [.load (Fixed.word x (p.skip+4))] (.branch false
        (.block 6 [.load (Fixed.word x (p.skip+5))] .stop)))))
      (.send (p.cell 31) true (.read
        (.block 19 [.load p.s.n,
          .load p.s.stride,
          .load p.s.tiles,
          .load (Fixed.word d.tail 4),.vector [p.s.scale,p.s.gap]] (.branch false
        (.block 4 [.load (Fixed.word x (p.skip+5))] (.branch false
        (.block 6 [.load (Fixed.word x (p.skip+6))] .stop)))))
      (.send (p.cell 32) true (.read
        (.block 9 [.load p.s.n,
          .load p.s.stride,
          .load p.s.tiles,
          .load (Fixed.word d.tail 5)] .stop) .stop))))))))))))) hc (fun _ => Iff.rfl) ?_
  exact path%[2,congrArg some b0,v.directWord heap src 0 (by omega),3,congrArg some (p.readBranch 1 (by omega)),
    v.directWord heap src 1 (by omega),5,rfl,
    p.putCvt heap dst 0 (by decide) (show Window.raw x (p.skip+0) p.bits = p.shifted x 0 from rfl),
    take_free (p:=p) (i:=27) (by decide),Word.load_param args.n (take_param (p:=p)) [],
    Word.load_param args.stride (take_param (p:=p)) [],1,Word.load_param args.tiles (take_param (p:=p)) [],4,
    b.tailRead r same 0 (by decide),rfl,Word.vector_param args.exponents (take_param (p:=p)) [],9,
    congrArg some (p.readBranch 1 (by omega)),v.fetchWord heap src 1 0 (by omega),3,
    congrArg some (p.readBranch 2 (by omega)),v.fetchWord heap src 1 1 (by omega),5,rfl,
    p.putCvt heap dst 1 (by decide) (show Window.raw x (p.skip+1) p.bits = p.shifted x 1 from rfl),
    take_free (p:=p) (i:=28) (by decide),Word.load_param args.n (take_param (p:=p)) [],
    Word.load_param args.stride (take_param (p:=p)) [],1,Word.load_param args.tiles (take_param (p:=p)) [],4,
    b.tailRead r same 1 (by decide),rfl,Word.vector_param args.exponents (take_param (p:=p)) [],9,
    congrArg some (p.readBranch 2 (by omega)),v.fetchWord heap src 2 0 (by omega),3,
    congrArg some (p.readBranch 3 (by omega)),v.fetchWord heap src 2 1 (by omega),5,rfl,
    p.putCvt heap dst 2 (by decide) (show Window.raw x (p.skip+2) p.bits = p.shifted x 2 from rfl),
    take_free (p:=p) (i:=29) (by decide),Word.load_param args.n (take_param (p:=p)) [],
    Word.load_param args.stride (take_param (p:=p)) [],1,Word.load_param args.tiles (take_param (p:=p)) [],4,
    b.tailRead r same 2 (by decide),rfl,Word.vector_param args.exponents (take_param (p:=p)) [],9,
    congrArg some (p.readBranch 3 (by omega)),v.fetchWord heap src 3 0 (by omega),3,
    congrArg some (p.readBranch 4 (by omega)),v.fetchWord heap src 3 1 (by omega),5,rfl,
    p.putCvt heap dst 3 (by decide) (show Window.raw x (p.skip+3) p.bits = p.shifted x 3 from rfl),
    take_free (p:=p) (i:=30) (by decide),Word.load_param args.n (take_param (p:=p)) [],
    Word.load_param args.stride (take_param (p:=p)) [],1,Word.load_param args.tiles (take_param (p:=p)) [],4,
    b.tailRead r same 3 (by decide),rfl,Word.vector_param args.exponents (take_param (p:=p)) [],9,
    congrArg some (p.readBranch 4 (by omega)),v.fetchWord heap src 4 0 (by omega),3,
    congrArg some (p.readBranch 5 (by omega)),v.fetchWord heap src 4 1 (by omega),5,rfl,
    p.putCvt heap dst 4 (by decide) (show Window.raw x (p.skip+4) p.bits = p.shifted x 4 from rfl),
    take_free (p:=p) (i:=31) (by decide),Word.load_param args.n (take_param (p:=p)) [],
    Word.load_param args.stride (take_param (p:=p)) [],1,Word.load_param args.tiles (take_param (p:=p)) [],4,
    b.tailRead r same 4 (by decide),rfl,Word.vector_param args.exponents (take_param (p:=p)) [],9,
    congrArg some (p.readBranch 5 (by omega)),v.fetchWord heap src 5 0 (by omega),3,
    congrArg some (p.readBranch 6 (by omega)),v.fetchWord heap src 5 1 (by omega),5,rfl,
    p.putCvt heap dst 5 (by decide) (show Window.raw x (p.skip+5) p.bits = p.shifted x 5 from rfl),
    take_free (p:=p) (i:=32) (by decide),Word.load_param args.n (take_param (p:=p)) [],
    Word.load_param args.stride (take_param (p:=p)) [],1,Word.load_param args.tiles (take_param (p:=p)) [],4,
    b.tailRead r same 5 (by decide),rfl,rfl,
    congrArg some ((congrArg IntOp.narrow (show Window.raw x (p.skip+0) p.bits = p.shifted x 0 from rfl)).trans (p.captured x 0 (by decide))),
    rfl,
    congrArg some ((congrArg IntOp.narrow (show Window.raw x (p.skip+1) p.bits = p.shifted x 1 from rfl)).trans (p.captured x 1 (by decide))),
    rfl,
    congrArg some ((congrArg IntOp.narrow (show Window.raw x (p.skip+2) p.bits = p.shifted x 2 from rfl)).trans (p.captured x 2 (by decide))),
    rfl,
    congrArg some ((congrArg IntOp.narrow (show Window.raw x (p.skip+3) p.bits = p.shifted x 3 from rfl)).trans (p.captured x 3 (by decide))),
    rfl,
    congrArg some ((congrArg IntOp.narrow (show Window.raw x (p.skip+4) p.bits = p.shifted x 4 from rfl)).trans (p.captured x 4 (by decide))),
    rfl,
    congrArg some ((congrArg IntOp.narrow (show Window.raw x (p.skip+5) p.bits = p.shifted x 5 from rfl)).trans (p.captured x 5 (by decide))),
    rfl,kept% 13]
end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

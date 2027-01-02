import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionClampLayout

/-! # Clamping and writing the lower endpoint -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Endpoints

set_option maxRecDepth 49152
set_option maxHeartbeats 11000000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


/-- Keep the conversion visible to the instruction checker when its input
contains a chain of arithmetic shifts. -/
theorem convertLower (v : ℕ) {a : ℕ} (e : IntOp.narrow v = a) :
    AluOp.apply (.cvt 32 64 false) [v].reverse = a := e

theorem finalLower {a : ℕ} (h : 256 ≤ a) :
    AluOp.apply (.sub 32)
      [AluOp.apply (.cvt 32 64 false)
        [AluOp.apply (.shr 64 false) [63,Endpoints.sub a 6].reverse].reverse,
        Fixed.word a 7].reverse = Fixed.word (a-256) 7 :=
  (congrArg (fun z => AluOp.apply (.sub 32) [z,Fixed.word a 7].reverse)
    (convertLower _ (show IntOp.narrow (Window.shr (Endpoints.sub a 6) 63) = Endpoints.borrow a from rfl))).trans
      (Endpoints.last_eq h)

theorem Link.trim (b : p.Link heap d) (same : p.Same heap M) (x y : ℕ) :
    Moves (p.prog heap) lead Word.Param (p.strip 27 8) M (p.fill M 27 8 (p.lower x))
      (p.diff x y) (p.preCoin x y) := by
  let N := p.fill M 27 8 (p.lower x)
  have args := same.args b
  have hc := (p.device heap).code lead
  have fit : 27+8 ≤ p.mode.frameSpace.words := by have := p.room;omega
  have write (i : ℕ) (hi : i < 8) (w : ℕ) (e : w%2^32 = Fixed.word (p.lower x) i) :
      Store ((p.prog heap).env lead) N (.sp .local) 4 (1835116+4*i) w (p.cell (27+i)) :=
    (p.filled M 27 8 (p.lower x)).store (p.localMemory heap lead) fit hi e
  have put (i : ℕ) (hi : i < 8) {v : ℕ} (e : v = Fixed.word (p.lower x) i) :=
    write i hi v (by rw [e,Nat.mod_eq_of_lt (Fixed.word_lt _ _)])
  unfold diff preCoin comparisonRegs upperRegs contractWords carryAlong packedLo later lowDigits
  by_cases small : p.low x < 256
  · have w : p.lower x = 0 := Nat.sub_eq_zero_of_le small.le
    have z (i : ℕ) (hi : i < 8) := write i hi 0 (by simp [w,Fixed.word])
    have zk (i : ℕ) : 0 = Fixed.word (p.lower x) i := by simp [w,Fixed.word]
    have sh : 0 = (Fixed.word (p.lower x) 7 <<< 32)%2^64 := by rw [← zk 7];rfl
    rw [ite_eq_left small]
    cases e : p.mode <;> rw [e] at hc
    · refine moves (path:=.read
            (.block 2 [] .stop)
          (.send (p.cell 27) true
          (.send (p.cell 28) true
          (.send (p.cell 29) true
          (.send (p.cell 30) true
          (.send (p.cell 31) true
          (.send (p.cell 32) true
          (.send (p.cell 33) true (.read
            (.block 1 [] (.branch true
            (.block 2 [.load p.coin] .stop)))
          (.send (p.cell 34) true .stop)))))))))) hc (fun _ => Iff.rfl) ?_
      exact path%[2,rfl,z 0 (by decide),p.cell_param 27,z 1 (by decide),p.cell_param 28,z 2 (by decide),p.cell_param 29,
        z 3 (by decide),p.cell_param 30,z 4 (by decide),p.cell_param 31,z 5 (by decide),p.cell_param 32,
        z 6 (by decide),p.cell_param 33,1,rfl,args.coin,1,rfl,z 7 (by decide),p.cell_param 34,rfl,rfl,congrArg some (zk 6),
        congrArg some sh,kept% 11]
    · refine moves (path:=.read
            (.block 1 [] .stop)
          (.send (p.cell 27) true
          (.send (p.cell 28) true
          (.send (p.cell 29) true
          (.send (p.cell 30) true
          (.send (p.cell 31) true
          (.send (p.cell 32) true
          (.send (p.cell 33) true (.read
            (.block 7 [] (.branch true
            (.block 2 [.load p.coin] .stop)))
          (.send (p.cell 34) true .stop)))))))))) hc (fun _ => Iff.rfl) ?_
      exact path%[1,rfl,z 0 (by decide),p.cell_param 27,z 1 (by decide),p.cell_param 28,z 2 (by decide),p.cell_param 29,
        z 3 (by decide),p.cell_param 30,z 4 (by decide),p.cell_param 31,z 5 (by decide),p.cell_param 32,
        z 6 (by decide),p.cell_param 33,7,rfl,args.coin,1,rfl,z 7 (by decide),p.cell_param 34,rfl,rfl,
        congrArg some (zk 0),
        congrArg some (zk 1),
        congrArg some (zk 2),
        congrArg some (zk 3),
        congrArg some (zk 4),
        congrArg some (zk 5),
        congrArg some (zk 6),
        congrArg some (zk 7),kept% 30]
  · have hx := Nat.le_of_not_gt small
    have hw := p.captured x 7 (by decide)
    have raw (i : ℕ) (hi : i < 8) := write i hi _ (Endpoints.low hx i)
    rw [ite_eq_right small]
    cases e : p.mode <;> rw [e] at hc
    · refine moves (path:=.read
            (.block 1 [] .stop)
          (.send (p.cell 27) true (.read
            (.block 2 [] .stop)
          (.send (p.cell 28) true (.read
            (.block 2 [] .stop)
          (.send (p.cell 29) true (.read
            (.block 2 [] .stop)
          (.send (p.cell 30) true (.read
            (.block 2 [] .stop)
          (.send (p.cell 31) true (.read
            (.block 2 [] .stop)
          (.send (p.cell 32) true (.read
            (.block 2 [] .stop)
          (.send (p.cell 33) true (.read
            (.block 7 [.load p.coin] .stop)
          (.send (p.cell 34) true .stop)))))))))))))))) hc (fun _ => Iff.rfl) ?_
      exact path%[1,rfl,raw 0 (by decide),p.cell_param 27,2,rfl,raw 1 (by decide),p.cell_param 28,2,rfl,raw 2 (by decide),
        p.cell_param 29,2,rfl,raw 3 (by decide),p.cell_param 30,2,rfl,raw 4 (by decide),p.cell_param 31,2,rfl,
        raw 5 (by decide),p.cell_param 32,2,rfl,raw 6 (by decide),p.cell_param 33,5,args.coin,1,rfl,
        put 7 (by decide) (convertLower _ (Endpoints.rawLast hx hw)),p.cell_param 34,rfl,rfl,
        congrArg some (Endpoints.sixthLower hx),congrArg some (Endpoints.rawShift hx hw),kept% 11]
    · refine moves (path:=.read
            (.block 2 [] .stop)
          (.send (p.cell 27) true (.read
            (.block 3 [] .stop)
          (.send (p.cell 28) true (.read
            (.block 3 [] .stop)
          (.send (p.cell 29) true (.read
            (.block 3 [] .stop)
          (.send (p.cell 30) true (.read
            (.block 3 [] .stop)
          (.send (p.cell 31) true (.read
            (.block 3 [] .stop)
          (.send (p.cell 32) true (.read
            (.block 3 [] .stop)
          (.send (p.cell 33) true (.read
            (.block 5 [.load p.coin] .stop)
          (.send (p.cell 34) true .stop)))))))))))))))) hc (fun _ => Iff.rfl) ?_
      exact path%[2,rfl,put 0 (by decide) (convertLower _ (Endpoints.narrowed hx 0)),p.cell_param 27,3,rfl,
        put 1 (by decide) (convertLower _ (Endpoints.narrowed hx 1)),p.cell_param 28,3,rfl,
        put 2 (by decide) (convertLower _ (Endpoints.narrowed hx 2)),p.cell_param 29,3,rfl,
        put 3 (by decide) (convertLower _ (Endpoints.narrowed hx 3)),p.cell_param 30,3,rfl,
        put 4 (by decide) (convertLower _ (Endpoints.narrowed hx 4)),p.cell_param 31,3,rfl,
        put 5 (by decide) (convertLower _ (Endpoints.narrowed hx 5)),p.cell_param 32,3,rfl,
        put 6 (by decide) (convertLower _ (Endpoints.narrowed hx 6)),p.cell_param 33,3,args.coin,1,rfl,
        put 7 (by decide) (finalLower hx),p.cell_param 34,rfl,rfl,congrArg some (convertLower _ (Endpoints.narrowed hx 0)),
        congrArg some (convertLower _ (Endpoints.narrowed hx 1)),congrArg some (convertLower _ (Endpoints.narrowed hx 2)),
        congrArg some (convertLower _ (Endpoints.narrowed hx 3)),congrArg some (convertLower _ (Endpoints.narrowed hx 4)),
        congrArg some (convertLower _ (Endpoints.narrowed hx 5)),congrArg some (convertLower _ (Endpoints.narrowed hx 6)),
        congrArg some (finalLower hx),kept% 30]
end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

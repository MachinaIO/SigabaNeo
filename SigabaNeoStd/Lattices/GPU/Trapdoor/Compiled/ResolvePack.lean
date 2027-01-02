import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolveRatio
import SigabaNeoStd.GPU.PTX.Block.Numeric

/-! # Reassembling the arguments passed through PTX parameter bytes -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient

set_option maxRecDepth 32000
set_option maxHeartbeats 7100000

variable {n m : ℕ} {a : Site} {t : Threads n m} {P : Machine (Threads n m)}
  {x y q i j k l : ℕ} {M N : Mem} {s z : Thread} {R W : Loc → Prop}

set_option exponentiation.threshold 1024


variable {c : Test} {r v w : ℕ}

def pack64 (x : ℕ) :=
  cat 56 (bits x 56 8)
    (cat 48 (bits x 48 8)
    (cat 40 (bits x 40 8)
    (cat 32 (bits x 32 8)
    (cat 24 (bits x 24 8)
    (cat 16 (bits x 16 8)
    (cat 8 (bits x 8 8) (bits x 0 8)))))))

theorem pack64_eq (hx : x < 2^64) : pack64 x = x := by
  unfold pack64 cat bits
  omega

def octets (a : Site) (i x : ℕ) : Bindings :=
  (a.r (i+0),bits x 0 8)::(a.r (i+1),bits x 8 8)::(a.r (i+2),bits x 16 8)::(a.r (i+3),bits x 24 8)::
    (a.r (i+4),bits x 32 8)::(a.r (i+5),bits x 40 8)::(a.r (i+6),bits x 48 8)::
    (a.r (i+7),bits x 56 8)::[]

def coinBytes (a : Site) (r v w : ℕ) :=
  octets a 315 r ++ octets a 323 v ++ octets a 331 w

def Test.src (c : Test) (a : Site) (r v w : ℕ) : Bindings :=
  ((a.r 227,bits c.bucket 0 8)::(a.r 228,bits c.bucket 8 8)::(a.r 229,bits c.bucket 16 8)::
    (a.r 230,bits c.bucket 24 8)::(a.r 231,bits c.high 0 8)::(a.r 232,bits c.high 8 8)::
    (a.r 233,bits c.high 16 8)::(a.r 234,bits c.high 24 8)::
    octets a 235 (Mac.chunk c.distance 0) ++
    octets a 243 (Mac.chunk c.distance 1) ++
    octets a 251 (Mac.chunk c.distance 2) ++
    octets a 267 (Mac.chunk c.left 0) ++
    octets a 275 (Mac.chunk c.left 1) ++
    octets a 283 (Mac.chunk c.right 0) ++
    octets a 291 (Mac.chunk c.right 1) ++
    octets a 299 (2^c.logWidth) ++ coinBytes a r v w)

def Test.dst (c : Test) (a : Site) (r v w : ℕ) : Bindings :=
  ((a.r 347,a.frame.base)::(a.r 348,c.bucket)::(a.r 349,c.high)::(a.r 350,Mac.chunk c.distance 0)::
   (a.r 351,Mac.chunk c.distance 1)::(a.r 352,Mac.chunk c.left 0)::(a.r 353,Mac.chunk c.left 1)::
   (a.r 354,Mac.chunk c.right 0)::(a.r 355,Mac.chunk c.right 1)::(a.r 356,2^c.logWidth)::
   (a.r 357,Mac.chunk c.distance 2)::(a.r 358,atWord a 12)::coinBytes a r v w)

def Test.entry (c : Test) (a : Site) (r v w : ℕ) := point (a.pc 259) (c.src a r v w)
def Test.loaded (c : Test) (a : Site) (r v w : ℕ) := point (a.pc 333) (c.dst a r v w)

theorem loadParams (u : Ready a P t) (h : c.Valid) :
    Preserves P t (a.r 227) blank blank M N
      (c.entry a r v w) (c.loaded a r v w) := by
  have hb : c.bucket < 2^32 := h.bucket.trans_lt (by decide)
  have hp : c.high < 2^32 := h.high.trans (by decide)
  unfold Test.entry Test.loaded
  rw [show a.pc 333 = a.pc 259 + 74 by cases a <;> rfl]
  refine numeric u.code ?_
  cases a <;> exact path%[rfl,congrArg some ((Cutoff.join_eq hb)),congrArg some ((Cutoff.join_eq hp)),
      congrArg some ((pack64_eq (Mac.chunk_lt ..))),congrArg some ((pack64_eq (Mac.chunk_lt ..))),
      congrArg some ((pack64_eq (Mac.chunk_lt ..))),congrArg some ((pack64_eq (Mac.chunk_lt ..))),
      congrArg some ((pack64_eq (Mac.chunk_lt ..))),congrArg some ((pack64_eq (Mac.chunk_lt ..))),
      congrArg some ((pack64_eq h.width)),congrArg some ((pack64_eq (Mac.chunk_lt ..))),rfl,kept% 24]

def Test.pending (c : Test) (a : Site) (r v w : ℕ) :=
  overlay (a.r 347) (point 0 (coinBytes a r v w)) (c.params a)

def Test.call (c : Test) (a : Site) (r v w : ℕ) := point (a.pc 1111)
  ((a.r 991,v)::(a.r 992,w)::(a.r 993,r)::(a.r 348,c.bucket)::(a.r 349,c.high)::
    (a.r 358,atWord a 12)::
    (a.r 990,Fixed.word c.ratio 0)::(a.r 989,Fixed.word c.ratio 1)::(a.r 988,Fixed.word c.ratio 2)::
    (a.r 987,Fixed.word c.ratio 3)::(a.r 986,Fixed.word c.ratio 4)::(a.r 985,Fixed.word c.ratio 5)::
    (a.r 984,Fixed.word c.ratio 6)::(a.r 983,Fixed.word c.ratio 7)::[(a.r 522,atWord a 38)])

theorem packCoin (u : Ready a P t) (hr : r < 2^64) (hv : v < 2^64) (hw : w < 2^64) :
    Preserves P t (a.r 315) blank blank M N (c.pending a r v w) (c.call a r v w) := by
  refine preserves (path:=.read (.block 24 [] .stop) .stop) u.code (fun _ => Iff.rfl) ?_
  intro saved
  cases a <;> exact path%[rfl,24,rfl,rfl,congrArg some ((pack64_eq hv)),congrArg some ((pack64_eq hw)),
      congrArg some ((pack64_eq hr)),kept% 12]

theorem prologue (u : Ready a P t) (h : c.Valid) (M : Mem)
    (hr : r < 2^64) (hv : v < 2^64) (hw : w < 2^64) :
    ∃ N, Preserves P t (a.r 227) (inputs a t) (inputs a t) M N
      (c.entry a r v w) (c.call a r v w) := by
  obtain ⟨N,run⟩ := exponent u h M
  refine ⟨N,?_⟩
  intro s live
  obtain ⟨p,start,hp,kp⟩ := loadParams (M:=M) (N:=N) u h _ live
  have hc : Live p (point (a.pc 333) (coinBytes a r v w)) :=
    hp.cut rfl (by cases a <;> exact kept% 24)
  obtain ⟨q,mid,hq,kq⟩ := run _ (hp.cut rfl (by cases a <;> exact kept% 12))
  have pending : Live q (c.pending a r v w) := by
    refine ⟨hq.pc,hq.safe,?_⟩
    intro i x hx
    change (if i < a.r 347 then readReg i (coinBytes a r v w) else (c.params a).regs i) = _ at hx
    split at hx
    · rename_i hi
      exact kq _ hi _ (hc.reg _ _ hx)
    · exact hq.reg _ _ hx
  obtain ⟨b,last,hb,kb⟩ := packCoin (M:=M) (N:=N) u hr hv hw _ pending
  refine ⟨b,((start.read (fun _ e => e.elim)).before mid).pureEnd last,hb,?_⟩
  intro i hi x hx
  exact kb _ (hi.trans (by cases a <;> decide)) _
    (kq _ (hi.trans (by cases a <;> decide)) _ (kp _ hi _ hx))

theorem callArgs (hc : Live s (c.call a r v w)) : a.call.Input s c.ratio c.bucket := by
  refine ⟨hc.safe,hc.pc.trans (by cases a <;> rfl),?_,?_⟩
  · intro i hi
    interval_cases i <;> exact hc.reg _ _ (by cases a <;> rfl)
  · cases a <;> exact hc.reg _ _ rfl

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve

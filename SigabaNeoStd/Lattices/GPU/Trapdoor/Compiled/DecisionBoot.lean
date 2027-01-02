import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionLink
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionTid

/-! # Key-status propagation guard and the two accumulator initializers -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec


set_option exponentiation.threshold 1024
set_option maxRecDepth 40960
set_option maxHeartbeats 10000000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


def startup (i : ℕ) := point 0 [(0,i),(1,256)]

theorem start (p : Plan) (heap : List Alloc) (t : Id) :
    Scalar.Live ((p.prog heap).env t).start (startup t.2) := by
  refine (Scalar.Live.refl rfl).cut rfl ?_
  rcases p with ⟨m,_,_,_⟩
  cases m <;> exact ⟨congrArg some (Nat.mod_eq_of_lt t.2.isLt),rfl,trivial⟩

private theorem slots (p : Plan) (heap : List Alloc) (t : Id) :
    (((((p.prog heap).env t).window+1024)+
      ((((t.2.val%2^32) >>> 1) &&& 2147483632)%2^32))%2^32) =
      (low32 (1024 + low32 (shrw 32 (u t.2) 1 &&& 2147483632))).toNat ∧
    (((p.prog heap).env t).window+1024+(t.2.val <<< 4)%2^32)%2^32 =
      (low32 (1024 + shl32 (u t.2) 4)).toNat := by
  rw [(p.device heap).window t]
  exact ⟨writeSlot t.2.isLt,readSlot t.2.isLt⟩

def keyTest (p : Plan) (flag i : ℕ) :=
  point 29 [(32,flag),(0,i),(1,256),(23,p.s.count),(26,p.s.dim),(16,extend p.s.n),
    (5,p.addr.draw),(2,1835008),(6,1835008),(7,1835116),(8,1835148),(9,262152)]

theorem Link.test (b : Link p heap d) (first : p.mode = .first) (t : Id)
    (allow : ∀ l, Word.Param l → R l) (read : ∀ l, bytes 7 p.s.keyStatus 4 l → R l) :
    let P := p.prog heap
    Through P t R blank P.init (startup t.2) P.init (p.keyTest d.keyFlag t.2) := by
  have hc := (p.device heap).code t
  rw [first] at hc
  have args := b.params t
  refine through (path:=.block 29 [.load p.addr.key,
          .load p.addr.draw,.vector [p.s.count,p.s.digits],
          .load p.s.n,.vector [p.s.width,p.s.dim],
          .load p.s.count,
          .load p.s.dim,
          .load d.keyFlag] .stop) hc ?_
  exact path%[2,Word.load_param args.key allow [],Word.load_param args.draw allow [],4,
    rfl,Word.vector_param args.shape allow [],3,Word.load_param args.n allow [],4,
    rfl,Word.vector_param args.dimensions allow [],1,Word.load_param args.count allow [],2,
    Word.load_param args.dim allow [],5,b.keyRead first t read,rfl,rfl,kept% 12]

theorem Link.beginFirst (b : Link p heap d) (first : p.mode = .first)
    (ok : d.keyFlag = 0) (t : Id) :
    let P := p.prog heap
    Through P t stable blank P.init (startup t.2) P.init
      (p.mode.loop p.work p.count 0 (p.seed d) t.2) := by
  refine (b.test first t allow (resident _ _ _)).chain ?_
  have hc := (p.device heap).code t
  rw [first] at hc
  have args := b.params t
  rw [count,seed,first,ok]
  simp only [Mode.loop,Mode.fields,show Mode.first.atSite 0 d.sum = 0 by rfl,ite_self]
  have hi := t.2.isLt
  obtain ⟨wr,rd⟩ := slots p heap t
  refine through (path:=.block 1 [] (.branch true
        (.block 26 [.load p.s.components] .stop))) hc ?_
  exact path%[1,rfl,Word.load_param args.components allow [],25,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    congrArg some (tid_eq hi),rfl,congrArg some (bitMask hi),congrArg some wr,
    congrArg some rd,rfl,rfl,rfl,rfl,rfl,congrArg some (count_eq p.s),True.intro]

def resume (p : Plan) (d : Data) (i : ℕ) :=
  point 44 (digits 24 (if i = 0 then d.sum else 0) ++
    [(2,1835008),(4,p.work),(5,1835008),(6,1835116),(7,1835148),(8,1835180),(9,1835204),
     (10,1835228),(11,i),(13,262216),(1,256)])

theorem Link.resume (b : Link p heap d) (refill : p.mode = .refill) (t : Id) :
    let P := p.prog heap
    Through P t stable blank P.init (startup t.2) P.init (p.resume d t.2) := by
  have hc := (p.device heap).code t
  rw [refill] at hc
  have args := b.params t
  have g := isZero32_eq (x:=t.2.val) (by omega)
  by_cases zero : t.2.val = 0
  · rw [decide_eq_true zero] at g
    rw [Plan.resume,ite_eq_left zero]
    refine through (path:=.block 12 [.load p.work] (.branch true
          (.block 19 [.load p.s.n,
            .load p.s.stride,
            .load p.s.tiles,
            .load (Fixed.word d.sum 0),
            .load (Fixed.word d.sum 1),
            .load (Fixed.word d.sum 2),
            .load (Fixed.word d.sum 3),
            .load (Fixed.word d.sum 4),
            .load (Fixed.word d.sum 5),
            .load (Fixed.word d.sum 6),
            .load (Fixed.word d.sum 7),
            .load (Fixed.word d.sum 8),
            .load (Fixed.word d.sum 9),
            .load (Fixed.word d.sum 10)] .stop))) hc ?_
    exact path%[2,Word.load_param args.work allow [],9,congrArg some g,Word.load_param args.n allow [],
      Word.load_param args.stride allow [],1,Word.load_param args.tiles allow [],4,
      b.sumRead refill t (i:=0) (by decide),b.sumRead refill t (i:=1) (by decide),
      b.sumRead refill t (i:=2) (by decide),b.sumRead refill t (i:=3) (by decide),
      b.sumRead refill t (i:=4) (by decide),b.sumRead refill t (i:=5) (by decide),
      b.sumRead refill t (i:=6) (by decide),b.sumRead refill t (i:=7) (by decide),
      b.sumRead refill t (i:=8) (by decide),b.sumRead refill t (i:=9) (by decide),
      b.sumRead refill t (i:=10) (by decide),rfl,rfl,kept% 22]
  · rw [decide_eq_false zero] at g
    rw [Plan.resume,ite_eq_right zero]
    refine through (path:=.block 12 [.load p.work] (.branch false
          (.block 11 [] (.branch true .stop)))) hc ?_
    exact path%[2,Word.load_param args.work allow [],9,congrArg some g,11,rfl,rfl,rfl,kept% 22]

theorem Link.beginRefill (b : Link p heap d) (refill : p.mode = .refill) (t : Id) :
    let P := p.prog heap
    Through P t stable blank P.init (startup t.2) P.init
      (p.mode.loop p.work p.count 0 (p.seed d) t.2) := by
  refine (b.resume refill t).chain ?_
  have hc := (p.device heap).code t
  rw [refill] at hc
  rw [count,seed,refill]
  have hi := t.2.isLt
  obtain ⟨wr,rd⟩ := slots p heap t
  refine through (path:=.block 13 [] .stop) hc ?_
  exact path%[13,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,congrArg some (tid_eq hi),rfl,
    congrArg some (bitMask hi),congrArg some wr,congrArg some rd,kept% 11]

theorem Link.source (b : Link p heap d) (key : p.mode = .first → d.keyFlag = 0) :
    Source p.context p.s d.parts (p.seed d) (p.prog heap) := by
  refine ⟨b.valid.shape,p.device heap,b.layout.work_lt b.placed,b.valid.shape.gap_le.2,p.limit,
    p.count_refill,?_,fun _ => b.fetch,fun t _ => Word.load_param (b.params t).scale allow []⟩
  intro t
  cases e : p.mode
  · exact (b.beginFirst e (key e) t).receive (start p heap t) _
  · exact (b.beginRefill e t).receive (start p heap t) _

end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionClampLayout
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionCoin

/-! # Loads of the comparison tape and the two directed binary64 conversions -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec


set_option maxRecDepth 65536
set_option maxHeartbeats 15500000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


open SigabaNeo.Lattices.GPU.Trapdoor.Double SigabaNeo.Lattices.GPU.Trapdoor.Double.PTX

def keepDigits (p : Plan) (x y : ℕ) :=
  p.mode.atSite []
    (p.lowDigits x ++ p.highDigits x y ++ [(1307,Fixed.word (p.hiBound x y) 7)]) ++
      p.contractWords y ++ p.later

def filterInput (p : Plan) (d : Data) (x y : ℕ) := point (p.mode.atSite 1112 1683)
  ([(p.mode.atSite 923 1355,screenLo (p.lower x)),
    (p.mode.atSite 929 1361,screenHi (p.hiBound x y)),
    (p.mode.atSite 932 1363,d.prefix.val)] ++ p.keepDigits x y)

def filterOutput (p : Plan) (x y : ℕ) (o : Option Bool) :=
  point (p.mode.atSite 1200 1771) ((p.mode.atSite 934 1365,Screen.code o)::p.keepDigits x y)

theorem conversionLow {a x : ℕ} (e : a = leading x) :
    (PTX.alu .mul .rn).apply [fromWord .rm a,4463067230724161536] = screenLo x := by
  rw [e];rfl

theorem conversionHigh {a x : ℕ} (e : a = headUp x) :
    (PTX.alu .mul .rn).apply [fromWord .rp a,4463067230724161536] = screenHi x := by
  rw [e];rfl

theorem Link.firstCoin (b : p.Link heap d) (a : p.mode = .first) (h : p.Same heap M) (x y : ℕ) :
    Through (p.prog heap) lead p.readSet blank M (p.preCoin x y) M (p.filterInput d x y) := by
  have hc := (p.device heap).code lead
  rw [a] at hc
  have el := firstLo_eq (p.lower x)
  have eh := above_eq .first (p.low x) y
  have l := el.trans_lt (leading_lt _)
  have u := eh.trans_lt (headUp_lt _)
  have read := b.loadCoin h 0 (by decide) (R:=p.readSet) (fun _ => Or.inl)
  unfold preCoin filterInput packedLo keepDigits upperRegs contractWords later
  rw [a]
  refine through (path:=.block 12 [.load (d.comparison 0)] .stop) hc ?_
  exact path%[1,⟨rfl,Screen.downCast l⟩,⟨rfl,scaleDown l⟩,4,⟨rfl,Screen.upCast u⟩,⟨rfl,scaleUp u⟩,read,2,rfl,rfl,
    congrArg some (conversionLow el),congrArg some (conversionHigh eh),
    congrArg some (Candidate.pre_eq (b.coin_lt 0 (by decide))),kept% 9]

theorem Link.nextCoin (b : p.Link heap d) (a : p.mode = .refill) (h : p.Same heap M) (x y : ℕ) :
    Moves (p.prog heap) lead p.readSet (p.strip 43 6) M (p.fill M 43 6 d.ticket)
      (p.preCoin x y) (p.filterInput d x y) := by
  have hc := (p.device heap).code lead
  rw [a] at hc
  have el := secondLo_eq (p.lower x)
  have eh := above_eq .refill (p.low x) y
  have l := el.trans_lt (leading_lt _)
  have u := eh.trans_lt (headUp_lt _)
  have read (i : ℕ) (hi : i < 3) := b.loadCoin h i hi (R:=p.readSet) (fun _ => Or.inl)
  have fit : 43+6 ≤ p.mode.frameSpace.words := by rw [p.space a];decide
  have dst := p.filled M 43 6 d.ticket
  have putLo (i : ℕ) (hi : i < 3) :=
    dst.store (p.localMemory heap lead) fit (i:=4-2*i) (by omega) (b.ticketPair i hi).1
  have putHi (i : ℕ) (hi : i < 3) :=
    dst.store (p.localMemory heap lead) fit (i:=5-2*i) (by omega) (b.ticketPair i hi).2
  unfold preCoin filterInput packedLo keepDigits upperRegs contractWords later
  rw [a]
  refine moves (path:=.read
        (.block 6 [.load (d.comparison 2),
          .load (d.comparison 1),
          .load (d.comparison 0)] .stop)
      (.send (p.cell 43) false
      (.send (p.cell 44) false
      (.send (p.cell 45) false
      (.send (p.cell 46) false
      (.send (p.cell 47) false
      (.send (p.cell 48) false (.read
        (.block 13 [] .stop) .stop)))))))) hc (fun _ => Iff.rfl) ?_
  exact path%[read 2 (by decide),1,read 1 (by decide),1,read 0 (by decide),1,rfl,putLo 2 (by decide),True.intro,
    putHi 2 (by decide),True.intro,putLo 1 (by decide),True.intro,putHi 1 (by decide),True.intro,
    putLo 0 (by decide),True.intro,putHi 0 (by decide),True.intro,3,⟨rfl,Screen.downCast l⟩,⟨rfl,scaleDown l⟩,
    4,⟨rfl,Screen.upCast u⟩,⟨rfl,scaleUp u⟩,2,rfl,rfl,congrArg some (conversionLow el),
    congrArg some (conversionHigh eh),congrArg some (Candidate.pre_eq (b.coin_lt 0 (by decide))),kept% 37]
end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionContract
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionUpper
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.WordSites

/-! # Upper sum and the constant comparison operand -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape Endpoints

set_option maxRecDepth 49152
set_option maxHeartbeats 10200000


namespace Plan

variable {p : Plan} {d : Data} {heap : List Alloc} {t : Id} {M N : Mem}
  {R W : WriteSet} {i j k x : ℕ} {l : Loc}


def hiBound (p : Plan) (x y : ℕ) := Endpoints.upper (p.low x) y
def lower (p : Plan) (x : ℕ) := p.low x-256

def highDigits (p : Plan) (x y : ℕ) : Bindings :=
  ((List.range 7).map fun i => (1267+6*i,Fixed.word (p.hiBound x y) i))

def upperRegs (p : Plan) (x y : ℕ) : Bindings :=
  [(p.mode.atSite 884 1302,Endpoints.add p.mode (p.low x) y 6),
   (p.mode.atSite 888 1307,Fixed.word (p.hiBound x y) 7)] ++
   p.mode.atSite [] (p.highDigits x y)

def comparisonRegs (p : Plan) (x y : ℕ) : Bindings :=
  p.upperRegs x y ++ p.mode.atSite []
    (((List.range 7).map fun i => (1264+6*i,Fixed.word (p.low x) i)) ++
      [(773,Fixed.word (p.low x) 7)]) ++
    p.contractWords y ++ p.mode.atSite (p.carryAlong x) p.keepAddr

def slack (p : Plan) (x y : ℕ) := point (p.mode.atSite 1047 1595) (p.comparisonRegs x y)

def diff (p : Plan) (x y : ℕ) := point
  (if p.low x < 256 then p.mode.atSite 1061 1609 else p.mode.atSite 1072 1625)
  (p.comparisonRegs x y)

theorem low_lt (p : Plan) (x : ℕ) : p.low x < 2^256 := Nat.mod_lt _ (by decide)

theorem hiBound_lt (p : Plan) (x y : ℕ) : p.hiBound x y < 2^256 := Nat.mod_lt _ (by decide)

theorem lower_lt (p : Plan) (x : ℕ) : p.lower x < 2^256 :=
  lt_of_le_of_lt (Nat.sub_le _ _) (p.low_lt x)

theorem makeSlack (p : Plan) (heap : List Alloc) (M : Mem) (x y : ℕ) :
    Moves (p.prog heap) lead p.readSet (p.strip 35 8) M (p.fill M 35 8 256)
      (p.contracted x y) (p.slack x y) := by
  have hc := (p.device heap).code lead
  have h := p.room
  have put (i : ℕ) (hi : i < 8) :=
    (p.filled M 35 8 256).store (p.localMemory heap lead) (by omega) hi
      (Nat.mod_eq_of_lt (Fixed.word_lt 256 i))
  unfold contracted slack comparisonRegs upperRegs contractWords carryAlong
  cases e : p.mode <;> rw [e] at hc
  · refine moves (path:=.read
          (.block 33 [] .stop)
        (.send (p.cell 35) false (.read
          (.block 1 [] .stop)
        (.send (p.cell 36) false
        (.send (p.cell 37) false
        (.send (p.cell 38) false
        (.send (p.cell 39) false
        (.send (p.cell 40) false
        (.send (p.cell 41) false
        (.send (p.cell 42) false .stop)))))))))) hc (fun _ => Iff.rfl) ?_
    exact path%[33,rfl,put 0 (by decide),True.intro,1,rfl,put 1 (by decide),True.intro,put 2 (by decide),True.intro,
      put 3 (by decide),True.intro,put 4 (by decide),True.intro,put 5 (by decide),True.intro,put 6 (by decide),
      True.intro,put 7 (by decide),True.intro,rfl,rfl,
      congrArg some (Endpoints.top_eq .first (p.low x) y _ (p.captured x 7 (by decide))),kept% 22]
  · refine moves (path:=.read
          (.block 46 [] .stop)
        (.send (p.cell 35) false (.read
          (.block 1 [] .stop)
        (.send (p.cell 36) false
        (.send (p.cell 37) false
        (.send (p.cell 38) false
        (.send (p.cell 39) false
        (.send (p.cell 40) false
        (.send (p.cell 41) false
        (.send (p.cell 42) false .stop)))))))))) hc (fun _ => Iff.rfl) ?_
    exact path%[46,rfl,put 0 (by decide),True.intro,1,rfl,put 1 (by decide),True.intro,put 2 (by decide),True.intro,
      put 3 (by decide),True.intro,put 4 (by decide),True.intro,put 5 (by decide),True.intro,put 6 (by decide),
      True.intro,put 7 (by decide),True.intro,rfl,rfl,congrArg some (Endpoints.top_eq .refill (p.low x) y _ rfl),
      congrArg some (Endpoints.digit .refill (p.low x) y 0 (by decide)),
      congrArg some (Endpoints.digit .refill (p.low x) y 1 (by decide)),
      congrArg some (Endpoints.digit .refill (p.low x) y 2 (by decide)),
      congrArg some (Endpoints.digit .refill (p.low x) y 3 (by decide)),
      congrArg some (Endpoints.digit .refill (p.low x) y 4 (by decide)),
      congrArg some (Endpoints.digit .refill (p.low x) y 5 (by decide)),
      congrArg some (Endpoints.digit .refill (p.low x) y 6 (by decide)),
      congrArg some (extend_eq (Fixed.word_lt (p.low x) 0)),
      congrArg some (extend_eq (Fixed.word_lt (p.low x) 1)),
      congrArg some (extend_eq (Fixed.word_lt (p.low x) 2)),
      congrArg some (extend_eq (Fixed.word_lt (p.low x) 3)),
      congrArg some (extend_eq (Fixed.word_lt (p.low x) 4)),
      congrArg some (extend_eq (Fixed.word_lt (p.low x) 5)),
      congrArg some (extend_eq (Fixed.word_lt (p.low x) 6)),rfl,kept% 21]
end Plan


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

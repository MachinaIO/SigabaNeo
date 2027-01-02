import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetWire

/-! # Signed displacement and the three words of the comparison distance -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open DoubleWord

set_option maxRecDepth 65536
set_option maxHeartbeats 12000000


namespace Draw
variable {p : Plan} {a : Draw p} {pos i k j x y : ℕ} {M N : Mem}
  {R W : WriteSet} {s z : Thread} {T : Type} {P : Machine T} {t : T}


open TripleWord (Triple times addLow subLow)

def shift (a : Draw p) (pos i : ℕ) :=
  minus (a.offer pos i).value a.floor

theorem Valid.shift_eq (h : a.Valid) (pos i : ℕ) :
    a.shift pos i = a.delta pos i := minus_eq _ _ (h.floor.le.trans (Nat.le_add_left ..))

private theorem nonpositive (x : ℕ) :
    taken (bit (Cmp.lt.on 64 true x 1)) = decide (¬0 < Lachesis.toInt 64 x) := by
  rw [taken_bit]
  change decide (Lachesis.toInt 64 x < (1 : ℤ)) = _
  apply Bool.eq_iff_iff.mpr
  rw [decide_eq_true_iff,decide_eq_true_iff]
  omega

private theorem negateWord {x : ℕ} (hx : x < 2^64) :
    AluOp.apply (.neg 64) [x] = (2^64-x)%2^64 := by
  change ofInt 64 (-↑x) = _
  unfold ofInt
  omega

theorem Valid.direction (h : a.Valid) (pos i : ℕ) :
    taken (bit (Cmp.lt.on 64 true (a.shift pos i) 1)) =
      decide (¬0 < Lachesis.toInt 64 (a.delta pos i)) := by
  rw [h.shift_eq]
  exact nonpositive _

theorem Valid.forward (h : a.Valid) (f : 0 < Lachesis.toInt 64 (a.delta pos i)) :
    subLow (times (limbs a.state.divisor) (a.shift pos i)) (limbs a.rem) =
      TripleWord.split (a.distance pos i) := by
  have v : a.delta pos i < base := Nat.mod_lt _ (by decide)
  simp only [distance,ite_eq_left f]
  rw [h.shift_eq,TripleWord.times_eq h.state.divisor_range.2 v,TripleWord.subLow_eq _ h.rem]

theorem Valid.backward (h : a.Valid) (f : ¬0 < Lachesis.toInt 64 (a.delta pos i)) :
    addLow (times (limbs a.state.divisor) (AluOp.apply (.neg 64) [a.shift pos i])) (limbs a.rem) =
      TripleWord.split (a.distance pos i) := by
  have v : a.delta pos i < base := Nat.mod_lt _ (by decide)
  have neg := negateWord v
  simp only [distance,ite_eq_right f]
  rw [h.shift_eq,neg,TripleWord.times_eq h.state.divisor_range.2 (Nat.mod_lt _ (by decide)),
    TripleWord.addLow_eq _ h.rem]

theorem Valid.difference (h : a.Valid) (u : Screen.At .gadget P t) (pos i : ℕ) :
    Through P t blank blank M (a.candidate pos i) M (a.comparePoint pos i) := by
  have test := h.direction pos i
  simp only [candidate,comparePoint,distanceWords,prepared,candidateRegs,loopRegs,saved,controls,roundedRegs,Stage.centerRegs,Stage.prevRegs,Stage.cycleRegs,Plan.constantRegs,Plan.outputRegs]
  by_cases positive : 0 < Lachesis.toInt 64 (a.delta pos i)
  · rw [decide_eq_false (not_not.mpr positive)] at test
    have d := h.forward positive
    have l := congrArg (fun w : Triple => w.1.1) d
    have m := congrArg (fun w : Triple => w.1.2) d
    have z := congrArg Prod.snd d
    refine through (path:=.block 2 [] (.branch false
          (.block 36 [] (.branch true .stop)))) u ?_
    exact path%[2,congrArg some test,36,rfl,rfl,rfl,congrArg some l,congrArg some m,congrArg some z,kept% 58]
  · rw [decide_eq_true positive] at test
    have d := h.backward positive
    have l := congrArg (fun w : Triple => w.1.1) d
    have m := congrArg (fun w : Triple => w.1.2) d
    have z := congrArg Prod.snd d
    refine through (path:=.block 2 [] (.branch true
          (.block 36 [] .stop))) u ?_
    exact path%[2,congrArg some test,36,rfl,rfl,congrArg some l,congrArg some m,congrArg some z,kept% 58]
end Draw

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

import SigabaNeoStd.Lattices.GPU.Runtime.GadgetStart

namespace SigabaNeo.Lattices.GPU.Runtime.MatrixMul.Gadget
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5500000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {f : Gadget} {P : Machine (v.call (.gadget f)).Id}
  {L : PtxHeapLayout 2 1} {R W : Loc → Prop} {M : Mem}
  {t : (v.call (.gadget f)).Id} {i k j b x : ℕ}

/-! Follow the short circuits: disabled message, wrong side, constant
coefficient only and CRT tower test. -/

def gate (f : Gadget) (v : Input) (L : PtxHeapLayout 2 1) (i : ℕ) :=
  point 116 ([(100,IntOp.bit (f.active v i)),(94,v.s.limb i),
    (62,Reduction.residual (v.row i) v.terms (inverse v.terms))] ++ f.regs v L i)

theorem sameLimb (h : Valid v (.gadget f)) (hi : i < v.s.count) :
    AluOp.apply (.setp .eq 64 true)
      [modWord (tower v i) v.s.limbs (inverse v.s.limbs),v.s.limb i] =
      IntOp.bit (decide (tower v i%v.s.limbs = v.s.limb i)) := by
  have l := h.shape.small.2.2.2.1
  rw [mod_eq (tower_lt h hi) h.shape.limbs l]
  exact eq64 ((Nat.mod_lt _ h.shape.limbs).trans l) ((h.shape.limb i).trans l)

theorem decideGate (h : Valid v (.gadget f)) (d : Device (v.call (.gadget f)) P L code)
    (hi : i < v.s.count) :
    Through P t R W M (f.ready v L i) M (f.gate v L i) := by
  have cmp := skip_eq f v i
  cases s : f.skip v i
  · have keep := congrArg some (cmp.trans s)
    have limb := congrArg some (sameLimb h hi)
    have flag := nonzero (side_lt v f)
    by_cases z : f.side v = 0
    · have first := congrArg some (flag.trans (decide_eq_false (not_not.mpr z)))
      by_cases j : v.s.j i = 0
      · have take := congrArg some ((offZero h hi).trans (decide_eq_false (not_not.mpr j)))
        simp only [gate,active,s,Bool.false_eq_true,ite_false,j,ne_eq,not_true_eq_false,and_false]
        refine through (path:=.block 7 [] (.branch false (.block 1 [] (.branch false (.block 7 []
          (.branch false (.block 4 [] .stop))))))) (d.code t) ?_
        exact path%[7,keep,1,first,7,take,4,rfl,rfl,limb,kept% 22]
      · have take := congrArg some ((offZero h hi).trans (decide_eq_true j))
        simp only [gate,active,s,Bool.false_eq_true,ite_false,ite_eq_left (And.intro z j)]
        refine through (path:=.block 7 [] (.branch false (.block 1 [] (.branch false (.block 7 []
          (.branch true .stop)))))) (d.code t) ?_
        exact path%[7,keep,1,first,7,take,rfl,rfl,kept% 23]
    · have first := congrArg some (flag.trans (decide_eq_true z))
      simp only [gate,active,s,Bool.false_eq_true,ite_false,z,false_and]
      refine through (path:=.block 7 [] (.branch false (.block 1 [] (.branch true (.block 4 []
        .stop))))) (d.code t) ?_
      exact path%[7,keep,1,first,4,rfl,rfl,limb,kept% 22]
  · have take := congrArg some (cmp.trans s)
    simp only [gate,active,s,ite_true]
    refine through (path:=.block 7 [] (.branch true .stop)) (d.code t) ?_
    exact path%[7,take,rfl,rfl,kept% 23]

theorem notActive (b : Bool) :
    IntOp.taken (AluOp.apply (.not 1) [IntOp.bit b]) = !b := by cases b <;> rfl

theorem baseAddress (p n k : ℕ) :
    offset (plus p (scaled (plus (plus (low n 3) 12) k) 3)) 0 =
      offset p (8*(9+3*n+(3+k))) := by
  simp only [offset_eq,plus_eq,scaled_eq (by decide : 3 ≤ 64),low_eq,DoubleWord.base,Nat.mod_add_mod,
    Nat.add_mod_mod,Nat.mod_mul_mod,Nat.add_zero,Nat.mod_mod]
  congr 1
  ring

theorem rootAt (h : Valid v (.gadget f)) (i : ℕ) :
    (v.args (.gadget f))[3+v.s.limb i]? = some (f.base (v.s.limb i)) := by
  have eq : v.args (.gadget f) = [v.terms,3,inverse v.terms] ++
      List.ofFn (fun l : Fin v.s.limbs => f.base l) := rfl
  rw [eq,List.getElem?_append_right (by simp)]
  simp [h.shape.limb i]

theorem digit_eq (h : Valid v (.gadget f)) (hi : i < v.s.count) :
    modWord (v.row i) v.terms (inverse v.terms) = digit v i :=
  mod_eq ((h.row hi).trans h.shape.small.1) h.terms h.limitTerms

theorem digit_lt (h : Valid v (.gadget f)) (i : ℕ) : digit v i < B :=
  (Nat.mod_lt _ h.terms).trans h.limitTerms

end SigabaNeo.Lattices.GPU.Runtime.MatrixMul.Gadget

import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionUpdate
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.DecisionPass

/-! # Leader selection and the back edge of the variable plane loop -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec


set_option maxRecDepth 32768
set_option maxHeartbeats 9700000


variable {T : Type} {P : Machine T} {t : T} {R : WriteSet} {M N : Mem}
  {m : Mode} {a n s j i x : ℕ} {y : ℤ}

theorem nonzero (hi : i < 256) :
    bit (Cmp.ne.on 32 true i 0) = bit (decide (i ≠ 0)) := by
  simp only [Cmp.on,ite_true,Cmp.test,Lachesis.toInt,Nat.mod_eq_of_lt (by omega : i < 2^32)]
  rw [ite_eq_left (by omega : i < 2^(32-1)),ite_eq_left (by decide)]
  simp [bit]

theorem addLeader (hc : (P.env t).code = m.code)
    (load : m = .first → Load (P.env t) R M (.sp .param) 4 262168 s)
    (hs : s ≤ 37) (hj : j < m.atSite 3 11) (a n x : ℕ) (y : ℤ) :
    Moves P t R blank M N (m.afterTree a n j x 0 y)
      (m.increment a n j (m.update s j x y) 0) := by
  refine Moves.before ?_ (addPlane hc hs hj a n x y)
  cases m
  · refine through (path:=.block 1 [] (.branch false (.block 1 [.load s] .stop))) hc ?_
    exact path%[1,rfl,load rfl,rfl,rfl,kept% 28]
  · refine through (path:=.block 1 [] (.branch false .stop)) hc ?_
    exact path%[1,rfl,rfl,rfl,kept% 32]

theorem addOther (hc : (P.env t).code = m.code)
    (hi : i < 256) (ne : i ≠ 0) (a n j x x' : ℕ) (y : ℤ) :
    Moves P t R blank M N (m.afterTree a n j x i y) (m.increment a n j x' i) := by
  have b := nonzero hi
  have e : IntOp.taken (bit (Cmp.ne.on 32 true i 0)) = true := by
    rw [b,taken_bit,decide_eq_true ne]
  simp only [Mode.increment,Mode.afterTree,Mode.fields,ite_eq_right ne]
  cases m <;>
    refine moves (path:=.read (.block 1 [] (.branch true .stop)) .stop)
      hc (fun _ => Iff.rfl) ?_
  · exact path%[1,congrArg some e,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    congrArg some b,kept% 12]
  · exact path%[1,congrArg some e,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,
    congrArg some b,kept% 17]

def Mode.done (m : Mode) (a n x i : ℕ) :=
  point (m.atSite 601 581) ((m.atSite 292 264,bit (decide (i ≠ 0)))::
    (digits (m.atSite 70 24) (if i = 0 then x else 0) ++ m.permanent a n i))

theorem advance (hc : (P.env t).code = m.code)
    (hn : n ≤ 11) (hr : m = .refill → n = 11) (hj : j < n) (a x i : ℕ) :
    Moves P t R blank M N (m.increment a n j x i)
      (if j+1 < n then m.loop a n (j+1) x i else m.done a n x i) := by
  have inc : (j+1)%2^32 = j+1 := Nat.mod_eq_of_lt (by omega)
  have test : IntOp.taken (ltU 32 ((j+1)%2^32) n) = decide (j+1 < n) := by
    rw [inc,lt_branch (by omega) (by omega)]
  split
  next h =>
    rw [decide_eq_true h] at test
    cases m
    · refine moves (path:=.read (.block 2 [] (.branch true .stop)) .stop)
        hc (fun _ => Iff.rfl) ?_
      exact path%[2,congrArg some test,rfl,rfl,congrArg some inc,kept% 22]
    · obtain rfl := hr rfl
      refine moves (path:=.read (.block 2 [] (.branch true .stop)) .stop)
        hc (fun _ => Iff.rfl) ?_
      exact path%[2,congrArg some test,rfl,rfl,congrArg some inc,kept% 27]
  next h =>
    rw [decide_eq_false h] at test
    cases m
    · refine moves (path:=.read (.block 2 [] (.branch false .stop)) .stop)
        hc (fun _ => Iff.rfl) ?_
      exact path%[2,congrArg some test,rfl,rfl,kept% 23]
    · obtain rfl := hr rfl
      refine moves (path:=.read (.block 2 [] (.branch false .stop)) .stop)
        hc (fun _ => Iff.rfl) ?_
      exact path%[2,congrArg some test,rfl,rfl,kept% 28]


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Sum.Decide

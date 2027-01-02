import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetRemainder
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.GadgetReady

/-! # Correcting and validating the three-word remainder -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open Shape DoubleWord TripleWord

set_option maxRecDepth 65536
set_option maxHeartbeats 9600000


namespace Stage
variable {p : Plan} {u v : p.Id} {k i j n x y pos : ℕ} {a : Draw p} {b : Stage p}
  {heap : List Alloc} {tape : WordTape} {M N : Mem} {l : Loc} {R W : WriteSet}
  {s z : Thread}


def adjustDown (q r d : ℕ) :=
  if r < 2^191 then (q,r) else ((q+(2^64-1))%2^64,(r+d)%2^192)

def adjustUp (q r d : ℕ) :=
  if 2^191 ≤ r ∨ r < d then (q,r) else ((q+1)%2^64,(r+2^192-d)%2^192)

def corrected (b : Stage p) :=
  let z := adjustDown b.guess b.remainder b.divisor
  adjustUp z.1 z.2 b.divisor

def proposal (b : Stage p) (tape : WordTape) (q r : ℕ) : Draw p :=
  ⟨b,tape,q,r%2^128⟩

def draw (b : Stage p) (tape : WordTape) :=
  b.proposal tape b.corrected.1 b.corrected.2

variable {q r d : ℕ}

theorem adjust_bounds (hq : q < 2^64) (hr : r < 2^192) (d : ℕ) :
    (adjustDown q r d).1 < 2^64 ∧ (adjustDown q r d).2 < 2^192 := by
  unfold adjustDown
  split <;> dsimp <;> omega

theorem up_bounds (hq : q < 2^64) (hr : r < 2^192) (d : ℕ) :
    (adjustUp q r d).1 < 2^64 ∧ (adjustUp q r d).2 < 2^192 := by
  unfold adjustUp
  split <;> dsimp <;> omega

theorem corrected_lt (b : Stage p) :
    b.corrected.1 < 2^64 ∧ b.corrected.2 < 2^192 := by
  have z := adjust_bounds b.guess_lt
    (show b.remainder < 2^192 from Nat.mod_lt _ (by decide)) b.divisor
  exact up_bounds z.1 z.2 b.divisor

theorem Valid.proposal (h : b.Valid) (tape : WordTape) (hq : q < 2^64) (r : ℕ) :
    (b.proposal tape q r).Valid :=
  ⟨h,hq,Nat.mod_lt r (by decide)⟩

theorem Valid.draw (h : b.Valid) (tape : WordTape) : (b.draw tape).Valid :=
  h.proposal tape b.corrected_lt.1 b.corrected.2

private theorem top_ge (hr : r < 2^192) :
    taken (bit (Cmp.gt.on 64 true (r/2^128) (2^64-1))) = decide (r < 2^191) := by
  rw [taken_bit,Bool.eq_iff_iff]
  have ht : r/2^128 < 2^64 := top_lt hr
  simp only [Cmp.on,ite_true,Cmp.test,decide_eq_true_eq,Lachesis.toInt,Nat.mod_eq_of_lt ht]
  split_ifs <;> omega

private theorem top_lt_zero (hr : r < 2^192) :
    taken (bit (Cmp.lt.on 64 true (r/2^128) 0)) = decide (2^191 ≤ r) := by
  rw [taken_bit,Bool.eq_iff_iff]
  have ht : r/2^128 < 2^64 := top_lt hr
  simp only [Cmp.on,ite_true,Cmp.test,decide_eq_true_eq,Lachesis.toInt,Nat.mod_eq_of_lt ht]
  split_ifs <;> omega

private theorem fits_pair (hr : r < 2^192) (hd : d < 2^128) :
    taken (both (flag (less (limbs (r%2^128)) (limbs d))) (same (r/2^128) 0)) =
      decide (r < d) := by
  rw [flag_lt (Nat.mod_lt _ (by decide)) hd,same_eq (top_lt hr) (by decide),
    both_eq,taken_bit,Bool.eq_iff_iff]
  simp only [Bool.and_eq_true,decide_eq_true_eq,TripleWord.size]
  omega

private theorem reject_pair (hr : r < 2^192) (hd : d < 2^128) :
    taken (either (flag (atLeast (limbs (r%2^128)) (limbs d))) (nonzero (r/2^128))) =
      decide (d ≤ r) := by
  rw [flag_ge (Nat.mod_lt _ (by decide)) hd,nonzero_eq (top_lt hr),
    either_eq,taken_bit,Bool.eq_iff_iff]
  simp only [Bool.or_eq_true,decide_eq_true_eq,TripleWord.size]
  omega

theorem Valid.downward (h : b.Valid) (hc : Screen.At .gadget (p.prog heap) u) (hr : r < 2^192)
    (q pos i : ℕ) :
    let z := adjustDown q r b.divisor
    Through (p.prog heap) u blank blank M (b.checkpoint 475 413 q r pos i) M
      (b.checkpoint 500 413 z.1 z.2 pos i) := by
  have test := top_ge hr
  simp only [adjustDown]
  split
  next e =>
    rw [decide_eq_true e] at test
    refine through (path:=.block 1 [] (.branch true .stop)) hc ?_
    exact path%[1,congrArg some test,rfl,rfl,kept% 51]
  next e =>
    rw [decide_eq_false e] at test
    have y := addLow_eq r h.divisor_range.2
    have l := congrArg (fun x : Triple => x.1.1) y
    have m := congrArg (fun x : Triple => x.1.2) y
    have t := congrArg Prod.snd y
    dsimp only [addLow,DoubleWord.plus] at t
    change (_+_)%2^64 = _ at t
    rw [Nat.add_comm] at t
    refine through (path:=.block 1 [] (.branch false (.block 23 [] .stop))) hc ?_
    exact path%[1,congrArg some test,23,rfl,rfl,congrArg some l,
      congrArg some m,congrArg some t,kept% 48]

theorem Valid.upward (h : b.Valid) (hc : Screen.At .gadget (p.prog heap) u) (hr : r < 2^192)
    (q pos i : ℕ) :
    let z := adjustUp q r b.divisor
    Through (p.prog heap) u blank blank M (b.checkpoint 500 413 q r pos i) M
      (b.checkpoint 531 432 z.1 z.2 pos i) := by
  have neg := top_lt_zero hr
  have small := fits_pair hr h.divisor_range.2
  dsimp only [adjustUp]
  by_cases sign : 2^191 ≤ r
  · rw [decide_eq_true sign] at neg
    rw [ite_eq_left (Or.inl sign)]
    refine through (path:=.block 2 [] (.branch true .stop)) hc ?_
    exact path%[2,congrArg some neg,rfl,rfl,kept% 51]
  rw [decide_eq_false sign] at neg
  by_cases ok : r < b.divisor
  · rw [decide_eq_true ok] at small
    rw [ite_eq_left (Or.inr ok)]
    have z : 0 = r/2^128 := (Nat.div_eq_of_lt (ok.trans h.divisor_range.2)).symm
    refine through (path:=.block 2 [] (.branch false (.block 11 []
      (.branch true .stop)))) hc ?_
    exact path%[2,congrArg some neg,11,congrArg some small,rfl,rfl,rfl,rfl,
      congrArg some z,kept% 48]
  rw [decide_eq_false ok] at small
  rw [ite_eq_right (not_or.mpr ⟨sign,ok⟩)]
  have y := subLow_eq r h.divisor_range.2
  have l := congrArg (fun x : Triple => x.1.1) y
  have m := congrArg (fun x : Triple => x.1.2) y
  have t := congrArg Prod.snd y
  refine through (path:=.block 2 [] (.branch false (.block 11 []
    (.branch false (.block 16 [] .stop))))) hc ?_
  exact path%[2,congrArg some neg,11,congrArg some small,16,rfl,rfl,congrArg some l,
    congrArg some m,congrArg some t,kept% 48]

theorem Valid.check (h : b.Valid) (hc : Screen.At .gadget (p.prog heap) u)
    (tape : WordTape) (q pos i : ℕ) (hr : r < 2^192) :
    Through (p.prog heap) u blank blank M (b.checkpoint 531 432 q r pos i) M
      (if b.divisor ≤ r then b.sampled i none
       else (b.proposal tape q r).initialized pos i) := by
  have test := reject_pair hr h.divisor_range.2
  split
  next e =>
    rw [decide_eq_true e] at test
    refine through (path:=.block 12 [] (.branch true .stop)) hc ?_
    exact path%[12,congrArg some test,rfl,rfl,kept% 44]
  next e =>
    rw [decide_eq_false e] at test
    refine through (path:=.block 12 [] (.branch false .stop)) hc ?_
    exact path%[12,congrArg some test,rfl,rfl,kept% 51]

theorem Valid.correct (h : b.Valid) (hc : Screen.At .gadget (p.prog heap) u)
    (tape : WordTape) (pos i : ℕ) :
    Through (p.prog heap) u blank blank M (b.estimated pos i) M
      (if b.divisor ≤ b.corrected.2 then b.sampled i none
       else (b.draw tape).initialized pos i) := by
  have r : b.remainder < 2^192 := Nat.mod_lt _ (by decide)
  have s := adjust_bounds b.guess_lt r b.divisor
  have main := ((h.remainder (M:=M) hc pos i).chain
    (h.downward hc r b.guess pos i)).chain (h.upward hc s.2 _ pos i)
  exact main.chain (h.check hc tape b.corrected.1 pos i b.corrected_lt.2)
end Stage


end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Gadget

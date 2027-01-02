import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolvePoints

/-! # The variable-position quotient bit and the loop back edge -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient

set_option maxRecDepth 32000
set_option maxHeartbeats 7100000

variable {n m : ℕ} {a : Site} {t : Threads n m} {P : Machine (Threads n m)}
  {x y q i j k l : ℕ} {M N : Mem} {s z : Thread} {R W : Loc → Prop}

set_option exponentiation.threshold 1024


def bitSlot (i : ℕ) :=
  let bias := AluOp.apply (.shr 32 false) [AluOp.apply (.shr 32 true) [i,31],27]
  let j := AluOp.apply (.shr 32 true) [(i+bias)%2^32,5]
  AluOp.apply (.mulWide 32 true) [j,4]

def bitPtr (a : Site) (i : ℕ) := IntOp.disp ((atWord a 30+bitSlot i)%2^64)

theorem bitPtr_eq (a : Site) (hi : i < 256) :
    bitPtr a i = atWord a 30+4*(i/32) := by
  have lim : atWord a 30+4*(i/32) < 2^64 := by
    have : a.frame.base < 3000000 := by cases a <;> decide
    unfold atWord
    omega
  dsimp only [bitPtr,bitSlot]
  rw [Bit.sign hi,show AluOp.apply (.shr 32 false) [0,27] = 0 by rfl,Nat.add_zero,
    Nat.mod_eq_of_lt (by omega : i < 2^32),Bit.slot hi,Bit.scale hi,Nat.mod_eq_of_lt lim,disp_eq lim]

def withBit (q i : ℕ) := AluOp.apply (.or 32)
  [Fixed.word q (i/32),AluOp.apply (.shl 32) [1,AluOp.apply (.and 32) [i,31]]]

theorem withBit_eq (hq : q%2^(i+1) = 0) :
    withBit q i = Fixed.word (q+2^i) (i/32) := by
  rw [withBit,Bit.low,Bit.mask,Bit.merge hq]

theorem setOne (u : Ready a P t) (src : has a t 30 8 q M) (hi : i < 256)
    (hq : q%2^(i+1) = 0) (out : has a t 30 8 (q+2^i) N) :
    Step a P t (acc a t) (cell a t (30+i/32)) M N
      (shifted a x y i 1054) (shifted a x y i 1066) := by
  have read : Load (P.env t) (acc a t) M (.sp .local) 4 (bitPtr a i) (Fixed.word q (i/32)) := by
    rw [bitPtr_eq _ hi]
    exact src.load u.mem (by decide : 30+8 ≤ 44) (fun _ => id) (by omega)
  have send : Store (P.env t) N (.sp .local) 4 (bitPtr a i) (withBit q i)
      (cell a t (30+i/32)) := by
    rw [bitPtr_eq _ hi,withBit_eq hq]
    exact out.store u.mem (by decide : 30+8 ≤ 44) (by omega) (Nat.mod_eq_of_lt (Fixed.word_lt ..))
  refine preserves (path:=.read (.block 11 [.load (Fixed.word q (i/32))] .stop)
      (.send (cell a t (30+i/32)) false .stop)) u.code (fun _ => ⟨fun h => h.elim id False.elim,Or.inl⟩) ?_
  intro saved
  cases a <;> exact path%[rfl,9,read,1,rfl,send,True.intro,rfl,kept% 29]

theorem next (u : Ready a P t) (hi : i+1 < 256) :
    Step a P t blank blank M N (shifted a x y (i+1) 1066) (loopAt a x y i) := by
  have jump : taken (AluOp.apply (.setp .gt 32 true) [i+1,0]) = true := by
    rw [Bit.positive hi,ite_eq_left (by omega)]
    rfl
  have sub : (i+1+4294967295)%2^32 = i := by omega
  refine preserves (path:=.read (.block 2 []
        (.branch true .stop)) .stop) u.code (fun _ => Iff.rfl) ?_
  intro saved
  cases a <;> exact path%[rfl,2,congrArg some jump,rfl,rfl,congrArg some sub,kept% 28]

theorem last (u : Ready a P t) :
    Step a P t blank blank M N (shifted a x y 0 1066) (finish a) := by
  refine preserves (path:=.read (.block 2 []
        (.branch false .stop)) .stop) u.code (fun _ => Iff.rfl) ?_
  intro saved
  cases a <;> exact path%[rfl,2,rfl,rfl,rfl,kept% 4]

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve

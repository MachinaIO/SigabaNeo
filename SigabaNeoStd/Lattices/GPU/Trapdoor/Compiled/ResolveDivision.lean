import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolveCompare
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolveBit
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolveMemory
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolveExit
import SigabaNeoStd.Lattices.GPU.Trapdoor.Compiled.ResolveTransfer

/-! # The full 230-bit quotient, including early saturation -/

namespace SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve

open PtxSym PtxSym.Block PtxSym.Block.Scalar PtxSym.Block.Scalar.IntOp
open SigabaNeo.Hardware SigabaNeo.Hardware.PTX Lachesis Lachesis.Front Lachesis.Exec
open SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Quotient

set_option maxRecDepth 32000
set_option maxHeartbeats 7100000

variable {n m : ℕ} {a : Site} {t : Threads n m} {P : Machine (Threads n m)}
  {x y q i j k l : ℕ} {M N : Mem} {s z : Thread} {R W : Loc → Prop}

set_option exponentiation.threshold 1024


theorem down (hq : q%2^(i+1) = 0) : q%2^i = 0 :=
  Nat.mod_eq_zero_of_dvd ((pow_dvd_pow 2 (Nat.le_succ i)).trans (Nat.dvd_of_mod_eq_zero hq))

theorem round (u : Ready a P t) (src : Registers a t M x y q)
    (hy : y < 2^384) (hi : i < 256) (hq : q%2^(i+1) = 0) :
    ∃ N r p, Registers a t N r y p ∧ p%2^i = 0 ∧
      Fixed.divide y (i+1) x q = Fixed.divide y i r p ∧
      Update a P t M N (loopAt a x y i) (shifted a r y i 1066) := by
  let r := Fixed.shl 12 x
  have rlt : r < 2^384 := Nat.mod_lt _ (by decide)
  have mid := snapshot a t r y q M
  have sh := changeNum src mid (double (y:=y) (i:=i) u mid.rem)
  have cmp := compareStep (N:=image a r y q M) (i:=i) u mid rlt hy
  by_cases test : r < y
  · rw [ite_eq_left test] at cmp
    refine ⟨_,r,q,mid,down hq,?_,successive src mid sh (unchangedStep cmp)⟩
    rw [Fixed.divide,ite_eq_right (not_le.mpr test)]
  · have ge := le_of_not_gt test
    rw [ite_eq_right test] at cmp
    let v := r-y
    have sub : Fixed.sub 12 r y = v := by
      unfold v Fixed.sub
      rw [show 32*12 = 384 from rfl,show r+2^384-y = r-y+2^384 by omega,
        Nat.add_mod_right,Nat.mod_eq_of_lt (by omega)]
    have diff := snapshot a t v y q M
    have out := snapshot a t v y (q+2^i) M
    have minus := changeNum mid diff (subtract (i:=i) u ge diff.rem)
    have bit := changeBit diff out (show i/32 < 8 by omega)
      (fun _ _ ne => Bit.word_keep hq ne) (setOne (x:=v) (y:=y) u diff.bits hi hq out.bits)
    refine ⟨_,v,_,out,?_,?_,successive src mid sh
      (successive mid diff (successive mid mid (unchangedStep cmp) minus) bit)⟩
    · rw [Nat.add_mod_right,down hq]
    · rw [Fixed.divide,ite_eq_left ge,sub,Bit.add_eq_or hq]

theorem loop (u : Ready a P t) (src : Registers a t M x y q)
    (hy : y < 2^384) (hi : i < 256) (hq : q%2^(i+1) = 0) :
    ∃ N r, Registers a t N r y (Fixed.divide y (i+1) x q) ∧
      Update a P t M N (loopAt a x y i) (finish a) := by
  induction i generalizing x q M with
  | zero =>
    obtain ⟨N,r,p,img,_,eq,step⟩ := round u src hy hi hq
    rw [eq,Fixed.divide]
    exact ⟨_,_,img,step.after (last u)⟩
  | succ i ih =>
    obtain ⟨N,r,p,img,hp,eq,step⟩ := round u src hy hi hq
    obtain ⟨L,d,mem,run⟩ := ih img (by omega) hp
    rw [eq]
    exact ⟨_,_,mem,successive src img (step.after (next u hi)) run⟩

theorem saturate (u : Ready a P t) (src : Registers a t M x y 0) :
    Update a P t M (image a x y cap M)
      (point (a.pc 1078) (numerator a x ++ normalized a y)) (quotient a cap) := by
  have out := snapshot a t x y cap M
  apply changeBit src out (by decide : 7 < 8)
  · intro j hj ne
    interval_cases j <;> first | rfl | contradiction
  · intro w h
    have want : Live w (point (a.pc 1078) (pointers a)) := by
      apply h.cut rfl
      cases a <;> exact kept% 4
    exact ((capped (M:=M) u out.bits).read (S:=acc a t) (fun _ e => e.elim)) _ want

/-- This statement also covers oversized products and a zero denominator.
No bounds on the inputs beyond their register widths are needed. -/
theorem divide (u : Ready a P t) (hx : x < 2^384)
    (src : Registers a t M x (Shift.shift 6 y) 0) :
    ∃ N r, Registers a t N r (Shift.shift 6 y) (Fixed.quotient x y) ∧
      Update a P t M N (before a x (Shift.shift 6 y)) (quotient a (Fixed.quotient x y)) := by
  let d := Shift.shift 6 y
  have hd : d < 2^384 := Shift.pos_lt y 5
  have start := compareGate (N:=M) u src hx hd
  change ∃ N r, Registers a t N r d (if d ≤ x then cap else Fixed.divide d 230 x 0) ∧
    Update a P t M N (before a x d) (quotient a (if d ≤ x then cap else Fixed.divide d 230 x 0))
  by_cases lt : x < d
  · rw [ite_eq_left lt] at start
    rw [ite_eq_right (not_le.mpr lt)]
    obtain ⟨N,r,out,execution⟩ := loop u src hd (by decide : 229 < 256) (Nat.zero_mod _)
    have save := unchangedStep ((returnBits (N:=N) u out.bits).read
      (S:=inputs a t) (fun _ e => .inr (.inr e)))
    exact ⟨N,r,out,successive src out
      (successive src src (unchangedStep (start.after (enter u))) execution) save⟩
  · rw [ite_eq_right lt] at start
    rw [ite_eq_left (le_of_not_gt lt)]
    exact ⟨_,x,snapshot a t x d cap M,successive src src (unchangedStep start) (saturate u src)⟩

end SigabaNeo.Lattices.GPU.Trapdoor.Compiled.Resolve

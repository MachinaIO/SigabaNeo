import SigabaNeoStd.Lattices.GPU.Runtime.AutomorphismIndex

namespace SigabaNeo.Lattices.GPU.Runtime.Automorphism
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 7400000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 2 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}

/-! The two addressing modes share a permutation certificate. -/

def revWord (v : Input) (i : ℕ) :=
  IntOp.choose 0 (BitReverse.reverse v.s.degree (shr (v.e i) 1))
    (AluOp.apply (.setp .eq 64 true) [v.s.degree,1])

theorem location (h : Valid v) (hi : i < v.s.count) (ev : v.eval = true) :
    plus (revWord v i) (minus i (v.s.j i)) = v.src i := by
  have b : v.e i < B := (Nat.mod_lt _ h.shape.period.1).trans h.shape.period.2
  have lim := h.shape.small.2.2.1
  have rev := BitReverse.rev_lt (h.radix ev) (v.e i/2)
  have eq : revWord v i = BitReverse.rev v.s.degree (v.e i/2) := by
    rw [revWord,eq64 lim (by decide),IntOp.choose_eq,shr_eq b (by decide),pow_one,
      BitReverse.rev_eq (h.radix ev) lim (half_lt h i)]
    split
    · rename_i e
      simp only [decide_eq_true_eq] at e
      omega
    · rfl
  rw [eq]
  exact h.shape.location hi rev

def coeffWord (v : Input) (i : ℕ) :=
  let x := Reduction.norm (v.s.atWord v.x i) (v.s.q i)
  IntOp.choose x (negWord x (v.s.q i%B)) (IntOp.ltU 64 (v.target i) v.s.degree)

theorem coeff_eq (h : Valid v) (ev : v.eval = false) (i : ℕ) : coeffWord v i = v.word i := by
  have q := h.shape.q i
  simp only [coeffWord,norm_eq (h.shape.at_lt v.x i) q.1 q.2,neg_eq (Nat.mod_lt _ q.1) q.2,
    IntOp.ltU_eq ((h.target i).trans h.shape.period.2) h.shape.small.2.2.1,IntOp.choose_eq,
    decide_eq_true_eq,Input.word,ev,Bool.false_eq_true,ite_false,Shape.residue]

theorem destination (h : Valid v) (hi : i < v.s.count) (ev : v.eval = false) :
    plus (modWord (v.target i) v.s.degree (inverse v.s.degree)) (minus i (v.s.j i)) =
      v.dst i := by
  rw [mod_eq ((h.target i).trans h.shape.period.2) h.shape.degree h.shape.small.2.2.1,
    h.shape.location hi (Nat.mod_lt _ h.shape.degree),dst_eq ev]

theorem evalRun (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) (own : ∀ l, bytes 6 (v.s.width*v.dst i) v.s.width l → W l)
    (ev : v.eval = true) :
    Through P t R W M ((v.cycle L).body i) (Word.put M 6 (v.s.width*v.dst i) v.s.width (v.word i))
      ((v.cycle L).test v.call (plus i v.call.step)) := by
  let after := Word.put M 6 (v.s.width*v.dst i) v.s.width (v.word i)
  have u := source (d.io t) r
  have loc := location h hi ev
  have val : v.s.atWord v.x (v.src i) = v.word i := by simp [Input.word,ev]
  have eq : i = v.dst i := by simp [Input.dst,ev]
  have dst : v.dst i < v.s.count := eq.symm.trans_lt hi
  refine (evalIndexRun h d hi r ev).chain ?_
  rcases h.shape.width with w|w
  · simp only [Input.cycle,evaluated,ite_eq_left w]
    have read := u.readAt (v:=v.s.matrix v.x) 1 rfl (h.src hi ev) (j:=2) w (by decide)
    have src := congrArg (fun z => IntOp.ptr (L.inAddrs 1) z 2) loc
    have read := equals (move read src) val
    have put := storeAt (d.io t) dst (j:=2) w (.inl rfl) own
      (sp:=.sp .global) (.inr rfl) M (v.word i)
    have ptr := congrArg (fun z => IntOp.ptr (L.outAddrs 0) z 2) eq
    rw [← ptr] at put
    refine through (path:=
      .block 16 [.load (L.inAddrs 1),.load (L.outAddrs 0),.load (v.word i),.store after]
      (.branch true (.block 2 [] .stop))) (d.code t) ?_
    exact path%[6,u.input 1,1,u.output,3,read,2,put,rfl,2,rfl,rfl,kept% 18]
  · simp only [Input.cycle,evaluated,ite_eq_right (show v.s.width ≠ 4 by omega)]
    have read := u.readAt (v:=v.s.matrix v.x) 1 rfl (h.src hi ev) (j:=3) w (by decide)
    have src := congrArg (fun z => IntOp.ptr (L.inAddrs 1) z 3) loc
    have read := equals (move read src) val
    have put := storeAt (d.io t) dst (j:=3) w (.inr rfl) own
      (sp:=.sp .global) (.inr rfl) M (v.word i)
    have ptr := congrArg (fun z => IntOp.ptr (L.outAddrs 0) z 3) eq
    rw [← ptr] at put
    refine through (path:=
      .block 16 [.load (L.inAddrs 1),.load (L.outAddrs 0),.load (v.word i),.store after]
      (.branch true (.block 2 [] .stop))) (d.code t) ?_
    exact path%[6,u.input 1,1,u.output,3,read,2,put,rfl,2,rfl,rfl,kept% 18]

theorem coeffRun (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) (own : ∀ l, bytes 6 (v.s.width*v.dst i) v.s.width l → W l)
    (ev : v.eval = false) :
    Through P t R W M ((v.cycle L).body i) (Word.put M 6 (v.s.width*v.dst i) v.s.width (v.word i))
      ((v.cycle L).test v.call (plus i v.call.step)) := by
  have val := coeff_eq h ev i
  rw [← val]
  let after := Word.put M 6 (v.s.width*v.dst i) v.s.width (coeffWord v i)
  have u := source (d.io t) r
  have args : v.call.params = v.s.params v.args := rfl
  have q := u.field args (h.shape.limb i) rfl
  have inv := u.mu args (h.shape.limb i) rfl
  have eq := destination h hi ev
  have dst : v.dst i < v.s.count := by
    rw [← dst_eq ev];exact h.shape.position hi (Nat.mod_lt _ h.shape.degree)
  refine (coeffIndexRun h d hi r ev).chain ?_
  rcases h.shape.width with w|w
  · simp only [Input.cycle,coeff,ite_eq_left w]
    have read := u.readAt (v:=v.s.matrix v.x) 1 rfl hi (j:=2) w (by decide)
    have put := storeAt (d.io t) dst (j:=2) w (.inl rfl) own
      (sp:=.sp .global) (.inr rfl) M (v.word i)
    have ptr := congrArg (fun z => IntOp.ptr (L.outAddrs 0) z 2) eq
    rw [← ptr,← val] at put
    refine through (path:=
      .block 39 [.load (L.inAddrs 1),.load (v.s.atWord v.x i),
        .load (Barrett.reciprocal (v.s.q i)/B),.load (v.s.q i%B),.load (L.outAddrs 0),.store after]
      .stop) (d.code t) ?_
    exact path%[6,u.input 1,3,read,inv,1,q,18,u.output,3,put,2,rfl,rfl,kept% 18]
  · simp only [Input.cycle,coeff,ite_eq_right (show v.s.width ≠ 4 by omega)]
    have read := u.readAt (v:=v.s.matrix v.x) 1 rfl hi (j:=3) w (by decide)
    have put := storeAt (d.io t) dst (j:=3) w (.inr rfl) own
      (sp:=.sp .global) (.inr rfl) M (v.word i)
    have ptr := congrArg (fun z => IntOp.ptr (L.outAddrs 0) z 3) eq
    rw [← ptr,← val] at put
    refine through (path:=
      .block 39 [.load (L.inAddrs 1),.load (v.s.atWord v.x i),
        .load (Barrett.reciprocal (v.s.q i)/B),.load (v.s.q i%B),.load (L.outAddrs 0),.store after]
      .stop) (d.code t) ?_
    exact path%[6,u.input 1,3,read,inv,1,q,18,u.output,3,put,2,rfl,rfl,kept% 18]

end SigabaNeo.Lattices.GPU.Runtime.Automorphism

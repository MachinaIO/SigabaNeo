import SigabaNeoStd.Lattices.GPU.Runtime.LiftLoop

namespace SigabaNeo.Lattices.GPU.Runtime.Lift
open PtxSym PtxSym.Block PtxSym.Block.Scalar SigabaNeo.Hardware SigabaNeo.Hardware.PTX
open Lachesis Lachesis.Front Lachesis.Exec
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 5500000

open Regs Reduction DoubleWord BitOps
local notation "B" => (2^64 : ℕ)
variable {v : Input} {P : Machine v.call.Id} {L : PtxHeapLayout 1 1}
  {R W : Loc → Prop} {M : Mem} {t : v.call.Id} {i b x : ℕ}

def constant (x n : ℕ) :=
  let r := residual x n (inverse n)
  AluOp.apply (.setp .eq 64 true) [r,IntOp.choose 0 n (IntOp.ltU 64 r n)]

theorem constant_eq {n : ℕ} (hi : i < B) (hn : 0 < n) (lim : n < B) :
    constant i n = IntOp.bit (decide (i%n = 0)) := by
  let r := residual i n (inverse n)
  let c := IntOp.choose 0 n (IntOp.ltU 64 r n)
  have hr : r < B := by unfold r;rw [residual_eq hi hn];omega
  have hc : c < B := by
    unfold c
    rw [IntOp.ltU_eq hr lim,IntOp.choose_eq]
    split <;> omega
  have eq : minus r c = i%n := mod_eq hi hn lim
  rw [minus_eq _ _ (by unfold base;omega)] at eq
  unfold base at eq
  change AluOp.apply (.setp .eq 64 true) [r,c] = _
  rw [eq64 hr hc]
  have iff : r = c ↔ i%n = 0 := by omega
  simp only [iff]

def writeWord (v : Input) (i : ℕ) :=
  let b := AluOp.apply (.setp .ne 64 true) [v.eval.toNat,0]
  let value := if v.s.width = 4 then AluOp.apply (.cvt 32 64 false) [v.scalar i] else v.scalar i
  IntOp.choose value 0 (IntOp.either (constant i v.s.degree) b)

theorem word_eq (h : Valid v) (hi : i < v.s.count) : writeWord v i = v.value i := by
  have b := hi.trans (h.limit.trans (by decide : 2^62 < B))
  have cast : (if v.s.width = 4 then AluOp.apply (.cvt 32 64 false) [v.scalar i]
      else v.scalar i) = v.scalar i := by
    split
    · rename_i w
      have lim := (h.reduced i).trans_le (h.shape.moduli _ (h.shape.limb i)).2
      rw [w] at lim
      change v.scalar i%B%2^32 = v.scalar i
      rw [Nat.mod_eq_of_lt (by omega : v.scalar i < B),Nat.mod_eq_of_lt (by omega)]
    · rfl
  simp only [writeWord,cast,constant_eq b h.shape.degree h.shape.small.2.2.1,
    ne64 (bool_lt v.eval) (show 0 < B by decide),IntOp.either_eq,IntOp.choose_eq,Input.value]
  cases v.eval <;> simp

theorem body (h : Valid v) (d : Device v.call P L code) (hi : i < v.s.count)
    (r : Accesses P.init M R) (own : ∀ l, bytes 6 (v.s.width*i) v.s.width l → W l) :
    Through P t R W M ((v.cycle L).body i) (Word.put M 6 (v.s.width*i) v.s.width (writeWord v i))
      ((v.cycle L).test v.call (plus i v.call.step)) := by
  have u := source (d.io t) r
  let after := Word.put M 6 (v.s.width*i) v.s.width (writeWord v i)
  have args : v.call.params = v.s.params v.args := rfl
  have ev := u.viaTail (j:=2) args rfl (bool_lt v.eval)
  refine (locate h d hi r).chain ((fetch h d hi r).chain ((lift h d hi r).chain ?_))
  rcases h.shape.width with w|w
  · simp only [Input.cycle,ready,ite_eq_left w]
    have put := storeAt (d.io t) hi (j:=2) w (.inl rfl) own
      (sp:=.sp .global) (.inr rfl) M (writeWord v i)
    simp only [writeWord,ite_eq_left w] at put
    refine through (path:=.block 18 [.load (L.outAddrs 0),.load v.eval.toNat,.store after]
      .stop) (d.code t) ?_
    unfold after
    simp only [writeWord,ite_eq_left w]
    exact path%[3,u.output,1,ev,9,put,2,rfl,rfl,kept% 14]
  · simp only [Input.cycle,ready,ite_eq_right (show v.s.width ≠ 4 by omega)]
    have put := storeAt (d.io t) hi (j:=3) w (.inr rfl) own
      (sp:=.sp .global) (.inr rfl) M (writeWord v i)
    simp only [writeWord,ite_eq_right (show v.s.width ≠ 4 by omega)] at put
    refine through (path:=.block 17 [.load (L.outAddrs 0),.load v.eval.toNat,.store after]
      .stop) (d.code t) ?_
    unfold after
    simp only [writeWord,ite_eq_right (show v.s.width ≠ 4 by omega)]
    exact path%[3,u.output,1,ev,8,put,2,rfl,rfl,kept% 14]

theorem correct (v : Input) (h : Valid v) (fits : v.call.Fits) :
    v.call.Correct liftToConstPolyArt v.value := by
  refine Invocation.certify (ntt:=false) liftToConstPoly_ptx_decoded
    ⟨rfl,rfl,rfl,rfl,rfl,by decide⟩ rfl h.pos fits ?_
  intro P L d
  exact Cycle.linear d rfl (valid v L) h.pos h.limit rfl (fun _ hi => word_eq h hi)
    (fun _ _ _ => boot h d) (fun _ _ hi _ _ _ => body h d hi)

end SigabaNeo.Lattices.GPU.Runtime.Lift
